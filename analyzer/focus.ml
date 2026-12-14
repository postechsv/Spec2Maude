(* identifyFocus.

   With a sequence context (a rule with hint(k_heatcool "v_1 ... v_k")), the
   translation searches a sequence for a focus: the input sequence of a rule
   of the context's inner relation (through a bridge, a rule whose only
   premise steps another execution relation, the rules of that relation).
   Matching the rule's input fixes where the focus starts and ends, except
   where its length is open: a part val^n whose n the input does not fix
   otherwise, and a part x* at the top of the sequence. The premises that
   decide those lengths are the rule's identifyFocus premises:

   - the premise that binds such an n (Step_read/block:
     -- if $blocktype_(z, bt) = t_1^m -> t_2^n binds m of val^m; a later
     premise that only uses n does not decide it), and one that checks such
     an x* without binding anything new (Step_pure/trap-instrs:
     -- if val* =/= eps \/ instr* =/= eps);
   - the premises that bind the variables these use (Step/call_ref-func: the
     Expand premise binding n uses fi, bound by -- if $s(z).FUNCS[a] = fi).

   Each is a condition of the rule, so the focus keeps every split at which
   the rule applies. Without a sequence context there are no focus rules and
   no hint. *)

open Util.Source
open Il.Ast
open Source

(* The premises written in the rule; elaboration may add premises of another
   definition, whose regions lie outside the rule (Hintd.selected_premises). *)
let within (outer : region) (inner : region) =
  let before (a : pos) (b : pos) = a.line < b.line || (a.line = b.line && a.column <= b.column) in
  inner.left.file = outer.left.file && before outer.left inner.left && before inner.right outer.right

let executions prems =
  List.filter_map
    (fun prem ->
      match prem.it with
      | RulePr (id, _, mixop, _) when is_execution mixop -> Some id.it
      | _ -> None)
    prems

let rule_name rule = let RuleD (id, _, _, _, _) = rule.it in id.it

(* The sequence contexts: relation and rule of each k_heatcool "v ..." hint. *)
let contexts source =
  relations source
  |> List.concat_map (fun (relation, _, _, rules) ->
       List.filter_map
         (fun rule ->
           if texts "k_heatcool" (rule_hints source relation.it (rule_name rule)) <> []
           then Some (relation.it, rule)
           else None)
         rules)

(* The rules that give focus patterns, with their relations. *)
let focus_rules source =
  let contexts = contexts source in
  let is_context rule = List.exists (fun (_, context) -> context == rule) contexts in
  let rec visit seen name =
    if List.mem name seen then []
    else
      match List.find_opt (fun (id, _, _, _) -> id.it = name) (relations source) with
      | None -> []
      | Some (relation, mixop, _, rules) ->
          List.concat_map
            (fun rule ->
              let RuleD (_, _, _, _, prems) = rule.it in
              match executions prems, prems with
              | _ when is_context rule -> []
              | [target], [_] when target <> name -> visit (name :: seen) target
              | _ -> [relation, mixop, rule])
            rules
  in
  contexts
  |> List.concat_map (fun (_, context) ->
       let RuleD (_, _, _, _, prems) = context.it in
       List.concat_map (visit []) (executions prems))
  |> List.fold_left
       (fun rules ((_, _, rule) as entry) ->
         if List.exists (fun (_, _, rule') -> rule' == rule) rules then rules else rules @ [entry])
       []

(* The sequence in the inputs: the input itself, or a component of the
   configuration that holds it, as instr* in z; instr*. *)
let rec subjects source (exp : exp) =
  match (reduce source exp.note).it, exp.it with
  | IterT _, _ -> [exp]
  | _, CaseE (_, payload, _) -> subjects source payload
  | _, TupE exps -> List.concat_map (subjects source) exps
  | _ -> []

let rec parts (exp : exp) =
  match exp.it with
  | CatE (left, right) -> parts left @ parts right
  | SubE (inner, _, _) -> parts inner
  | ListE exps -> List.concat_map parts exps
  | _ -> [exp]

let rec strip (exp : exp) = match exp.it with SubE (inner, _, _) -> strip inner | _ -> exp

(* The open lengths of the sequence: n of a part val^n, and the sequence
   variables of a part x*. The free variables of the inputs other than those
   n are bound by matching. *)
let open_lengths source inputs =
  (* every sequence of the inputs: the context splits one of them, and
     treating the others as open only adds premises *)
  let parts = List.concat_map parts (List.concat_map (subjects source) inputs) in
  let lengths =
    List.concat_map
      (fun part ->
        match (strip part).it with
        | IterE (_, (ListN (n, _), _)) -> Names.elements Il.Free.(free_exp n).varid
        | _ -> [])
      parts
    |> List.sort_uniq compare
  in
  let without_lengths (exp : exp) =
    let rec go (exp : exp) =
      match exp.it with
      | IterE (body, (ListN (n, index), generators))
        when List.exists (fun x -> List.mem x lengths) (Names.elements Il.Free.(free_exp n).varid) ->
          {exp with it = IterE (go body, (ListN ({exp with it = TupE []}, index), generators))}
      | CatE (left, right) -> {exp with it = CatE (go left, go right)}
      | SubE (inner, t1, t2) -> {exp with it = SubE (go inner, t1, t2)}
      | ListE exps -> {exp with it = ListE (List.map go exps)}
      | CaseE (mixop, payload, check) -> {exp with it = CaseE (mixop, go payload, check)}
      | TupE exps -> {exp with it = TupE (List.map go exps)}
      | _ -> exp
    in
    go exp
  in
  let bound = free_vars (List.map without_lengths inputs) in
  let lengths = List.filter (fun n -> not (Names.mem n bound)) lengths in
  (* the variables of the parts of open length: x*, and a variable of a
     sequence type (vals) *)
  let sequences =
    List.concat_map
      (fun part ->
        match (strip part).it with
        | IterE (_, ((List | List1), _)) -> Names.elements Il.Free.(free_exp part).varid
        | VarE x -> (match (reduce source (strip part).note).it with IterT _ -> [x.it] | _ -> [])
        | _ -> [])
      parts
  in
  bound, lengths, sequences

(* The positions (from 1) of the premises that decide the open lengths. *)
let deciding ~partial source rule mixop =
  let RuleD (_, _, _, exp, prems) = rule.it in
  let inputs =
    match execution_input_count mixop with
    | Some count -> take count (components mixop exp)
    | None -> components mixop exp
  in
  let bound, lengths, sequences = open_lengths source inputs in
  let prems = List.filter (fun prem -> within rule.at prem.at) prems in
  let numbered = List.mapi (fun index prem -> index + 1, prem) prems in
  let selectable prem =
    match prem.it with
    | IfPr _ | LetPr _ -> true
    | RulePr (_, _, mixop, _) -> not (is_execution mixop)
    | ElsePr | IterPr _ -> false
  in
  (* an iterated premise cannot be a focus condition; if it decides, the
     focus is reported instead *)
  let is_iter prem = match prem.it with IterPr _ -> true | _ -> false in
  (* Walk the premises in order: which premise binds each variable, and
     which decide an open length. *)
  (* Dep: the open lengths and sequence variables, and every variable that a
     premise mentioning Dep binds; a selectable premise mentioning Dep
     decides (techrep, Deciding premises). *)
  let _, _, binders, decide =
    List.fold_left
      (fun (bound, dep, binders, decide) (index, prem) ->
        let free = Il.Free.(free_prem prem).varid in
        let fresh = Names.diff free bound in
        let mentions = not (Names.is_empty (Names.inter free dep)) in
        (* a premise that cannot fail (a binding of fresh variables to a
           defined expression) never narrows the split *)
        let may_fail = not (Kind.safe source partial [] bound prem) in
        let binds_length = List.exists (fun n -> Names.mem n fresh) lengths in
        ( Names.union bound free
        , (if mentions then Names.union dep fresh else dep)
        , List.map (fun x -> x, index) (Names.elements fresh) @ binders
        , if (selectable prem || is_iter prem) && (binds_length || (mentions && may_fail))
          then index :: decide else decide ))
      (bound, Names.of_list (lengths @ sequences), [], []) numbered
  in
  let rec close selected = function
    | [] -> selected
    | index :: rest when List.mem index selected -> close selected rest
    | index :: rest ->
        let prem = List.assoc index numbered in
        let uses =
          Names.elements Il.Free.(free_prem prem).varid
          |> List.filter_map (fun x ->
               match List.assoc_opt x binders with
               | Some binder when binder < index -> Some binder
               | _ -> None)
        in
        close (index :: selected) (uses @ rest)
  in
  let selected = List.sort_uniq compare (close [] decide) in
  (* The selection with the next k selectable premises in source order and
     the premises that bind their variables; None if one of those is not
     selectable. *)
  let extended k =
    let rest =
      List.filter (fun (index, prem) -> selectable prem && not (List.mem index selected)) numbered
    in
    if k > List.length rest then None
    else
      let positions = List.sort_uniq compare (close selected (List.map fst (take k rest))) in
      if List.for_all (fun index -> selectable (List.assoc index numbered)) positions
      then Some positions else None
  in
  let reasons =
    (if lengths = [] then [] else ["the lengths " ^ String.concat ", " lengths])
    @ (if sequences = [] then [] else ["the sequences " ^ String.concat ", " sequences])
  in
  ( List.filter (fun index -> selectable (List.assoc index numbered)) selected,
    List.exists (fun index -> not (selectable (List.assoc index numbered))) selected,
    String.concat " and " reasons,
    extended )

(* Duplicate foci. The translation merges focus rules that are equal up to
   renaming. Two other focus rules whose inputs overlap and whose kept
   premises may both hold give the same focus twice, and each computes its
   conditions (3.0 call_ref-func and -hostfunc-res, "1 2": every call_ref
   gets the focus from both). The kept premises of two such rules are
   extended, by the fewest next premises in source order, until the rules
   are equal up to renaming or exclusive (-- if fi.CODE = FUNC .. against
   -- if fi.CODE = _HOSTFUNC hf). *)

module D = Disjoint

(* f(args) by its only clause that matches args, if that clause has no
   premises ($s(s; f) = $store(s; f) = s). *)
let unfold source name args =
  match List.find_opt (fun (id, _, _) -> id.it = name) (definitions source) with
  | None -> None
  | Some (_, _, clauses) ->
      let matching =
        List.filter_map
          (fun clause ->
            let DefD (_, params, body, prems) = clause.it in
            let params, body, prems = D.rename "u" (params, body, prems) in
            match D.unify_args [] params args with
            | s -> Some (Some (s, body, prems))
            | exception D.Clash -> None
            | exception D.Unknown -> Some None)
          clauses
      in
      match matching with
      | [Some (s, body, [])]
        when List.for_all
               (fun (arg : arg) ->
                 match arg.it with
                 | ExpA e -> Il.Eq.eq_exp e (D.apply s e)
                 | _ -> true)
               args ->
          Some (D.apply s body)
      | _ -> None

let rec normal source fuel (exp : exp) =
  let go = normal source fuel and at it = {exp with it} in
  match exp.it with
  | CallE (f, args) ->
      let args = List.map (fun (arg : arg) -> match arg.it with ExpA e -> {arg with it = ExpA (go e)} | _ -> arg) args in
      begin match if fuel = 0 then None else unfold source f.it args with
      | Some exp -> normal source (fuel - 1) exp
      | None -> at (CallE (f, args))
      end
  | DotE (e, atom) -> at (DotE (go e, atom))
  | IdxE (e1, e2) -> at (IdxE (go e1, go e2))
  | CmpE (op, t, e1, e2) -> at (CmpE (op, t, go e1, go e2))
  | CaseE (mixop, e, check) -> at (CaseE (mixop, go e, check))
  | TupE es -> at (TupE (List.map go es))
  | SubE (e, t1, t2) -> at (SubE (go e, t1, t2))
  | _ -> exp

let normal source s exp = normal source 4 (D.apply s exp)

let is_open source (part : exp) =
  match (strip part).it, (reduce source part.note).it with
  | IterE _, _ | _, IterT _ -> true
  | _ -> false

(* Unify two inputs; their sequences have at most one open part each, and
   the single elements before and after it pair up from either end. *)
let rec overlap source s (a : exp) (b : exp) =
  let a = D.strip (D.resolve s a) and b = D.strip (D.resolve s b) in
  match a.it, b.it with
  | CaseE (m1, a1, _), CaseE (m2, a2, _) when Xl.Mixop.eq m1 m2 -> overlap source s a1 a2
  | TupE l1, TupE l2 when List.length l1 = List.length l2 -> List.fold_left2 (overlap source) s l1 l2
  | (CatE _ | ListE _), (CatE _ | ListE _) -> sequences source s (parts a) (parts b)
  (* A sequence variable holds a sequence of its own element type only
     (val* does not hold BR 0). *)
  | VarE _, (CatE _ | ListE _) | (CatE _ | ListE _), VarE _ ->
      if Il.Eq.eq_typ (reduce source a.note) (reduce source b.note) then D.unify s a b
      else raise D.Unknown
  | _ -> D.unify s a b

and sequences source s p1 p2 =
  let split parts =
    let rec go before = function
      | [] -> List.rev before, None, []
      | part :: rest when is_open source part -> List.rev before, Some part, rest
      | part :: rest -> go (part :: before) rest
    in
    let before, middle, after = go [] parts in
    if List.exists (is_open source) after then raise D.Unknown else before, middle, after
  in
  let rec pairs s l1 l2 =
    match l1, l2 with
    | x :: r1, y :: r2 -> pairs (overlap source s x y) r1 r2
    | _ -> s
  in
  (* A closed sequence c against before m after: c's ends pair with before
     and after, and m is the elements between. *)
  let closed s c (b, m, a) =
    let s = pairs (pairs s c b) (List.rev c) (List.rev a) in
    let inner = List.length c - List.length b - List.length a in
    if inner < 0 then raise D.Clash
    else overlap source s m {m with it = ListE (take inner (drop (List.length b) c))}
  in
  match split p1, split p2 with
  | (b1, Some m1, a1), (b2, Some m2, a2) ->
      let s = pairs (pairs s b1 b2) (List.rev a1) (List.rev a2) in
      if List.length b1 = List.length b2 && List.length a1 = List.length a2
      then overlap source s m1 m2 else raise D.Unknown
  | (c, None, _), (b, Some m, a) | (b, Some m, a), (c, None, _) -> closed s c (b, m, a)
  | (c1, None, _), (c2, None, _) ->
      let s = pairs s c1 c2 in
      if List.length c1 = List.length c2 then s else raise D.Clash

(* Extend s so that a and b are the same term. *)
let rec align source s (a : exp) (b : exp) =
  let a = normal source s a and b = normal source s b in
  match a.it, b.it with
  | CmpE (op1, _, l1, r1), CmpE (op2, _, l2, r2) when op1 = op2 ->
      align source (align source s l1 l2) r1 r2
  | DotE (e1, a1), DotE (e2, a2) when Xl.Atom.eq a1 a2 -> align source s e1 e2
  | IdxE (x1, i1), IdxE (x2, i2) -> align source (align source s x1 x2) i1 i2
  | _ -> overlap source s a b

let align_prem source s (p1 : prem) (p2 : prem) =
  match p1.it, p2.it with
  | IfPr e1, IfPr e2 -> align source s e1 e2
  | LetPr (_, e1, e1'), LetPr (_, e2, e2') -> align source (align source s e1 e2) e1' e2'
  | RulePr (id1, _, _, e1), RulePr (id2, _, _, e2) when id1.it = id2.it -> align source s e1 e2
  | _ -> raise D.Unknown

let renaming s =
  List.for_all (fun (_, (e : exp)) -> match e.it with VarE _ -> true | _ -> false) s
  && (let targets = List.map (fun (_, (e : exp)) -> Il.Print.string_of_exp e) s in
      List.length (List.sort_uniq compare targets) = List.length targets)

(* Equal up to renaming: the translation merges them. *)
let equal source s kept1 kept2 =
  List.length kept1 = List.length kept2
  && match List.fold_left2 (align_prem source) s kept1 kept2 with
     | s -> renaming s
     | exception (D.Clash | D.Unknown) -> false

(* Exclusive: an equation e = x of each with the same e names one value,
   and then a condition of one contradicts a condition of the other. *)
let exclusive source s kept1 kept2 =
  let defines (prem : prem) =
    match prem.it with
    | IfPr {it = CmpE (`EqOp, _, e, {it = VarE x; _}); _} -> Some (e, x.it)
    | _ -> None
  in
  let s =
    List.fold_left
      (fun s p1 ->
        List.fold_left
          (fun s p2 ->
            match defines p1, defines p2 with
            | Some (e1, x1), Some (e2, x2) when x1 <> x2
                && Il.Eq.eq_exp (normal source s e1) (normal source s e2) ->
                (x1, VarE (x2 $ no_region) $$ no_region % (TupT [] $ no_region)) :: s
            | _ -> s)
          s kept2)
      s kept1
  in
  let conditions kept = List.map (normal source s) (D.conditions kept) in
  List.exists
    (fun a -> List.exists (fun b -> D.contradicts source [] a b) (conditions kept2))
    (conditions kept1)

type focus = { relation : string; name : string; rule : rule; mixop : mixop; positions : int list;
               extended : int -> int list option }

(* The rule renamed apart: its inputs and its premises by position. *)
let renamed suffix focus =
  let RuleD (_, _, _, exp, prems) = focus.rule.it in
  let prems = List.filter (fun prem -> within focus.rule.at prem.at) prems in
  let _, exp, prems = D.rename suffix ([], exp, prems) in
  let inputs =
    match execution_input_count focus.mixop with
    | Some count -> take count (components focus.mixop exp)
    | None -> components focus.mixop exp
  in
  inputs, List.mapi (fun index prem -> index + 1, prem) prems

(* Fine when the inputs clash, or the kept premises make the rules equal or
   exclusive; None when the overlap is unknown. *)
let fine source f1 f2 k1 k2 =
  let i1, n1 = renamed "1" f1 and i2, n2 = renamed "2" f2 in
  match List.fold_left2 (overlap source) [] i1 i2 with
  | exception D.Clash -> Some true
  | exception (D.Unknown | Invalid_argument _) -> None
  | s ->
      let kept numbered positions = List.map (fun index -> List.assoc index numbered) positions in
      let p1 = kept n1 k1 and p2 = kept n2 k2 in
      Some (equal source s p1 p2 || exclusive source s p1 p2)

(* The fewest next premises (k1, k2) that make a pair fine. *)
let repair source f1 f2 =
  let candidates =
    List.concat_map (fun total -> List.init (total + 1) (fun k1 -> k1, total - k1)) (List.init 8 Fun.id)
  in
  List.find_map
    (fun (k1, k2) ->
      match f1.extended k1, f2.extended k2 with
      | Some e1, Some e2 when fine source f1 f2 e1 e2 = Some true -> Some (k1, k2)
      | _ -> None)
    candidates

let analyze ~partial source =
  let notes = ref [] in
  let note text = notes := text :: !notes in
  let foci =
    focus_rules source
    |> List.filter_map (fun (relation, mixop, rule) ->
         let name = rule_name rule in
         let positions, unselectable, why, extended = deciding ~partial source rule mixop in
         if unselectable then begin
           note (relation.it ^ "/" ^ name ^ ": a premise deciding the focus is not an if, let, or relation premise (an iterated one), so it gets no identifyFocus");
           None
         end
         else Some ({relation = relation.it; name; rule; mixop; positions; extended}, why))
  in
  (* Extra premises per rule: the most any of its pairs needs. *)
  let extra = Hashtbl.create 16 in
  let get f = Option.value ~default:0 (Hashtbl.find_opt extra (f.relation, f.name)) in
  let rec pairs = function [] -> [] | x :: rest -> List.map (fun y -> x, y) rest @ pairs rest in
  let foci_only = List.map fst foci in
  List.iter
    (fun (f1, f2) ->
      match fine source f1 f2 f1.positions f2.positions with
      | Some true -> ()
      | None -> ()
      | Some false ->
          match repair source f1 f2 with
          | Some (k1, k2) ->
              Hashtbl.replace extra (f1.relation, f1.name) (max k1 (get f1));
              Hashtbl.replace extra (f2.relation, f2.name) (max k2 (get f2))
          (* Rules with different inputs that overlap (ctxt-label and
             return_call_ref-label) each get their own focus rule, as the
             translation contract says; no premise separates them. *)
          | None -> ())
    (pairs foci_only);
  let final f = Option.value ~default:f.positions (f.extended (get f)) in
  List.iter
    (fun (f1, f2) ->
      if get f1 + get f2 > 0 && fine source f1 f2 (final f1) (final f2) = Some false then
        note (f1.relation ^ "/" ^ f1.name ^ " and " ^ f2.name ^ " may give the same focus"))
    (pairs foci_only);
  let results =
    List.filter_map
      (fun (f, why) ->
        let positions = final f in
        let target = Rule (f.relation, f.name) in
        let existing = texts "identifyFocus" (rule_hints source f.relation f.name) in
        let text = String.concat " " (List.map string_of_int positions) in
        let reason =
          (if f.positions = [] then "" else "premises " ^ String.concat " " (List.map string_of_int f.positions) ^ " decide " ^ why)
          ^ (if get f = 0 then ""
             else (if f.positions = [] then "" else "; ") ^ "the next " ^ string_of_int (get f)
                  ^ " premise(s) keep it from giving the same focus as another rule")
        in
        if positions = [] then None
        else if existing <> [] && existing <> [text] then begin
          note (f.relation ^ "/" ^ f.name ^ ": source has identifyFocus " ^ String.concat " " existing
                ^ ", the analysis gives \"" ^ text ^ "\"");
          None
        end
        else
          Some {target; hint = Printf.sprintf "identifyFocus %S" text; status = Proven;
                reason = "focus rule; " ^ reason})
      foci
  in
  results, List.rev !notes
