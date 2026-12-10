(* maude_kind.

   A definition is declared with ~> when some input of its declared types
   may have no result (Maude manual §3.5, §4.7: with ->, a call with no
   equation, or one whose equation gives an error term, has a sort but no
   value of it). The analysis is a may analysis, solved to a fixpoint: a
   definition may have no result when

   - the heads of its clauses whose premises cannot fail do not cover every
     input of the parameter types ($signif: 32 and 64 only; $free_instr: no
     clause for FRAME_). An otherwise clause covers its head;
   - a clause's result may have no value: an index, slice or update path
     out of range, e!, an uncase of a type with several cases, a narrowing
     conversion, a division by a value that may be 0, a subtraction on nat,
     an iteration of a given length or over several lists, or a call of a
     definition that may have no result.

   A value built by a case with premises (iN: i < 2^N) is not counted: the
   translator checks those premises itself and then declares the definition
   with ~> (Def case_checks).

   A premise can fail unless it binds fresh variables to an expression that
   has a value. Builtins (hint(builtin)) and definitions without clauses
   ($utf8) are implemented by hand in the builtin Maude files, with the
   user's maude_kind; definitions evaluated by
   rewriting (maude_rule, membership choices) are requests and get none. *)

open Util.Source
open Il.Ast
open Source

(* Coverage of clause heads (Maranget, "Warnings for pattern matching"). *)

type pat = Any | Con of string * pat list | Opaque

(* The constructors of a column and their argument types; None when the
   values are not given by finitely many constructors (numbers, text,
   records, a family applied to an unknown argument). *)
type constructors = (string * typ list) list option

let case_key mixop = Il.Print.string_of_mixop mixop

let case_types (typ : typ) = match typ.it with TupT fields -> List.map snd fields | _ -> [typ]

let variant cases = Some (List.map (fun (m, (t, _, _), _) -> case_key m, case_types t) cases)

let rec signature source depth (typ : typ) : constructors =
  if depth > 8 then None
  else
    match (reduce source typ).it with
    | BoolT -> Some [("true", []); ("false", [])]
    | IterT (t, List) -> Some [("nil", []); ("cons", [t; IterT (t, List) $ typ.at])]
    | IterT (t, List1) -> Some [("cons", [t; IterT (t, List) $ typ.at])]
    | IterT (t, Opt) -> Some [("none", []); ("some", [t])]
    | TupT fields -> Some [("tuple", List.map snd fields)]
    | VarT _ ->
        begin match Il.Eval.reduce_typdef source.env (reduce source typ) with
        | Ok {it = VariantT cases; _} -> variant cases
        | Ok {it = AliasT t; _} -> signature source (depth + 1) t
        | Ok {it = StructT _; _} | Error _ -> None
        end
    | IterT (_, ListN _) | NumT _ | TextT -> None

let signature source typ = signature source 0 typ

let arity source typ key =
  match signature source typ with
  | Some cs -> Option.map List.length (List.assoc_opt key cs)
  | None -> None

(* An iteration of fresh variables, at any depth, matches every list. *)
let rec fresh_iteration seen (exp : exp) =
  match exp.it with
  | VarE x -> not (List.mem x.it seen)
  | IterE (body, ((List | Opt), bindings)) ->
      fresh_iteration seen body
      && List.for_all (fun (_, (e : exp)) -> match e.it with VarE x -> not (List.mem x.it seen) | _ -> false) bindings
  | _ -> false

(* The alternatives of a head pattern; seen holds the variables of the row
   so far (a repeated variable constrains the value). *)
let rec pattern source seen (exp : exp) : pat list =
  let product exps = List.fold_right (fun e acc ->
      List.concat_map (fun p -> List.map (fun rest -> p :: rest) acc) (pattern source seen e)) exps [[]]
  in
  let rec list = function
    | [] -> [Con ("nil", [])]
    | e :: es ->
        List.concat_map (fun h -> List.map (fun t -> Con ("cons", [h; t])) (list es)) (pattern source seen e)
  in
  match exp.it with
  | (VarE _ | IterE _) when fresh_iteration !seen exp ->
      seen := Names.elements Il.Free.(free_exp exp).varid @ !seen; [Any]
  | IterE ({it = VarE _; _}, (ListN ({it = VarE n; _}, None), [(_, {it = VarE xs; _})]))
    when not (List.mem n.it !seen || List.mem xs.it !seen) ->
      seen := n.it :: xs.it :: !seen; [Any]
  | SubE (inner, sub, _) ->
      begin match pattern source seen inner, signature source sub with
      | [Any], Some cs -> List.map (fun (key, args) -> Con (key, List.map (fun _ -> Any) args)) cs
      | pats, _ -> pats
      end
  | CaseE (m, payload, _) ->
      let key = case_key m in
      let args =
        match payload.it, arity source exp.note key with
        | TupE es, Some n when List.length es = n -> es
        | _, Some 1 -> [payload]
        | TupE es, _ -> es
        | _ -> [payload]
      in
      List.map (fun ps -> Con (key, ps)) (product args)
  | BoolE b -> [Con (string_of_bool b, [])]
  | TupE es -> List.map (fun ps -> Con ("tuple", ps)) (product es)
  | ListE es -> list es
  | OptE None -> [Con ("none", [])]
  | OptE (Some e) -> List.map (fun p -> Con ("some", [p])) (pattern source seen e)
  | CatE ({it = ListE es; _}, rest) ->
      let rec prefix = function
        | [] -> pattern source seen rest
        | e :: es ->
            List.concat_map (fun h -> List.map (fun t -> Con ("cons", [h; t])) (prefix es)) (pattern source seen e)
      in
      prefix es
  | _ -> [Opaque]

(* Whether the rows match every input described by the columns: a column is
   a pattern that the inputs match (Any: every value) and the constructors of
   its type. *)
let rec covers source rows (columns : (pat * constructors) list) =
  match columns with
  | [] -> rows <> []
  | (query, cons) :: rest ->
      let specialize key n =
        List.filter_map
          (function
            | Con (key', ps) :: row when key' = key && List.length ps = n -> Some (ps @ row)
            | Any :: row -> Some (List.init n (fun _ -> Any) @ row)
            | _ -> None)
          rows
      in
      let arguments key n =
        match cons with
        | Some cs ->
            begin match List.assoc_opt key cs with
            | Some ts when List.length ts = n -> List.map (signature source) ts
            | _ -> List.init n (fun _ -> None)
            end
        | None -> List.init n (fun _ -> None)
      in
      match query, cons with
      | Con (key, qs), _ ->
          let n = List.length qs in
          covers source (specialize key n) (List.combine qs (arguments key n) @ rest)
      | Opaque, _ -> false
      | Any, Some [] -> true
      | Any, Some cs
        when List.for_all (fun (key, _) ->
                 List.exists (function Con (key', _) :: _ -> key' = key | _ -> false) rows) cs ->
          List.for_all
            (fun (key, ts) ->
              covers source (specialize key (List.length ts))
                (List.map (fun t -> Any, signature source t) ts @ rest))
            cs
      | Any, _ ->
          covers source (List.filter_map (function Any :: row -> Some row | _ -> None) rows) rest

(* The inputs of a definition, as columns: one list of columns per instance
   of the first parameter whose type is a family applied to earlier
   parameters ($testop_(numtype, testop_(numtype), ...): no inputs for Fnn),
   since the values of that type depend on them. *)
let inputs source (params : param list) =
  let params = List.filter_map (fun p -> match p.it with ExpP (x, t) -> Some (x.it, t) | _ -> None) params in
  let plain = List.map (fun (_, t) -> Any, signature source t) params in
  let index x = List.find_index (fun (y, _) -> y = x) params in
  let dependent (t : typ) =
    match t.it with
    | VarT (family, args) ->
        let names = List.map (fun a -> match a.it with ExpA {it = VarE x; _} -> index x.it | _ -> None) args in
        let insts =
          List.concat_map
            (fun def -> match def.it with TypD (id, _, insts) when id.it = family.it -> insts | _ -> [])
            source.defs
        in
        if args = [] || List.mem None names || insts = [] then None
        else Some (List.filter_map Fun.id names, insts)
    | _ -> None
  in
  let instance k columns (inst : inst) =
    let InstD (quants, args, deftyp) = inst.it in
    let values =
      match deftyp.it with
      | VariantT cases -> variant cases
      | AliasT t -> signature source t
      | StructT _ -> None
    in
    match () with
    | () when List.length args = List.length columns ->
        let quant x = List.find_map (fun q -> match q.it with ExpP (y, t) when y.it = x -> Some t | _ -> None) quants in
        let column (arg : arg) =
          match arg.it with
          | ExpA {it = VarE x; _} -> Option.map (fun t -> [Any, signature source t]) (quant x.it)
          | ExpA e -> Some (List.map (fun p -> p, None) (pattern source (ref []) e))
          | _ -> None
        in
        let fixed = List.map column args in
        if List.mem None fixed then None
        else
          let product =
            List.fold_right
              (fun alternatives acc -> List.concat_map (fun c -> List.map (fun rest -> c :: rest) acc) alternatives)
              (List.filter_map Fun.id fixed) [[]]
          in
          Some
            (List.map
               (fun fixed ->
                 let fixed = List.combine columns fixed in
                 List.mapi
                   (fun i c ->
                     if i = k then (Any, values)
                     else match List.assoc_opt i fixed with
                       | Some (p, None) -> (p, snd c)
                       | Some column -> column
                       | None -> c)
                   plain)
               product)
    | _ -> None
  in
  match List.find_mapi (fun k (_, t) -> Option.map (fun d -> k, d) (dependent t)) params with
  | Some (k, (columns, insts)) ->
      let queries = List.map (instance k columns) insts in
      if List.mem None queries then [plain] else List.concat (List.filter_map Fun.id queries)
  | None -> [plain]

(* Failure of expressions and premises. *)

let rank = function `NatT -> 0 | `IntT -> 1 | `RatT -> 2 | `RealT -> 3

let several_cases source (exp : exp) =
  match Il.Eval.reduce_typdef source.env exp.note with
  | Ok {it = VariantT [_]; _} -> false
  | _ -> true

(* A divisor that is never 0: a positive literal or a power of 2. *)
let rec nonzero (exp : exp) =
  match exp.it with
  | NumE (`Nat n) -> Z.gt n Z.zero
  | BinE (`PowOp, _, {it = NumE (`Nat n); _}, _) -> Z.gt n Z.zero
  | CvtE (e, _, _) | SubE (e, _, _) -> nonzero e
  | _ -> false

(* The first subexpression of exp that may have no value, with why. *)
let rec fails source partial (exp : exp) =
  let here why = Some (why, exp) in
  let first exps = List.find_map (fails source partial) exps in
  let rec path (p : path) =
    match p.it with
    | RootP -> None
    | IdxP _ | SliceP _ -> here "an update path index"
    | DotP (p, _) -> path p
  in
  match exp.it with
  | CallE (id, args) ->
      if partial id.it args then here ("a call of $" ^ id.it)
      else first (List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args)
  | IdxE (e1, e2) -> (match first [e1; e2] with None -> here "an index" | r -> r)
  | SliceE (e1, e2, e3) -> (match first [e1; e2; e3] with None -> here "a slice" | r -> r)
  | UpdE (e1, p, e2) | ExtE (e1, p, e2) ->
      (match first [e1; e2] with None -> path p | r -> r)
  | TheE e -> (match fails source partial e with None -> here "e!" | r -> r)
  | UncaseE (e, _) ->
      (match fails source partial e with None when several_cases source e -> here "an uncase" | r -> r)
  | CvtE (e, from, into) ->
      (match fails source partial e with None when rank into < rank from -> here "a narrowing conversion" | r -> r)
  | BinE (op, optyp, e1, e2) ->
      begin match first [e1; e2] with
      | Some r -> Some r
      | None ->
          match op, optyp with
          | (`DivOp | `ModOp), _ when not (nonzero e2) -> here "a division"
          | `SubOp, `NatT -> here "a subtraction on nat"
          | _ -> None
      end
  | CaseE (_, payload, _) -> fails source partial payload
  | IterE (body, (iter, bindings)) ->
      begin match first (body :: List.map snd bindings) with
      | Some r -> Some r
      | None ->
          match iter, bindings with
          | ListN _, _ :: _ -> here "an iteration of a given length"
          | _, _ :: _ :: _ -> here "an iteration over several lists"
          | _ -> None
      end
  | UnE (_, _, e) | ProjE (e, _) | DotE (e, _) | LiftE e | LenE e | SubE (e, _, _) -> fails source partial e
  | OptE (Some e) -> fails source partial e
  | CmpE (_, _, e1, e2) | CompE (e1, e2) | MemE (e1, e2) | CatE (e1, e2) -> first [e1; e2]
  | TupE es | ListE es -> first es
  | StrE (fields, _) -> first (List.map snd fields)
  | VarE _ | BoolE _ | NumE _ | TextE _ | OptE None -> None

(* A pattern that binds only fresh variables matches every value. *)
let rec irrefutable bound (exp : exp) =
  match exp.it with
  | VarE x -> not (Names.mem x.it bound)
  | TupE es -> List.for_all (irrefutable bound) es
  | IterE ({it = VarE _; _}, (_, [(_, {it = VarE xs; _})])) -> not (Names.mem xs.it bound)
  | SubE (e, _, _) -> irrefutable bound e
  | _ -> false

let rec premise_fails source partial bound (prem : prem) =
  match prem.it with
  | IfPr {it = CmpE (`EqOp, _, lhs, rhs); _} when irrefutable bound lhs ->
      Option.map fst (fails source partial rhs)
  | IfPr {it = CmpE (`EqOp, _, lhs, rhs); _} when irrefutable bound rhs ->
      Option.map fst (fails source partial lhs)
  | LetPr (_, lhs, rhs) when irrefutable bound lhs -> Option.map fst (fails source partial rhs)
  | IfPr _ | LetPr _ -> Some "a condition"
  | RulePr (id, _, _, _) -> Some ("a premise on " ^ id.it)
  | IterPr (inner, _) -> premise_fails source partial bound inner
  | ElsePr -> None

let expressions args = List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args

let head_rows source args =
  let seen = ref [] in
  List.fold_right
    (fun e acc -> List.concat_map (fun p -> List.map (fun rest -> p :: rest) acc) (pattern source seen e))
    (expressions args) [[]]

let negation = function
  | `LtOp -> `GeOp | `GeOp -> `LtOp | `GtOp -> `LeOp | `LeOp -> `GtOp
  | `EqOp -> `NeOp | `NeOp -> `EqOp

(* Two clauses with the same head and complementary conditions on operands
   that have values together cover their head ($imin_: i_1 <= i_2, i_1 > i_2). *)
let complementary source partial (clauses : clause list) (clause : clause) =
  let DefD (_, args, _, prems) = clause.it in
  match prems with
  | [{it = IfPr {it = CmpE (op, _, e1, e2); _}; _}] when fails source partial e1 = None && fails source partial e2 = None ->
      let text = Il.Print.string_of_exp in
      List.exists
        (fun (other : clause) ->
          let DefD (_, args', _, prems') = other.it in
          Il.Print.string_of_args args' = Il.Print.string_of_args args
          && match prems' with
             | [{it = IfPr {it = CmpE (op', _, e1', e2'); _}; _}] ->
                 op' = negation op && text e1' = text e1 && text e2' = text e2
             | _ -> false)
        clauses
  | _ -> false

(* The head rows of the clauses whose premises cannot fail. *)
let safe_rows source partial (clauses : clause list) =
  let safe clause =
    let DefD (_, args, _, prems) = clause.it in
    let bound = ref Il.Free.(free_args args).varid in
    List.for_all
      (fun prem ->
        let ok = premise_fails source partial !bound prem = None in
        bound := Names.union !bound Il.Free.(free_prem prem).varid;
        ok)
      prems
  in
  List.concat_map
    (fun clause ->
      let DefD (_, args, _, _) = clause.it in
      if safe clause || complementary source partial clauses clause then head_rows source args else [])
    clauses

type verdict =
  | Total
  | Result of string  (* a result may have no value *)
  | Uncovered of string  (* the safe clause heads leave inputs uncovered *)

let judge source partial (params : param list) (clauses : clause list) =
  if clauses = [] then Total  (* implemented by hand, like a builtin *)
  else
    let results =
      List.find_map
        (fun clause ->
          let DefD (_, _, rhs, _) = clause.it in
          Option.map
            (fun (why, (e : exp)) -> "its result may have no value: " ^ why ^ " at " ^ region_string e.at)
            (fails source partial rhs))
        clauses
    in
    match results with
    | Some why -> Result why
    | None ->
        let rows = safe_rows source partial clauses in
        if List.for_all (covers source rows) (inputs source params) then Total
        else
          let failing =
            List.find_map
              (fun clause ->
                let DefD (_, args, _, prems) = clause.it in
                let bound = ref Il.Free.(free_args args).varid in
                List.find_map
                  (fun prem ->
                    let r = premise_fails source partial !bound prem in
                    bound := Names.union !bound Il.Free.(free_prem prem).varid;
                    Option.map (fun why -> why ^ " at " ^ region_string prem.at) r)
                  prems)
              clauses
          in
          Uncovered ("its clauses without failing premises do not cover every input"
                     ^ match failing with Some why -> " (" ^ why ^ " may fail)" | None -> "")

let rec closed = function Opaque -> false | Any -> true | Con (_, ps) -> List.for_all closed ps

(* The columns of a call: a constructor argument takes only its value, an
   argument injected from a subtype only values of that subtype ($size(Inn)
   for $size(valtype)). *)
let call_columns source (params : param list) args =
  let params = List.filter (fun p -> match p.it with ExpP _ -> true | _ -> false) params in
  let args = expressions args in
  if List.length params <> List.length args then None
  else
    Some
      (List.map
         (fun (arg : exp) ->
           match arg.it, pattern source (ref []) arg with
           | SubE (_, sub, _), _ -> Some (Any, signature source sub)
           | _, [p] when closed p -> Some (p, None)
           | _ -> None)
         args)

let analyze source =
  let defs = definitions source in
  let hinted name hint = has hint (definition_hints source name) in
  let request name =
    hinted name "maude_rule"
    || List.exists
         (fun (id, _, clauses) -> id.it = name && List.exists Rewrites.choice clauses)
         defs
  in
  let params_of name =
    List.find_map
      (fun def -> match def.it with DecD (id, params, _, _) when id.it = name -> Some params | _ -> None)
      source.defs
    |> Option.value ~default:[]
  in
  let clauses_of name =
    List.find_map (fun (id, _, clauses) -> if id.it = name then Some clauses else None) defs
    |> Option.value ~default:[]
  in
  let hand name = hinted name "builtin" || clauses_of name = [] in
  let table = Hashtbl.create 64 in
  let visiting = ref [] in
  (* A call may have no result if the callee may have none; when the callee
     only leaves inputs uncovered, the call's own argument types decide. *)
  let rec partial name args =
    request name || (hand name && hinted name "maude_kind")
    ||
    match Hashtbl.find_opt table name with
    | None -> false
    | Some (Result _) | Some Total -> true
    | Some (Uncovered _) when List.mem name !visiting -> true
    | Some (Uncovered _) ->
        let params = params_of name in
        match call_columns source params args with
        | None -> true
        | Some call ->
            visiting := name :: !visiting;
            let rows = safe_rows source partial (clauses_of name) in
            visiting := List.tl !visiting;
            not (List.for_all
                   (fun query ->
                     covers source rows (List.map2 (fun c q -> Option.value c ~default:q) call query))
                   (inputs source params))
  in
  let judged = List.filter (fun (id, _, _) -> not (hand id.it || request id.it)) defs in
  let rec fix () =
    let changed = ref false in
    List.iter
      (fun (id, _, clauses) ->
        if not (Hashtbl.mem table id.it) then
          match judge source partial (params_of id.it) clauses with
          | Total -> ()
          | verdict -> Hashtbl.replace table id.it verdict; changed := true)
      judged;
    if !changed then fix ()
  in
  fix ();
  (* The translation takes no maude_kind on a definition with def
     parameters; such a definition is reported instead. *)
  let higher name = List.exists (fun p -> match p.it with DefP _ -> true | _ -> false) (params_of name) in
  List.fold_right
    (fun (id, _, _) (results, notes) ->
      match Hashtbl.find_opt table id.it with
      | Some (Result why | Uncovered why) when higher id.it ->
          results, ("$" ^ id.it ^ " may have no result (" ^ why ^ "), but takes def parameters, so it stays ->") :: notes
      | Some (Result why | Uncovered why) ->
          {target = Definition id.it; hint = "maude_kind"; status = Proven;
           reason = "an input may have no result: " ^ why} :: results, notes
      | Some Total | None -> results, notes)
    judged ([], [])
