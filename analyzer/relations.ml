(* maude_check and maude_compute.

   A relation without ~> is translated only with one of these hints, so a
   relation needs one when the translation reaches it: a premise of an
   execution rule, of a definition clause, or of a rule of a relation that
   needs one, unless that clause or rule assumes it (maude_assume).

   At each such premise the variables bound so far are those of the inputs
   (conclusion inputs of a rule, arguments of a clause) and of the earlier
   premises. A relation is computed when some premise leaves a variable of
   its outputs (the arguments after its : or ~~) unbound; it is checked when
   every premise gives all its arguments.

   A computed relation must be functional. Proven when its rules, apart from
   a maude_subsume rule, have pairwise clashing inputs (a different
   constructor or literal at the same position) and bind no variable by
   membership; otherwise Assumed.

   maude_subsume: a rule of a computed relation R that uses R on its own
   inputs, R: in : o', and only checks its output o against o' (Ref_ok/sub:
   -- Ref_ok: s |- ref : rt'  -- Reftype_sub: {} |- rt' <: rt). Its output is
   not computed, so it is R's check form. Proven (techrep, Lemma subsume)
   when (S0) the rule's inputs are distinct variables, its check's first
   arguments depend only on them and no other premise mentions o'; (S1) R
   without the rule is functional; (S2) the check is transitive by its rules
   (Transitive.prove); (S3) the check is reflexive at the output of every
   other rule, whose premises also give the rule's other premises that are
   not assumed (Transitive.reflexive); and (S4) no other use of R leaves its
   output unbound. Otherwise Assumed. *)

open Util.Source
open Il.Ast
open Source

type use = {relation : string; site : string; unbound : string list}

let execution_relations source =
  relations source
  |> List.filter_map (fun (id, mixop, _, _) -> if is_execution mixop then Some id.it else None)

(* The uses in premises, in order, from the variables bound before them. *)
let premise_uses ~execution ~assumed site bound prems =
  let uses = ref [] in
  let rec visit bound prem =
    match prem.it with
    | RulePr (id, _, mixop, exp)
      when not (List.mem id.it execution || List.mem id.it assumed) ->
        let outputs =
          match compute_input_count mixop with
          | Some count -> drop count (components mixop exp)
          | None -> []
        in
        let unbound = Names.diff (free_vars outputs) bound |> Names.elements in
        uses := {relation = id.it; site; unbound} :: !uses
    | IterPr (inner, (_, generators)) ->
        let bound =
          List.fold_left
            (fun bound (x, source) ->
              if Names.subset (free_vars [source]) bound then Names.add x.it bound else bound)
            bound generators
        in
        visit bound inner
    | RulePr _ | IfPr _ | LetPr _ | ElsePr -> ()
  in
  ignore
    (List.fold_left
       (fun bound prem ->
         visit bound prem;
         Names.union bound Il.Free.(free_prem prem).varid)
       bound prems);
  List.rev !uses

let rule_uses source ~execution ~inputs relation rule =
  let RuleD (rule_id, _, mixop, exp, prems) = rule.it in
  let assumed = texts "maude_assume" (rule_hints source relation.it rule_id.it) in
  let components = components mixop exp in
  let bound = free_vars (match inputs with Some n -> take n components | None -> components) in
  premise_uses ~execution ~assumed
    (relation.it ^ "/" ^ rule_id.it ^ " (" ^ region_string rule.at ^ ")") bound prems

let clause_uses source ~execution (id, _, clauses) =
  let assumed = texts "maude_assume" (definition_hints source id.it) in
  List.concat_map
    (fun clause ->
      let DefD (_, args, _, prems) = clause.it in
      premise_uses ~execution ~assumed
        ("$" ^ id.it ^ " (" ^ region_string clause.at ^ ")")
        Il.Free.(free_args args).varid prems)
    clauses

(* Inputs that no single value matches in both: different constructors or
   literals at the same position. *)
let rec clash (left : exp) (right : exp) =
  match left.it, right.it with
  | SubE (left, _, _), _ -> clash left right
  | _, SubE (right, _, _) -> clash left right
  | CaseE (m1, a1, _), CaseE (m2, a2, _) -> not (Xl.Mixop.eq m1 m2) || clash a1 a2
  | TupE l1, TupE l2 when List.length l1 = List.length l2 -> List.exists2 clash l1 l2
  | NumE n1, NumE n2 -> n1 <> n2
  | BoolE b1, BoolE b2 -> b1 <> b2
  | TextE t1, TextE t2 -> t1 <> t2
  | _ -> false

let membership_choice inputs prems =
  let bound = ref (free_vars inputs) in
  List.exists
    (fun prem ->
      let choice =
        match prem.it with
        | IfPr {it = MemE (element, _); _} ->
            not (Names.subset Il.Free.(free_exp element).varid !bound)
        | _ -> false
      in
      bound := Names.union !bound Il.Free.(free_prem prem).varid;
      choice)
    prems

(* (S0) The subsumption rule applies to every input and its check is the
   same at every step: the conclusion's inputs are distinct variables (so
   the check equation's head matches every input), the check's first
   arguments mention only them, and no premise other than the inner use and
   the check mentions the inner output o'. *)
let subsume_shape ~inner ~check inputs prefix o' prems =
  let variable (e : exp) =
    match e.it with
    | VarE x -> Some x.it
    | IterE ({it = VarE x; _}, ((List | Opt), [(x', {it = VarE xs; _})])) when x.it = x'.it -> Some xs.it
    | _ -> None  (* an injection or a constructor matches only some inputs *)
  in
  let names = List.map variable inputs in
  List.for_all Option.is_some names
  && (let names = List.filter_map Fun.id names in
      List.length (List.sort_uniq compare names) = List.length names)
  && Names.subset (free_vars prefix) (free_vars inputs)
  && List.for_all
       (fun (k, prem) -> k = inner || k = check || not (Names.mem o' Il.Free.(free_prem prem).varid))
       (List.mapi (fun k prem -> k, prem) prems)

(* (S3) At the output o_r of every other rule r of R, check(p, o_r, o_r)
   holds, and so does every premise of the subsumption rule on its output
   that is not assumed, from the facts r's premises give. The subsumption
   rule is renamed apart, and its inputs and output replaced by r's. *)
let reflexive_outputs source ~assumed ~inner ~check mixop count sub rules =
  let RuleD (sub_id, _, _, sub_exp, sub_prems) = sub.it in
  let _, sub_exp, sub_prems = Disjoint.rename "sub" ([], sub_exp, sub_prems) in
  let sub_parts = components mixop sub_exp in
  let sub_inputs = take count sub_parts in
  let check_name, checked =
    match Transitive.judgement (List.nth sub_prems check) with
    | Some (r, xs) -> r, (match Transitive.split xs with Some (prefix, _, o) -> Some (prefix, o) | None -> None)
    | None -> "", None
  in
  (* every premise but the inner use and the check, unless assumed *)
  let side =
    List.filteri
      (fun k prem ->
        k <> inner && k <> check
        && match prem.it with RulePr (id, _, _, _) -> not (List.mem id.it assumed) | _ -> true)
      sub_prems
  in
  let check = check_name in
  match checked, drop count sub_parts with
  | Some (prefix, ({it = VarE o; _})), [{it = VarE o'; _}] when o.it = o'.it ->
      List.for_all
        (fun rule ->
          let RuleD (rule_id, _, _, exp, prems) = rule.it in
          rule_id.it = sub_id.it
          ||
          let parts = components mixop exp in
          match drop count parts with
          | [output] ->
              let subst =
                List.fold_left2
                  (fun subst (input : exp) (actual : exp) ->
                    match input.it with
                    | VarE x -> Il.Subst.add_varid subst x actual
                    | _ -> subst)
                  (Il.Subst.add_varid Il.Subst.empty o output) sub_inputs (take count parts)
              in
              let facts = Transitive.invert source 3 [] (List.filter_map Transitive.judgement prems) in
              Transitive.reflexive source 3 check (List.map (Il.Subst.subst_exp subst) prefix) output facts
              && List.for_all
                   (fun prem ->
                     match Transitive.judgement (Il.Subst.subst_prem subst prem) with
                     | Some j -> List.exists (Transitive.same [] j) facts
                     | None -> false)
                   side
          | _ -> false)
        rules
  | _ -> false

(* The subsumption rules of computed relation R (see above): a premise
   R: in : o' on the conclusion's inputs, and an output that no premise
   binds. Premises of computed relations and if/let premises bind their
   variables; a checked or assumed relation binds none. *)
let subsumptions source ~computed relation mixop count rules =
  List.filter_map
    (fun rule ->
      let RuleD (rule_id, _, _, exp, prems) = rule.it in
      let assumed = texts "maude_assume" (rule_hints source relation.it rule_id.it) in
      let parts = components mixop exp in
      let inputs = take count parts and outputs = drop count parts in
      let recursive =
        List.exists
          (fun prem ->
            match prem.it with
            | RulePr (id, _, mixop', exp') when id.it = relation.it ->
                Il.Eq.eq_list Il.Eq.eq_exp (take count (components mixop' exp')) inputs
            | _ -> false)
          prems
      in
      let bound =
        List.fold_left
          (fun bound prem ->
            match prem.it with
            | RulePr (id, _, _, _) when List.mem id.it assumed -> bound
            | RulePr (id, _, _, _) when not (List.mem id.it computed) -> bound
            | ElsePr -> bound
            | RulePr _ | IfPr _ | LetPr _ | IterPr _ ->
                Names.union bound Il.Free.(free_prem prem).varid)
          (free_vars inputs) prems
      in
      let unbound = Names.diff (free_vars outputs) bound in
      if recursive && not (Names.is_empty unbound) then
        let checks =
          List.filter_map
            (fun prem ->
              match prem.it with
              | RulePr (id, _, _, _)
                when not (List.mem id.it assumed)
                     && not (Names.is_empty (Names.inter unbound Il.Free.(free_prem prem).varid)) ->
                  Some id.it
              | _ -> None)
            prems
        in
        (* The proof: o is the whole output, R: in : o' binds o', and a check
           S(p, o', o) relates them; S is transitive with the facts that the
           rule's other premises give about o, which hold of every middle. *)
        let proven =
          match outputs, Names.elements unbound with
          | [output], [o] when (match output.it with VarE x -> x.it = o | _ -> false) ->
              let indexed = List.mapi (fun k prem -> k, prem) prems in
              let inner =
                List.find_map
                  (fun (k, prem) ->
                    match prem.it with
                    | RulePr (id, _, mixop', exp') when id.it = relation.it
                        && Il.Eq.eq_list Il.Eq.eq_exp (take count (components mixop' exp')) inputs ->
                        begin match drop count (components mixop' exp') with
                        | [{it = VarE o'; _}] -> Some (k, o'.it)
                        | _ -> None
                        end
                    | _ -> None)
                  indexed
              in
              begin match inner with
              | None -> false
              | Some (i, o') ->
                  List.exists
                    (fun (j, prem) ->
                      match Transitive.judgement prem with
                      | Some (check, xs) when check <> relation.it && not (List.mem check assumed) ->
                          begin match Transitive.split xs with
                          | Some (prefix, {it = VarE x'; _}, {it = VarE x; _}) when x'.it = o' && x.it = o ->
                              (* Nested, the inner use's output o is the middle of a
                                 chain of checks, and the rule's other premises on o
                                 (3.0: Reftype_ok) hold of it. *)
                              let facts =
                                List.filter_map
                                  (fun (k, prem) ->
                                    match Transitive.judgement prem with
                                    | Some (r, xs) when k <> i && k <> j && Names.mem o (free_vars xs) -> Some (r, xs)
                                    | _ -> None)
                                  indexed
                              in
                              subsume_shape ~inner:i ~check:j inputs prefix o' prems
                              && Transitive.prove source check prefix output facts
                              && reflexive_outputs source ~assumed ~inner:i ~check:j mixop count rule rules
                          | _ -> false
                          end
                      | _ -> false)
                    indexed
              end
          | _ -> false
        in
        Some (rule_id.it, Names.elements unbound, checks, proven)
      else None)
    rules

(* (F2) Unambiguous patterns: a sequence has at most one part of open
   length (an iteration or sequence variable not yet bound, e^n with n
   unbound), so matching binds its variables in one way. *)
let rec unambiguous source bound (exp : exp) =
  let known (e : exp) = Names.subset Il.Free.(free_exp e).varid bound in
  let open_part (p : exp) =
    match p.it with
    | IterE (_, (ListN (n, _), _)) -> not (known n)
    | IterE (_, ((List | List1 | Opt), _)) -> not (known p)
    | VarE _ -> not (known p) && (match (reduce source p.note).it with IterT _ -> true | _ -> false)
    | _ -> false
  in
  let rec parts (e : exp) =
    match e.it with
    | CatE (a, b) -> parts a @ parts b
    | SubE (inner, _, _) -> parts inner
    | _ -> [e]
  in
  match exp.it with
  | CatE _ ->
      let ps = parts exp in
      List.length (List.filter open_part ps) <= 1 && List.for_all (unambiguous source bound) ps
  | ListE es | TupE es -> List.for_all (unambiguous source bound) es
  | CaseE (_, e, _) | SubE (e, _, _) | OptE (Some e) | IterE (e, _) -> unambiguous source bound e
  | StrE (fields, _) -> List.for_all (fun (_, e) -> unambiguous source bound e) fields
  | VarE _ | NumE _ | BoolE _ | TextE _ | OptE None -> true
  (* not a pattern (an index, a membership, a call): it binds nothing *)
  | _ -> known exp

(* (F2) Every premise of a rule binds its new variables in one way: a
   binding p = e with e bound and no rewriting call and p unambiguous; a
   computed premise on a functional relation with bound inputs and an
   unambiguous output; f(x) = e by an inverse hint (assumed); an iterated
   premise whose body does. A condition or a checked premise binds
   nothing. *)
let deterministic source ~functional ~rewriting mixop count rule =
  let RuleD (rule_id, _, _, exp, prems) = rule.it in
  let inputs = take count (components mixop exp) in
  let known bound (e : exp) = Names.subset Il.Free.(free_exp e).varid bound in
  let calls_rewriting (e : exp) =
    let found = ref false in
    let module V =
      Il.Iter.Make (struct
        include Il.Iter.Skip
        let visit_exp (e : exp) = match e.it with CallE (f, _) when rewriting f.it -> found := true | _ -> ()
      end)
    in
    V.exp e; !found
  in
  let rec binds bound (prem : prem) =
    let fresh = Names.diff Il.Free.(free_prem prem).varid bound in
    Names.is_empty fresh
    ||
    match prem.it with
    | IfPr {it = CmpE (`EqOp, _, {it = CallE (f, [{it = ExpA a; _}]); _}, r); _}
      when known bound r && has "inverse" (definition_hints source f.it) -> unambiguous source bound a
    | IfPr {it = CmpE (`EqOp, _, l, r); _} when known bound r && not (calls_rewriting r) -> unambiguous source bound l
    | IfPr {it = CmpE (`EqOp, _, l, r); _} when known bound l && not (calls_rewriting l) -> unambiguous source bound r
    | LetPr (_, l, r) when known bound r && not (calls_rewriting r) -> unambiguous source bound l
    | RulePr (id, _, mixop', exp') when List.mem id.it functional ->
        begin match compute_input_count mixop' with
        | Some n ->
            let parts = components mixop' exp' in
            List.for_all (known bound) (take n parts)
            && List.for_all (unambiguous source bound) (drop n parts)
        | None -> false
        end
    | IterPr (inner, (iter, generators)) ->
        let length = match iter with ListN (n, _) -> [n] | _ -> [] in
        List.for_all (fun (_, (g : exp)) -> known bound g) generators
        && List.for_all (known bound) length
        && binds (Names.union bound (Names.of_list (List.map (fun ((x : id), _) -> x.it) generators))) inner
    | IfPr _ | LetPr _ | RulePr _ | ElsePr -> false
  in
  let bound = free_vars inputs in
  if not (List.for_all (unambiguous source Names.empty) inputs) then
    Error ("rule " ^ rule_id.it ^ " matches its inputs in several ways")
  else
    match
      List.fold_left
        (fun (bound, bad) (prem : prem) ->
          (Names.union bound Il.Free.(free_prem prem).varid,
           match bad with Some _ -> bad | None -> if binds bound prem then None else Some prem))
        (bound, None) prems
    with
    | _, None -> Ok ()
    | _, Some prem ->
        Error ("rule " ^ rule_id.it ^ " may bind its variables in several ways at " ^ region_string prem.at)

let functional source ?(subsumed = []) ?(functional = []) ~rewriting relation mixop count rules =
  let rules =
    List.filter
      (fun rule ->
        let RuleD (rule_id, _, _, _, _) = rule.it in
        not (has "maude_subsume" (rule_hints source relation.it rule_id.it)
             || List.mem rule_id.it subsumed))
      rules
  in
  let inputs rule =
    let RuleD (_, _, _, exp, _) = rule.it in
    take count (components mixop exp)
  in
  let name rule = let RuleD (rule_id, _, _, _, _) = rule.it in rule_id.it in
  let rec overlapping = function
    | [] -> None
    | rule :: rest ->
        match
          List.find_opt (fun other -> not (List.exists2 clash (inputs rule) (inputs other))) rest
        with
        | Some other -> Some (name rule, name other)
        | None -> overlapping rest
  in
  let choices =
    List.filter
      (fun rule -> let RuleD (_, _, _, _, prems) = rule.it in membership_choice (inputs rule) prems)
      rules
  in
  let undetermined =
    List.find_map
      (fun rule ->
        match deterministic source ~functional ~rewriting mixop count rule with
        | Ok () -> None
        | Error why -> Some why)
      rules
  in
  match overlapping rules, choices, undetermined with
  | None, [], Some why -> Error why
  | None, [], None -> Ok "its rules have clashing inputs and bind their variables in one way"
  | Some (r1, r2), _, _ -> Error ("rules " ^ r1 ^ " and " ^ r2 ^ " may both apply to one input")
  | None, rule :: _, _ -> Error ("rule " ^ name rule ^ " chooses a value by membership")

let analyze ~strict source =
  let execution = execution_relations source in
  let all = relations source in
  let marked name hint = has hint (relation_hints source name) in
  let start =
    List.concat_map
      (fun (relation, mixop, _, rules) ->
        if List.mem relation.it execution then
          List.concat_map
            (rule_uses source ~execution ~inputs:(execution_input_count mixop) relation)
            rules
        else [])
      all
    @ List.concat_map (clause_uses source ~execution) (definitions source)
  in
  (* computed: relations whose outputs some use leaves unbound. *)
  let computes uses name =
    marked name "maude_compute"
    || (not (marked name "maude_check")
        && List.exists (fun use -> use.relation = name && use.unbound <> []) uses)
  in
  let rec fix uses =
    let needed = List.sort_uniq compare (List.map (fun use -> use.relation) uses) in
    let more =
      List.concat_map
        (fun (relation, mixop, _, rules) ->
          if List.mem relation.it needed then
            let inputs = if computes uses relation.it then compute_input_count mixop else None in
            List.concat_map (rule_uses source ~execution ~inputs relation) rules
          else [])
        all
    in
    let uses' = List.sort_uniq compare (start @ more) in
    if uses' = uses then uses else fix uses'
  in
  let uses = fix (List.sort_uniq compare start) in
  let computed =
    List.filter_map
      (fun (relation, _, _, _) -> if computes uses relation.it then Some relation.it else None)
      all
  in
  (* Functions whose value is found by rewriting: a binding on their call
     may have several values. *)
  let inferred =
    List.filter_map
      (fun (r : result) -> match r.target with Definition name -> Some name | _ -> None)
      (Rewrites.rule_definitions source)
  in
  let rewriting name =
    List.mem name inferred
    || has "maude_rule" (definition_hints source name)
    || List.exists (fun (id, _, clauses) -> id.it = name && List.exists Rewrites.choice clauses)
         (definitions source)
  in
  (* The functional computed relations, together: the greatest set whose
     members are functional when the members they use are (induction on
     the height of derivations). *)
  let info =
    List.filter_map
      (fun (relation, mixop, _, rules) ->
        match compute_input_count mixop with
        | Some count when List.mem relation.it computed ->
            (* only a subsumption rule shown exact (S0, S2, S3, S4) is left
               out; otherwise it counts as a rule of R *)
            let mine = List.filter (fun use -> use.relation = relation.it && use.unbound <> []) uses in
            let subsumed =
              List.filter_map
                (fun (r, _, _, proven) ->
                  let site = relation.it ^ "/" ^ r ^ " (" in
                  if proven && List.length mine <= 1
                     && List.for_all (fun use -> String.starts_with ~prefix:site use.site) mine
                  then Some r else None)
                (subsumptions source ~computed relation mixop count rules)
            in
            Some (relation, mixop, count, rules, subsumed)
        | _ -> None)
      all
  in
  let rec greatest set =
    let set' =
      List.filter_map
        (fun (relation, mixop, count, rules, subsumed) ->
          if List.mem relation.it set
             && Result.is_ok (functional source ~subsumed ~functional:set ~rewriting relation mixop count rules)
          then Some relation.it
          else None)
        info
    in
    if List.length set' = List.length set then set else greatest set'
  in
  let functional_set = greatest (List.map (fun (r, _, _, _, _) -> r.it) info) in
  let notes = ref [] in
  let subsume_results = ref [] in
  let results =
    List.filter_map
      (fun (relation, mixop, _, rules) ->
        let name = relation.it in
        let mine = List.filter (fun use -> use.relation = name) uses in
        match mine with
        | [] -> None
        | first :: _ when computes uses name ->
            let witness =
              List.find_opt (fun use -> use.unbound <> []) mine |> Option.value ~default:first
            in
            let why =
              "premise in " ^ witness.site ^ " leaves " ^ String.concat ", " witness.unbound
              ^ " unbound"
            in
            begin match compute_input_count mixop with
            | None ->
                notes := ("relation " ^ name ^ ": " ^ why ^ ", but it has no one : or ~~ marker") :: !notes;
                None
            | Some count ->
                let candidates = subsumptions source ~computed relation mixop count rules in
                let functional_result =
                  functional source ~subsumed:(List.map (fun (rule, _, _, _) -> rule) candidates)
                    ~functional:functional_set ~rewriting relation mixop count rules
                in
                (* (S4) the only use of R with an unbound output is the inner
                   premise of the subsumption rule; (S1) R is functional. *)
                let only_inner rule =
                  let site = name ^ "/" ^ rule ^ " (" in
                  let unbound = List.filter (fun use -> use.unbound <> []) mine in
                  List.for_all (fun use -> String.starts_with ~prefix:site use.site) unbound
                  && List.length unbound <= 1
                in
                let candidates =
                  List.map
                    (fun (rule, unbound, checks, proven) ->
                      rule, unbound, checks, proven && only_inner rule && Result.is_ok functional_result)
                    candidates
                in
                let subsumed =
                  match candidates with
                  | [] -> []
                  | [(rule, unbound, checks, proven)] when proven || not strict ->
                      let checked =
                        "its output " ^ String.concat ", " unbound ^ " is checked by "
                        ^ String.concat ", " checks ^ ", not computed; nesting the rule gives no \
                           output beyond one use: "
                      in
                      subsume_results :=
                        (if proven then
                           {target = Rule (name, rule); hint = "maude_subsume"; status = Proven;
                            reason = checked ^ String.concat ", " checks ^ " is transitive by its rules and \
                                    reflexive at the other rules' outputs; the rule applies to every \
                                    input; no other use leaves "^ name ^ "'s output unbound"}
                         else
                           {target = Rule (name, rule); hint = "maude_subsume"; status = Assumed;
                            reason = checked ^ "assumed (" ^ String.concat ", " checks ^ " transitive, reflexive at the \
                                    computed outputs; the rule applies to every input; no other unbound use)"})
                        :: !subsume_results;
                      [rule]
                  | [(rule, _, _, _)] ->
                      notes := ("strict: rule " ^ name ^ "/" ^ rule ^ " is not maude_subsume (assumed)") :: !notes;
                      []
                  | several ->
                      notes := ("relation " ^ name ^ ": several rules only check their output: "
                                ^ String.concat ", " (List.map (fun (rule, _, _, _) -> rule) several)) :: !notes;
                      []
                in
                match functional source ~subsumed ~functional:functional_set ~rewriting relation mixop count rules with
                | Ok proof ->
                    Some {target = Relation name; hint = "maude_compute"; status = Proven;
                          reason = why ^ "; functional: " ^ proof}
                | Error doubt when strict ->
                    notes := ("strict: relation " ^ name ^ " is not computed: " ^ doubt) :: !notes;
                    None
                | Error doubt ->
                    Some {target = Relation name; hint = "maude_compute"; status = Assumed;
                          reason = why ^ "; assumed functional: " ^ doubt}
            end
        | first :: _ ->
            (* A rule whose premise is the rule's own conclusion makes the
               check equation loop (P: |- v -- P: |- v); other recursion is
               assumed to terminate (techrep, A2). *)
            let loops =
              List.exists
                (fun rule ->
                  let RuleD (_, _, _, exp, prems) = rule.it in
                  let rec repeats prem =
                    match prem.it with
                    | RulePr (id, _, _, exp') -> id.it = name && Il.Eq.eq_exp exp exp'
                    | IterPr (inner, _) -> repeats inner
                    | _ -> false
                  in
                  List.exists repeats prems)
                rules
            in
            if loops && strict then begin
              notes := ("strict: relation " ^ name ^ " is not checked: a rule repeats its conclusion as a premise") :: !notes;
              None
            end
            else
              Some {target = Relation name; hint = "maude_check"; status = (if loops then Assumed else Proven);
                    reason = "premise in " ^ first.site ^ "; every use gives all arguments"
                             ^ if loops then "; a rule repeats its conclusion as a premise, so the check may not terminate" else ""})
      all
  in
  results @ List.rev !subsume_results, List.rev !notes
