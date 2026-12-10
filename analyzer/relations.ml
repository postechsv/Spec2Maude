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
   membership; otherwise Assumed. *)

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

let functional source relation mixop count rules =
  let rules =
    List.filter
      (fun rule ->
        let RuleD (rule_id, _, _, _, _) = rule.it in
        not (has "maude_subsume" (rule_hints source relation.it rule_id.it)))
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
  match overlapping rules, choices with
  | None, [] -> Ok "its rules have clashing inputs"
  | Some (r1, r2), _ -> Error ("rules " ^ r1 ^ " and " ^ r2 ^ " may both apply to one input")
  | None, rule :: _ -> Error ("rule " ^ name rule ^ " chooses a value by membership")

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
  let notes = ref [] in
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
                match functional source relation mixop count rules with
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
            Some {target = Relation name; hint = "maude_check"; status = Proven;
                  reason = "premise in " ^ first.site ^ "; every use gives all arguments"})
      all
  in
  results, List.rev !notes
