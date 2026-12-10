(* k_heatcool and maude_rule: the hints of premises that rewrite.

   k_heatcool. A rule with an execution premise (~> or ~>* in its mixop)
   translates either directly, as a conditional rule whose rewrite conditions
   are the premises, or with the hint by heating and cooling (docs/
   TRANSLATION.md, k_heatcool scope). Both keep the rule's meaning; the hint
   is a choice for speed. It is added to every such rule of an execution
   relation that the translation can heat: no otherwise or iterated premise.

   The rule is a sequence context, k_heatcool "v_1 ... v_k", when a run of
   two or more sequence variables in one sequence of its conclusion input
   holds exactly one input sequence of its one execution premise
   (Step/ctxt-instrs: z; val* instr* instr_1* with -- Step: z; instr* ~> ..).
   The group is that run. A relation has at most one sequence context.

   maude_rule. A definition has its value by rewriting when a clause has an
   execution premise ($evalglobals: -- Eval_expr: z; expr ~>* z'; val) or
   calls a definition that has its value by rewriting: one with maude_rule,
   or a membership choice, whose clause picks its result among the elements
   of a collection (-- if x <- y). The translation declares such a
   definition as a request with rules. *)

open Util.Source
open Il.Ast
open Source

let rule_name rule = let RuleD (id, _, _, _, _) = rule.it in id.it

let is_execution_premise prem =
  match prem.it with RulePr (_, _, mixop, _) -> is_execution mixop | _ -> false

let rec has_execution prem =
  match prem.it with
  | RulePr (_, _, mixop, _) -> is_execution mixop
  | IterPr (prem, _) -> has_execution prem
  | IfPr _ | LetPr _ | ElsePr -> false

(* k_heatcool *)

(* The sequences of an input: the input, or the components of a
   configuration that hold one: the instr* of z; instr*. *)
let rec sequences source (exp : exp) =
  match (reduce source exp.note).it, exp.it with
  | IterT _, _ -> [exp]
  | _, CaseE (_, payload, _) -> sequences source payload
  | _, TupE exps -> List.concat_map (sequences source) exps
  | _ -> []

let rec parts (exp : exp) =
  match exp.it with
  | CatE (left, right) -> parts left @ parts right
  | SubE (inner, _, _) -> parts inner
  | ListE exps -> List.concat_map parts exps
  | _ -> [exp]

let rec variable (exp : exp) =
  match exp.it with
  | VarE id -> Some id.it
  | IterE (_, ((List | List1), [(_, source)])) -> variable source
  | SubE (source, _, _) -> variable source
  | _ -> None

(* The runs of consecutive sequence variables of a sequence. *)
let runs source sequence =
  let sequence_variable part =
    match (reduce source part.note).it with
    | IterT (_, (List | List1)) -> variable part
    | _ -> None
  in
  let rec go run acc = function
    | [] -> List.rev (List.rev run :: acc)
    | part :: rest ->
        match sequence_variable part with
        | Some name -> go (name :: run) acc rest
        | None -> go [] (List.rev run :: acc) rest
  in
  go [] [] (parts sequence) |> List.filter (( <> ) [])

let inputs mixop exp =
  match execution_input_count mixop with
  | Some count -> take count (components mixop exp)
  | None -> []

(* The group of a sequence context, if the rule is one. *)
let group source mixop head prems =
  match List.filter is_execution_premise prems with
  | [{it = RulePr (_, _, inner_mixop, inner); _}] ->
      let holes =
        List.concat_map (sequences source) (inputs inner_mixop inner) |> List.filter_map variable
      in
      let holds run = List.length (List.filter (fun name -> List.mem name holes) run) = 1 in
      begin match
        List.concat_map (sequences source) (inputs mixop head)
        |> List.concat_map (runs source)
        |> List.filter (fun run -> List.length run >= 2 && holds run)
      with
      | [run] -> Some run
      | _ -> None
      end
  | _ -> None

let heatcool source =
  let notes = ref [] in
  let candidates =
    relations source
    |> List.concat_map (fun (relation, mixop, _, rules) ->
         if not (is_execution mixop) then []
         else
           List.filter_map
             (fun rule ->
               let RuleD (_, _, _, head, prems) = rule.it in
               let executions = List.filter is_execution_premise prems in
               let other =
                 List.exists (fun prem -> match prem.it with ElsePr | IterPr _ -> true | _ -> false) prems
               in
               if executions = [] || has "k_heatcool" (rule_hints source relation.it (rule_name rule))
               then None
               else if other then begin
                 notes := (relation.it ^ "/" ^ rule_name rule
                           ^ ": not heated, an otherwise or iterated premise stays a condition") :: !notes;
                 None
               end
               else Some (relation.it, rule, executions, group source mixop head prems))
             rules)
  in
  let contexts relation =
    List.filter (fun (relation', _, _, group) -> relation' = relation && group <> None) candidates
  in
  let results =
    List.map
      (fun (relation, rule, executions, group) ->
        let names =
          List.map (fun prem -> match prem.it with RulePr (id, _, _, _) -> id.it | _ -> "") executions
          |> List.sort_uniq compare
        in
        let reason =
          "execution premise " ^ String.concat ", " names
          ^ ": heating and cooling instead of rewrite conditions, a choice for speed"
        in
        match group with
        | Some run when List.length (contexts relation) = 1 ->
            let text = String.concat " " run in
            {target = Rule (relation, rule_name rule); hint = Printf.sprintf "k_heatcool %S" text;
             status = Choice;
             reason = reason ^ "; sequence context: " ^ text ^ " holds the premise's input sequence"}
        | _ ->
            {target = Rule (relation, rule_name rule); hint = "k_heatcool"; status = Choice; reason})
      candidates
  in
  List.iter
    (fun relation ->
      if List.length (contexts relation) > 1 then
        notes := (relation ^ ": several rules could be its sequence context; none is chosen") :: !notes)
    (List.sort_uniq compare (List.map (fun (relation, _, _, _) -> relation) candidates));
  results, List.rev !notes

(* maude_rule *)

let clause_calls clause =
  let found = ref [] in
  let module Visitor = Il.Iter.Make (struct
    include Il.Iter.Skip
    let visit_exp (exp : exp) =
      match exp.it with CallE (id, _) -> found := id.it :: !found | _ -> ()
  end) in
  let DefD (_, args, rhs, prems) = clause.it in
  List.iter Visitor.arg args;
  Visitor.exp rhs;
  List.iter Visitor.prem prems;
  List.rev !found

(* A clause whose last premise picks its result among the elements of a
   collection that the arguments and the earlier premises determine. *)
let choice clause =
  match clause.it with
  | DefD (_, args, rhs, prems) ->
      begin match List.rev prems with
      | {it = IfPr {it = MemE (({it = VarE _; _} as element), collection); _}; _} :: earlier
        when Il.Eq.eq_exp rhs element ->
          let bound =
            Names.union (Frontend.Det.det_list Frontend.Det.det_arg args).varid
              (Frontend.Det.det_list Frontend.Det.det_prem (List.rev earlier)).varid
          in
          let known exp = Names.subset Il.Free.(free_exp exp).varid bound in
          not (known element) && known collection
      | _ -> false
      end

let rule_definitions source =
  let defs = definitions source in
  let choices =
    List.filter_map (fun (id, _, clauses) -> if List.exists choice clauses then Some id.it else None) defs
  in
  let rewriting = Hashtbl.create 16 in
  List.iter
    (fun (id, _, _) ->
      if has "maude_rule" (definition_hints source id.it) then Hashtbl.replace rewriting id.it "it has maude_rule")
    defs;
  let direct (_, _, clauses) =
    List.find_map
      (fun clause ->
        let DefD (_, _, _, prems) = clause.it in
        List.find_map
          (fun prem ->
            let rec relation prem =
              match prem.it with
              | RulePr (id, _, mixop, _) when is_execution mixop -> Some id.it
              | IterPr (prem, _) -> relation prem
              | _ -> None
            in
            Option.map (fun r -> "a clause has the execution premise " ^ r) (relation prem))
          prems)
      clauses
  in
  let through (_, _, clauses) =
    List.find_map
      (fun clause ->
        List.find_map
          (fun callee ->
            if List.mem callee choices then Some ("it calls $" ^ callee ^ ", a membership choice")
            else if Hashtbl.mem rewriting callee then Some ("it calls $" ^ callee ^ ", which rewrites")
            else None)
          (clause_calls clause))
      clauses
  in
  let rec fix () =
    let changed = ref false in
    List.iter
      (fun ((id, _, _) as def) ->
        if not (Hashtbl.mem rewriting id.it || List.mem id.it choices) then
          match (match direct def with Some r -> Some r | None -> through def) with
          | Some reason -> Hashtbl.replace rewriting id.it reason; changed := true
          | None -> ())
      defs;
    if !changed then fix ()
  in
  fix ();
  List.filter_map
    (fun (id, _, _) ->
      match Hashtbl.find_opt rewriting id.it with
      | Some reason when not (has "maude_rule" (definition_hints source id.it)) ->
          Some {target = Definition id.it; hint = "maude_rule"; status = Proven;
                reason = reason ^ ": its value is found by rewriting"}
      | _ -> None)
    defs
