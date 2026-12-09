(* Inference of hint(maude_rule) (static_analysis/docs/STATIC_ANALYSIS_P1.md).

   A definition needs hint(maude_rule) when one of its clauses has a premise
   on an execution relation, or calls a definition whose result is only
   produced by rewriting: a maude_rule definition or a membership choice
   definition. Per definition f:

     rule(f) = exec(f) or OR { rule(g) or choice(g) | g in calls(f) }

   with rule(f) = false for builtin and membership choice definitions. This
   is a may analysis over the lattice Bool^n, solved from bottom (all false)
   by the work-list algorithm (SPA §5.3), so the result is the least
   solution: each true has a chain of reasons. *)

open Il.Ast
open Util.Source

type reason =
  | Exec of string * region       (* premise on this execution relation *)
  | Calls_rule of string          (* calls this maude_rule definition *)
  | Calls_choice of string        (* calls this membership choice definition *)

type fact =
  { id : string
  ; at : region
  ; exec : (string * region) option
  ; calls : string list
  ; choice : bool
  ; builtin : bool
  ; hinted : bool                 (* already carries hint(maude_rule) *)
  }

let rec flatten def =
  match def.it with
  | RecD defs -> List.concat_map flatten defs
  | TypD _ | RelD _ | DecD _ | GramD _ | HintD _ -> [def]


(* An execution relation has a ~> or ~>* marker in its mixop. *)
let execution_relations defs =
  let markers = Xl.Atom.[SqArrow; SqArrowSub; SqArrowStar; SqArrowStarSub] in
  defs
  |> List.filter_map (fun def ->
         match def.it with
         | RelD (id, _, mixop, _, _)
           when List.exists
                  (List.exists (fun atom -> List.mem atom.it markers))
                  (Xl.Mixop.flatten mixop) ->
             Some id.it
         | TypD _ | RelD _ | DecD _ | GramD _ | HintD _ | RecD _ -> None)

let rec exec_prem relations prem =
  match prem.it with
  | RulePr (id, _, _, _) when List.mem id.it relations -> Some (id.it, prem.at)
  | IterPr (prem, _) -> exec_prem relations prem
  | RulePr _ | IfPr _ | LetPr _ | ElsePr -> None

let exec_clause relations clause =
  match clause.it with
  | DefD (_, _, _, prems) -> List.find_map (exec_prem relations) prems


(* The definitions called anywhere in a clause: its arguments, result, and
   premises. A definition passed as an argument (DefA) is not a call. *)
let calls_clause clause =
  let calls = ref [] in
  let module Visitor = Il.Iter.Make (struct
    include Il.Iter.Skip

    let visit_exp exp =
      match exp.it with
      | CallE (id, _) -> calls := id.it :: !calls
      | _ -> ()
  end) in
  Visitor.clause clause;
  !calls


(* A membership choice clause, as the translator recognizes it
   (translator/prescan.ml, membership_choice_shape): its last premise is
   `-- if x <- e` where x is the result, unknown before, and e is known. *)
let choice_clause clause =
  match clause.it with
  | DefD (_, args, rhs, prems) ->
      begin match List.rev prems with
      | {it = IfPr {it = MemE (({it = VarE _; _} as element), collection); _}; _}
        :: prefix_rev
        when Il.Eq.eq_exp rhs element ->
          let bound =
            Il.Free.Set.union
              (Frontend.Det.det_list Frontend.Det.det_arg args).varid
              (Frontend.Det.det_list Frontend.Det.det_prem (List.rev prefix_rev)).varid
          in
          let known exp = Il.Free.Set.subset Il.Free.(free_exp exp).varid bound in
          not (known element) && known collection
      | _ -> false
      end

let dec_hints script id =
  Hint_table.collect script
  |> List.filter_map (fun (entry : Hint_table.entry) ->
         match entry.place with
         | Dec x when x = id -> Some entry.hint.hintid.it
         | _ -> None)

let facts script =
  let defs = List.concat_map flatten script in
  let relations = execution_relations defs in
  defs
  |> List.filter_map (fun def ->
         match def.it with
         | DecD (id, _, _, clauses) ->
             let hints = dec_hints script id.it in
             Some
               { id = id.it
               ; at = def.at
               ; exec = List.find_map (exec_clause relations) clauses
               ; calls = List.sort_uniq String.compare (List.concat_map calls_clause clauses)
               ; choice = List.exists choice_clause clauses
               ; builtin = List.mem "builtin" hints
               ; hinted = List.mem "maude_rule" hints
               }
         | TypD _ | RelD _ | GramD _ | HintD _ | RecD _ -> None)


(* The least solution, by the work-list algorithm. dep(g) is the callers of
   g: when g becomes true, only its callers can change. *)
let solve facts =
  let fact id = List.find_opt (fun f -> f.id = id) facts in
  let callers id = List.filter (fun f -> List.mem id f.calls) facts in
  let rule = Hashtbl.create 16 in
  let eval f =
    if f.builtin || f.choice then None
    else
      match f.exec with
      | Some (relation, at) -> Some (Exec (relation, at))
      | None ->
          List.find_map
            (fun g ->
              if Hashtbl.mem rule g then Some (Calls_rule g)
              else
                match fact g with
                | Some g when g.choice -> Some (Calls_choice g.id)
                | Some _ | None -> None)
            f.calls
  in
  let work = Queue.of_seq (List.to_seq facts) in
  while not (Queue.is_empty work) do
    let f = Queue.pop work in
    if not (Hashtbl.mem rule f.id) then
      match eval f with
      | Some reason ->
          Hashtbl.replace rule f.id reason;
          List.iter (fun caller -> Queue.push caller work) (callers f.id)
      | None -> ()
  done;
  rule

let string_of_reason = function
  | Exec (relation, at) -> "exec: " ^ relation ^ " (" ^ string_of_region at ^ ")"
  | Calls_rule g -> "calls $" ^ g ^ " (maude_rule)"
  | Calls_choice g -> "calls $" ^ g ^ " (membership choice)"

(* The inferred hints in source order, each with its reason, and
   diagnostics. *)
let infer script =
  let facts = facts script in
  let rule = solve facts in
  let hints =
    facts
    |> List.filter_map (fun f ->
           Option.map
             (fun reason ->
               let hint = {hintid = "maude_rule" $ f.at; hintexp = El.Ast.SeqE [] $ f.at} in
               ({place = Dec f.id; hint} : Hint_table.entry), string_of_reason reason)
             (Hashtbl.find_opt rule f.id))
  in
  let diagnostics =
    List.concat_map
      (fun f ->
        (if f.choice && f.exec <> None then
           ["$" ^ f.id ^ ": membership choice definition with an execution premise"]
         else [])
        @
        if f.hinted && not (Hashtbl.mem rule f.id) then
          ["$" ^ f.id ^ ": carries hint(maude_rule), but the analysis does not require it"]
        else [])
      facts
  in
  hints, diagnostics
