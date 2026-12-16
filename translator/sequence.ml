(* Two independent transformations on typed requests. Context composition
   changes the execution rules of one relation. Splitting changes its
   signature, so it must also visit calls in other definitions. *)
open Util.Source
open Il.Ast
open Maude_il

let field index (shape : Hintd.sequence_input) at term =
  match shape.layout with
  | None -> term, Fun.id
  | Some frame -> Heatcool.split_config index frame term at

let sequence index shape = Term.sequence_of_typ index shape.Hintd.list_type

let fresh name sort = Var (generated_variable name sort)

let configuration index (frame : Hintd.frame) =
  let fields = List.map (fun t -> fresh "FIELD" (Term.translate_sort index t))
                 frame.components in
  App (Prescan.mixop_name index frame.mixop, fields)

let unfold index (h : Hintd.heatcool) (u : Hintd.unfolding) statements =
  let shape = u.input in
  let at = h.rule.at and name = Prescan.rel_name index h.source.id in
  let slots xs = List.map (fun (x, t) -> Prescan.source_variable index x t) xs in
  let left = slots u.prefix and right = slots u.suffix in
  let wrap label config rhs conditions =
    let inner = List.fold_left condition_variables
        (term_variables (term_variables [] config) rhs) conditions in
    let rename = Heatcool.rename_apart (Heatcool.variable_names inner)
        (Heatcool.variable_names (inner @ left @ right)) in
    let slot v = Var (rename v) in
    let l = List.map slot left and r = List.map slot right in
    let around x = sequence index shape (l @ (if x = Const "nil" then [] else [x]) @ r) in
    let seq, build = field index shape at config in
    let lhs = App (name, [build (around seq)]) in
    match rhs, shape.layout with
    | App ("_~>_", _), _ ->
        (* Only a nonempty outer context needs a continuation. *)
        let rec nonempty = function
          | [] -> Const "false"
          | [x] -> App ("_=/=_", [x; Const "nil"])
          | x :: xs -> App ("_or_", [nonempty [x]; nonempty xs])
        in
        let context = match Heatcool.sequence_context index h.source.id with
          | Some c -> c
          | None -> Hintd.unsupported at "unfold_context: suspended bare sequence" in
        let hole = App (Heatcool.context_hole index context, l @ r) in
        let guard = EqCondition (BoolCond (nonempty (l @ r))) in
        [ rule ?label (App (name, [config])) rhs conditions
        ; rule ?label:(Option.map (fun s -> s ^ "-context") label)
            lhs (App ("_~>_", [rhs; hole])) (guard :: conditions) ]
    | Var _, Some frame ->
        (* Matching a computed result is safe only if it must have this shape. *)
        begin match Il.Eval.reduce_typdef index.type_env frame.config_typ with
        | Ok {it = VariantT [(op, ({it = TupT fields; _}, _, _), _)]; _}
          when not (Mixop.is_hole_only op) && Il.Eq.eq_mixop op frame.mixop
            && List.equal Il.Eq.eq_typ (List.map snd fields) frame.components -> ()
        | _ ->
            let RuleD (id, _, _, _, _) = h.rule.it in
            Util.Error.error at "translation"
              ("Unsupported: RuleD " ^ h.source.id.it ^ "/" ^ id.it ^
               " hint(unfold_context): computed result requires one matching configuration constructor")
        end;
        let pattern = configuration index frame in
        let out, rebuild = field index shape at pattern in
        [rule ?label lhs (rebuild (around out))
           (conditions @ [EqCondition (MatchCond (pattern, rhs))])]
    | _ ->
        let out, rebuild = field index shape at rhs in
        [rule ?label lhs (rebuild (around out)) conditions]
  in
  List.concat_map (function
    | Rl (label, App (op, [config]), rhs) when op = name ->
        wrap label config rhs []
    | Crl (label, App (op, [config]), rhs, conditions) when op = name ->
        wrap label config rhs conditions
    | s -> [s]) statements

let unfold_relation index id statements =
  match List.filter_map (fun (h : Hintd.heatcool) ->
          if h.source.id.it <> id.it then None else
          Option.map (fun u -> h, u) h.unfolding) (Prescan.heatcool index) with
  | [] -> statements
  | [h, u] -> unfold index h u statements
  | _ -> Hintd.unsupported id.at "multiple unfold_context rules"

(* hint(split_head) on a relation: a request r(C[vs h rest]) becomes
   r(C with vs, h, rest as separate arguments), where h is the first element
   that is not a value. Each statement is rewritten on its own. A rule that
   passes its whole sequence x* on to a premise gets x* := vs h rest. This
   assumes that the premise has no step for a sequence of values only. *)
let split_relation index id =
  let metadata = Prescan.sort_metadata index in
  let source = Hintd.find_relation metadata.relations id id.at in
  let owner = "RelD " ^ id.it ^ " hint(split_head)" in
  let fail reason = Util.Error.error id.at "translation" ("Unsupported: " ^ owner ^ ": " ^ reason) in
  let count = Heatcool.execution_input_count index in
  if source.params <> [] || count id.it <> Some 1 then
    fail "requires a single execution input without parameters";
  let shape =
    match source.rules with
    | [] -> fail "requires a defining rule"
    | rule :: _ ->
        let RuleD (_, _, op, e, _) = rule.it in
        let inputs, _ = Hintd.relation_inputs count source op e rule.at in
        Hintd.sequence_input metadata (List.hd inputs)
  in
  let element = match Hintd.typed_list_owner metadata shape.list_type with
    | Some e -> e | None -> fail "expected a typed sequence" in
  let value = match Hintd.proper_value metadata element with
    | Some v when List.mem v metadata.lists -> v
    | _ -> fail "requires k_proper and a typed value list" in
  let name = Prescan.rel_name index id in
  let rep = Prescan.sequence_representation index shape.list_type in
  let prefix = (Hintd.typed_sequence_representation value).sort in
  let head = Hintd.nonvalue_sort element in
  let parts () = [fresh "VS" prefix; fresh "HEAD" head; fresh "REST" rep.sort] in
  let sequence = sequence index shape in
  let splice fields replacement =
    match shape.layout with
    | None -> replacement
    | Some frame ->
        List.mapi (fun i x -> if i = frame.sequence_position then replacement else [x])
          fields |> List.concat
  in
  let fields = match shape.layout with
    | None -> []
    | Some frame -> List.map (Term.translate_sort index) frame.components
  in
  let domain = splice fields [prefix; head; rep.sort] in
  let _, is_value = Heatcool.value_tests metadata value in
  let input_sequence input = fst (field index shape id.at input) in
  let split input =
    let l, h, r =
      Heatcool.split_at_nonvalue ~owner index (value, element) id.at
        (Heatcool.flatten rep.concat (input_sequence input)) in
    let args = match input with App (_, xs) -> xs | _ -> [] in
    App (name, splice args [sequence l; h; sequence r])
  in
  let rec calls = function
    | App (op, [input]) when op = name -> split input
    | App (op, xs) -> App (op, List.map calls xs)
    | term -> term
  in
  (* x* := vs h rest for a request whose sequence is the variable x*. *)
  let binding = function
    | App (op, [Var v]) when op = name ->
        begin match shape.layout with
        | None when v.sort = rep.sort -> Some (v, sequence (parts ()))
        | Some frame when v.sort = Term.translate_sort index frame.config_typ ->
            let _, build = field index shape id.at (configuration index frame) in
            Some (v, build (sequence (parts ())))
        | _ -> fail "cannot split a narrowed input variable"
        end
    | App (op, [input]) when op = name ->
        begin match input_sequence input with
        | Var v when v.sort = rep.sort -> Some (v, sequence (parts ()))
        | _ -> None
        end
    | _ -> None
  in
  let bind_sequences = function
    | Crl (_, lhs, rhs, conditions) as statement ->
        let rec suspended = function
          | App ("_~>_", [inner; _]) -> suspended inner
          | term -> term
        in
        let premises =
          (match rhs with App ("_~>_", _) -> [suspended rhs] | _ -> [])
          @ List.filter_map (function RewriteCond (call, _) -> Some call | EqCondition _ -> None)
              conditions in
        let passed_on = match lhs with
          | App (op, [input]) when op = name ->
              let first = Heatcool.flatten rep.concat (input_sequence input)
                |> List.find_opt (fun part -> not (Option.fold ~none:false ~some:is_value
                     (Heatcool.part_sort index part))) in
              begin match first with
              | Some (Var v) when v.sort = rep.sort
                  && List.exists (Heatcool.occurs v) premises -> [v, sequence (parts ())]
              | _ -> []
              end
          | _ -> []
        in
        begin match passed_on @ List.filter_map binding premises with
        | [] -> statement
        | bindings -> map_statement_terms (Heatcool.substitute bindings) statement
        end
    | statement -> statement
  in
  function
  | OpDecl d when d.name = name ->
      OpDecl {d with domain; attrs = frozen_all (List.length domain)}
  | statement -> map_statement_terms calls (bind_sequences statement)

let split_heads index statements =
  List.fold_left (fun statements id -> List.map (split_relation index id) statements)
    statements (Prescan.sort_metadata index).split_heads
