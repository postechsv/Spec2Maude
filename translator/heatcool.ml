(* hint(k_heatcool): lowering of RuleD with execution premises by heating and
 * cooling (split/plug, K book 5.4.5). Hintd supplies the validated rule
 * shapes; this module constructs the statements.
 *
 * With unfold_bridge a single execution premise is specialized below.
 * Otherwise C ~> C'  -- R_1: c_1 ~> c_1' ... -- R_k: c_k ~> c_k'
 * heats by a rule into a request of its first execution premise and resumes
 * the next premise, then the conclusion, by equations:
 *   crl C => R_1(c_1) ~> hole_1 if hasFocus(c_1) = true .
 *                                               (R_1 has a sequence context)
 *   crl C => R_1(c_1) ~> hole_1 if enabled<Rule>(c_1) .   (otherwise)
 *   eq  c_1' ~> hole_1 = R_2(c_2) ~> hole_2 .   ...
 *   eq  c_k' ~> hole_k = C' .
 * A sequence context, hint(k_heatcool "l* x* r*"), matches the named group
 * of its sequence as one variable and heats through identifyFocus, which finds
 * an x* that the inner relation can step inside the group.
 * identifyFocus is defined by rules, one per rule of the inner relation, since
 * one sequence can be split in several ways (TRANSLATION.md). Where only the
 * existence of a focus matters, hasFocus, one equation per such
 * rule with its pattern and conditions, tests it without a search. *)

open Util.Source
open Il.Ast
open Maude_il

let unsupported = Hintd.unsupported

let op ?(arrow = Total) ?(attrs = []) name domain codomain =
  OpDecl {name; domain; codomain; arrow; attrs}

let rec occurs variable = function
  | Var candidate -> same_variable variable candidate
  | Const _ -> false
  | App (_, args) -> List.exists (occurs variable) args

let rec substitute bindings = function
  | Var variable as term ->
      begin match
        List.find_opt (fun (bound, _) -> same_variable variable bound) bindings
      with
      | Some (_, replacement) -> substitute bindings replacement
      | None -> term
      end
  | Const _ as term -> term
  | App (name, args) -> App (name, List.map (substitute bindings) args)

let bind at bindings variable term =
  match
    List.find_opt (fun (bound, _) -> same_variable variable bound) bindings
  with
  | Some (_, previous) when same_term (substitute bindings previous) term ->
      bindings
  | Some _ -> unsupported at "bridge input patterns do not unify"
  | None when same_term (Var variable) term -> bindings
  | None when occurs variable term -> unsupported at "bridge unification is cyclic"
  | None -> (variable, term) :: bindings

let rec unify at bindings pattern subject =
  match substitute bindings pattern, subject with
  | Var variable, term -> bind at bindings variable term
  | Const left, Const right when left = right -> bindings
  | App (left, left_args), App (right, right_args)
    when left = right && List.length left_args = List.length right_args ->
      List.fold_left2 (unify at) bindings left_args right_args
  | _ -> unsupported at "bridge input does not match the delegated relation"

(* Renames each variable whose name is in [taken] to a fresh generated
   variable whose name is not in [used], the same variable to the same one.
   Other variables keep their names. *)
let rename_apart taken used =
  let used = ref used in
  let renamed = ref [] in
  let rec fresh name count =
    let candidate = name ^ "-" ^ string_of_int count in
    if List.mem candidate !used then fresh name (count + 1) else candidate
  in
  fun variable ->
    match
      List.find_opt (fun (source, _) -> same_variable variable source) !renamed
    with
    | Some (_, target) -> target
    | None when not (List.mem variable.name taken) -> variable
    | None ->
        let name = fresh variable.name 1 in
        let target = generated_variable name variable.sort in
        used := name :: !used;
        renamed := (variable, target) :: !renamed;
        target

let variable_names = List.map (fun (variable : variable) -> variable.name)

let variable_terms = List.map (fun variable -> Var variable)

let call_name = function
  | App (name, _) -> Some name
  | Var _ | Const _ -> None

let delegated_condition at target conditions =
  let delegated, remaining =
    List.partition
      (function
        | RewriteCond (call, _) -> call_name call = Some target
        | EqCondition _ -> false)
      conditions
  in
  match delegated with
  | [RewriteCond (call, result)] -> (call, result), remaining
  | [] -> unsupported at "bridge has no delegated execution premise"
  | _ -> unsupported at "bridge has more than one delegated execution premise"

let execution_policy index relation =
  match Prescan.relation_policy index relation with
  | Ok (Prescan.Execution _ as policy) -> policy
  | Ok (Prescan.Compute _ | Prescan.Check _)
  | Error _ -> unsupported relation.at
      "focus pattern refers to a non-execution relation"

(* The request sort and input count of an execution relation. *)
let execution_shape index relation =
  match Prescan.relation_policy index relation with
  | Ok (Prescan.Execution {request_sort; input_count}) -> request_sort, input_count
  | Ok (Prescan.Compute _ | Prescan.Check _)
  | Error _ -> unsupported relation.at
      "focus pattern refers to a non-execution relation"

let relation_call index (source : Hintd.relation) inputs =
  App
    ( Prescan.rel_name index source.id
    , Param.translate_terms index source.params @ inputs
    )

let lower_relation cache index (source : Hintd.relation) =
  match Hashtbl.find_opt cache source.id.it with
  | Some rules -> rules
  | None ->
      let policy = execution_policy index source.id in
      let rules =
        Reld.lower_execution_rules
          ~include_rule:(fun rule ->
            not (Prescan.is_context_rule index source.id rule))
          index source.id source.params policy source.rules
      in
      Hashtbl.add cache source.id.it rules;
      rules

let lowered_rule cache index source ordinal at =
  match
    lower_relation cache index source
    |> List.find_opt (fun rule -> rule.Reld.ordinal = ordinal)
  with
  | Some rule -> rule
  | None -> unsupported at "focus pattern has an invalid source-rule ordinal"

(* Names *)

(* Generated statements are named <relation>-<rule> after their source rule.
   An unnamed rule is numbered only if its relation has other rules. *)
let rule_name index (relation : Hintd.relation) ordinal rule =
  let id = Hintd.rule_id rule in
  Prescan.rel_name index relation.id
  ^ (if id.it <> "" then "-" ^ Prescan.sanitize id.it
     else if List.length relation.rules = 1 then ""
     else "-" ^ string_of_int (ordinal + 1))

(* Statement labels: the lowercase rule name with -heat, -next, or -cool, and
   focus-<rule> for an identifyFocus rule. *)
let stage_label index (relation : Hintd.relation) ordinal rule stage =
  String.lowercase_ascii (rule_name index relation ordinal rule) ^ "-" ^ stage

let rule_label index (relation : Hintd.relation) ordinal rule =
  let id = Hintd.rule_id rule in
  if id.it <> "" then String.lowercase_ascii (Prescan.sanitize id.it)
  else String.lowercase_ascii (rule_name index relation ordinal rule)

let focus_label index (pattern : Hintd.focus_pattern) =
  "focus-" ^ rule_label index pattern.source pattern.ordinal pattern.rule

(* Sequence contexts *)

(* The sequence context of an execution relation, if it has one. *)
let sequence_context index relation =
  match
    Prescan.contexts index
    |> List.filter (fun (context : Hintd.context) ->
         context.source.id.it = relation.it)
  with
  | [] -> None
  | [context] -> Some context
  | context :: _ -> unsupported context.rule.at
      "relation has more than one sequence context"

(* The operators of a sequence context are named after its relation when the
   script has more than one sequence context. *)
let helper index (context : Hintd.context) name =
  match Prescan.contexts index with
  | [_] -> name
  | _ -> name ^ "-" ^ Prescan.rel_name index context.source.id

(* {_|...|_}: the context variables before the hole, the configuration with
   the focus, and the context variables after it. *)
let target_operator (context : Hintd.context) =
  let arity = List.length context.left + 1 + List.length context.right in
  "{" ^ String.concat "|" (List.init arity (fun _ -> "_")) ^ "}"

(* The sequence of a configuration term and the configuration with another
   sequence in its place. *)
let split_config index (frame : Hintd.frame) config at =
  let constructor = Prescan.mixop_name index frame.Hintd.mixop in
  match config with
  | App (name, components) when name = constructor ->
      begin match List.nth_opt components frame.sequence_position with
      | Some sequence ->
          sequence,
          (fun replacement ->
            App (name, List.mapi
                   (fun position component ->
                     if position = frame.sequence_position then replacement
                     else component)
                   components))
      | None -> unsupported at
          "focused input has no sequence at its configuration position"
      end
  | Var _ | Const _ | App _ -> unsupported at
      "focused input does not match its configuration"

let rec flatten operator = function
  | App (name, args) when name = operator -> List.concat_map (flatten operator) args
  | term -> [term]

(* Variable names from source type names: VALS for a list of val, PINSTR for
   one element of instr that is not a value, INSTRS for a list of instr. *)
let type_name name = String.uppercase_ascii (Prescan.sanitize name)
let list_variable name = type_name name ^ "S"
let nonvalue_variable name = "P" ^ type_name name

let sequence_variable index typ =
  match typ.it with
  | IterT ({it = VarT (id, _); _}, _) -> list_variable id.it
  | _ -> String.uppercase_ascii (Term.translate_sort index typ)

(* With hint(k_heatcool_proper) on the sequence context, hint(k_proper
   "v") on its element type e gives the value type v: (v, e). *)
let proper_types index (context : Hintd.context) =
  if not context.proper then None
  else
    let metadata = Prescan.sort_metadata index in
    let fail reason =
      unsupported context.rule.at ("k_heatcool_proper: " ^ reason)
    in
    let element =
      match Hintd.typed_list_owner metadata context.sequence with
      | Some element -> element
      | None -> fail "the group is not a typed list"
    in
    match Hintd.proper_value metadata element with
    | Some value when List.mem value metadata.lists -> Some (value, element)
    | Some value -> fail ("value type " ^ value ^ " has no typed list")
    | None -> fail ("requires hint(k_proper \"v\") on " ^ element)

(* The sort of a sequence part: a variable's, or its constructor's. *)
let part_sort index term =
  let metadata = Prescan.sort_metadata index in
  match term with
  | Var variable -> Some variable.sort
  | Const name | App (name, _) ->
      metadata.owners
      |> List.find_opt (fun (mixop, _) -> Prescan.mixop_name index mixop = name)
      |> Option.map (fun (mixop, _) -> Hintd.constructor_sort metadata mixop)

(* Subsorting (with the Proper sorts), and whether a sort is of values:
   sort <= v, or a list of such. *)
let value_tests (metadata : Hintd.t) value =
  let edges = Hintd.subsort_edges metadata @ Hintd.proper_edges metadata in
  let below target sort = Hintd.is_subsort edges [] sort target in
  let value_lists =
    metadata.lists
    |> List.filter (below value)
    |> List.concat_map (fun owner ->
         let list = (Hintd.typed_sequence_representation owner).sort in
         [list; "Ne" ^ list])
  in
  below, fun sort -> below value sort || List.mem sort value_lists

(* A sequence split at its first element that is not a value, by sort: the
   values before it (each of sort <= v, or a list of such), the element
   (sort <= <E>NonValue), and the rest. *)
let split_at_nonvalue ?(owner = "k_heatcool_proper") index (value, element) at parts =
  let fail reason =
    Util.Error.error at "translation" ("Unsupported: " ^ owner ^ ": " ^ reason)
  in
  let below, is_value = value_tests (Prescan.sort_metadata index) value in
  let is_nonvalue = below (Hintd.nonvalue_sort element) in
  let rec go before = function
    | part :: rest ->
        begin match part_sort index part with
        | Some sort when is_value sort -> go (part :: before) rest
        | Some sort when is_nonvalue sort -> List.rev before, part, rest
        | Some sort -> fail ("cannot identify the first non-value before a part of sort " ^ sort)
        | None -> fail "a sequence part has no known sort"
        end
    | [] -> fail "the sequence has no non-value"
  in
  go [] (List.filter (fun part -> part <> Const "nil") parts)

(* The arguments of identifyFocus and hasFocus for a
   configuration: with k_heatcool_proper, its other components, then its
   sequence split at the first element that is not a value; otherwise the
   configuration itself. *)
let focus_args index (context : Hintd.context) at config =
  match proper_types index context, config with
  | None, _ -> [config]
  | Some types, App (_, components) ->
      let sequence, _ = split_config index context.frame config at in
      let concat = (Prescan.sequence_representation index context.sequence).concat in
      let values, element, rest =
        split_at_nonvalue index types at (flatten concat sequence)
      in
      let others =
        List.filteri (fun position _ -> position <> context.frame.sequence_position)
          components
      in
      let sequence_of = Term.sequence_of_typ index context.sequence in
      others @ [sequence_of values; element; sequence_of rest]
  | Some _, (Var _ | Const _) ->
      unsupported at "focused input does not match its configuration"

(* The context variables and the hole: the source variables of the sequence
   context rule, e.g. val*, instr*, and instr_1* of z; val* instr* instr_1*. *)
type slots =
  { left : variable list
  ; focus : variable
  ; right : variable list
  }

let slots index (context : Hintd.context) =
  let source (id, typ) = Prescan.source_variable index id typ in
  { left = List.map source context.left
  ; focus = source context.hole
  ; right = List.map source context.right
  }

(* The slots renamed apart from the variables that a statement already has. *)
let slots_apart taken slots =
  let all = slots.left @ [slots.focus] @ slots.right in
  let rename =
    rename_apart (variable_names taken) (variable_names (taken @ all))
  in
  { left = List.map rename slots.left
  ; focus = rename slots.focus
  ; right = List.map rename slots.right
  }

let focus_target index (context : Hintd.context) slots config =
  App (helper index context (target_operator context),
       variable_terms slots.left @ [config] @ variable_terms slots.right)

(* identifyFocus finds a focus in [input], the sequence of the context rule. *)
let focus_condition index (context : Hintd.context) slots input =
  let _, rebuild = split_config index context.frame input context.rule.at in
  RewriteCond
    ( App (helper index context "identifyFocus",
           focus_args index context context.rule.at input)
    , focus_target index context slots (rebuild (Var slots.focus)) )

(* The one input of a call of an execution relation. *)
let call_input index relation call at =
  let metadata = Prescan.sort_metadata index in
  let source = Hintd.find_relation metadata.relations relation at in
  match call with
  | App (_, args) ->
      begin match Mixop.split (List.length source.params) args with
      | Some (_, [input]) -> input
      | _ -> unsupported at "identifyFocus requires one relation input"
      end
  | Var _ | Const _ -> unsupported at "execution premise is not a relation call"

(* The conclusion input of a rule as a call of its relation, with the
   conditions of its input patterns and the bound variables. *)
let input_parts index (source : Hintd.relation) rule =
  let RuleD (_, _, mixop, head, _) = rule.it in
  let _, input_count = execution_shape index source.id in
  let inputs = fst (Prem.split input_count (Prem.components mixop head)) in
  let index = Term.with_relation_types index source.id source.params inputs in
  let terms, conditions, bound, _ =
    Reld.translate_inputs ~defer:false index source.params inputs
  in
  index, relation_call index source terms, conditions, bound

(* The focus pattern of a rule is its conclusion input with the conditions of
   its input patterns and the premises that its hint(identifyFocus) selects,
   in source order. Each is a condition of the rule, so it holds wherever the
   rule applies; the rule checks all its premises when the focus executes as
   a request of its relation. *)
let pattern_call index source rule premises =
  let index, call, conditions, bound = input_parts index source rule in
  let selected =
    Prem.translate_all index ~bound:(Il.Free.Set.elements bound)
      ~bind_membership:true ~collect_outputs:true premises
  in
  call, conditions @ selected.conditions

let focus_call index (pattern : Hintd.focus_pattern) =
  pattern_call index pattern.source pattern.rule pattern.premises

let lift_bridge cache index (call, conditions) (bridge : Hintd.bridge) =
  let lowered =
    lowered_rule cache index bridge.Hintd.source
      bridge.ordinal bridge.rule.at
  in
  let target =
    match call_name call with
    | Some target -> target
    | None -> unsupported bridge.rule.at "delegated relation is not a call"
  in
  let (_, result), bridge_conditions =
    delegated_condition bridge.premise.at target lowered.conditions
  in
  (* Focus unifies the source input shape, while the equality guards retain
     the checks performed when that input is constructed. *)
  let delegated, input_guards =
    match bridge.premise.it with
    | RulePr (id, args, mixop, head) ->
        let _, input_count = execution_shape index id in
        let inputs, _ = Prem.split input_count (Prem.components mixop head) in
        let patterns, guards =
          inputs |> List.map (fun input ->
            match Prem.translate_pattern_parts index input with
            | Some (pattern, guards) ->
                let expression = Term.translate_exp index input in
                let checks =
                  if same_term expression pattern then guards
                  else guards @ [EqCond (expression, pattern)]
                in pattern, List.map (fun guard -> EqCondition guard) checks
            | None -> unsupported input.at "bridge input has no structural pattern")
          |> List.split
        in
        App (target, List.map (Term.translate_arg index) args @ patterns),
        List.concat guards
    | _ -> unsupported bridge.premise.at "bridge premise is not a relation"
  in
  (* The bridge's variables are renamed apart from the pattern's. *)
  let bridge_conditions =
    RewriteCond (delegated, result) :: input_guards @ bridge_conditions
  in
  let pattern_variables =
    List.fold_left condition_variables (term_variables [] call) conditions
  in
  let bridge_variables =
    List.fold_left condition_variables (term_variables [] lowered.left)
      bridge_conditions
  in
  let rename =
    rename_apart (variable_names pattern_variables)
      (variable_names (pattern_variables @ bridge_variables))
  in
  let outer = map_term_variables rename lowered.left in
  let bridge_conditions =
    List.map (map_rule_condition_variables rename) bridge_conditions
  in
  let (delegated, _), bridge_conditions =
    delegated_condition bridge.premise.at target bridge_conditions
  in
  let bindings = unify bridge.premise.at [] delegated call in
  ( substitute bindings outer
  , List.map (map_rule_condition_terms (substitute bindings)) bridge_conditions
    @ conditions
  )

let outer_call cache index (pattern : Hintd.focus_pattern) =
  List.fold_left
    (lift_bridge cache index)
    (focus_call index pattern)
    (List.rev pattern.bridges)

(* The input of a call of the context's relation. *)
let relation_input index (context : Hintd.context) call =
  match call with
  | App (name, _) when name = Prescan.rel_name index context.source.id ->
      call_input index context.source.id call context.rule.at
  | Var _ | Const _ | App _ -> unsupported context.rule.at
      "bridge chain does not end at the hinted context relation"

let request_sort index (context : Hintd.context) =
  fst (execution_shape index context.source.id)

let context_hole index (context : Hintd.context) =
  "hole-" ^ rule_name index context.source context.ordinal context.rule

(* ProperConfig: a configuration whose sequence is a Proper list (K's
   KProper), with hint(k_proper) on the sequence element. *)
let proper_config index (context : Hintd.context) =
  let metadata = Prescan.sort_metadata index in
  Option.bind (Hintd.typed_list_owner metadata context.sequence)
    (Hintd.proper_list metadata)
  |> Option.map (fun list -> helper index context "ProperConfig", list)

(* A configuration in sequence-context holes, KCont: C ~> H1 ~> ... denotes
   C plugged into H1, ...; with k_proper a block hole stays open while
   its inner sequence is Proper. KOpen is such an open term: its innermost
   configuration is a ProperConfig. One step returns a KCont; close plugs
   every hole, where a premise needs the configuration itself.
   Between steps, the open holes are a stack behind the configuration that
   the next step executes (K's k cell, C ~> K):
     < C | H1 H2 >   denotes   C plugged into H1, then into H2.
   The stack is a list with identity nil, as LIST in the Maude prelude.
   A driver steps C alone, Step(C) => K, and keeps the stack. *)
let open_declarations index (context : Hintd.context) =
  (* A KCont holds configurations only: there is no place for the
     arguments of a relation with parameters. *)
  if context.source.params <> [] then
    unsupported context.rule.at
      "a sequence context of a relation with parameters is not supported";
  let name = helper index context in
  let config_sort = Term.translate_sort index context.frame.config_typ in
  let config = Var (generated_variable "K-CONFIG" config_sort) in
  let cont = Var (generated_variable "K-CONT" (name "KCont")) in
  [ SortDecl (name "KCont")
  ; SortDecl (name "KOpen")
  ; SubsortDecl (config_sort, name "KCont")
  ; SubsortDecl (name "KOpen", name "KCont")
  ; SubsortDecl (name "KCont", request_sort index context)
  ; op (name "close") [name "KCont"] config_sort
  ; Eq (App (name "close", [config]), config, [])
  ; SortDecl (name "Hole")
  ; SortDecl (name "HoleStack")
  ; SortDecl (name "KState")
  ; SubsortDecl (name "Hole", name "HoleStack")
  ; op ~attrs:[Ctor] "nil" [] (name "HoleStack")
  ; op ~attrs:[Ctor; Assoc; Id (Const "nil")] "__"
      [name "HoleStack"; name "HoleStack"] (name "HoleStack")
  ; op ~attrs:[Ctor] "<_|_>" [name "KCont"; name "HoleStack"] (name "KState")
  ; op (name "close") [name "KState"] config_sort
  ; Eq (App (name "close", [App ("<_|_>", [cont; Const "nil"])]),
        App (name "close", [cont]), [])
  ]
  @ match proper_config index context with
    | None -> []
    | Some (proper, list) ->
        let sorts =
          List.mapi (fun position typ ->
              if position = context.frame.sequence_position then list
              else Term.translate_sort index typ)
            context.frame.components
        in
        [ SortDecl proper
        ; SubsortDecl (proper, config_sort)
        ; op ~attrs:[Ctor] (Prescan.mixop_name index context.frame.mixop) sorts proper
        ]

(* Whether a k_focus_det constructor lies below the k_proper type e. *)
let has_det index element =
  List.mem (Hintd.det_sort element, Hintd.nonvalue_sort element)
    (Hintd.proper_edges (Prescan.sort_metadata index))

let declarations ~unfold index (context : Hintd.context) =
  let name = helper index context in
  let sorts = List.map (fun (_, typ) -> Term.translate_sort index typ) in
  let config_sort = Term.translate_sort index context.frame.config_typ in
  (* identifyFocus arguments: the configuration, or with k_heatcool_proper
     its other components and the three parts of its split sequence, the
     element of sort [focus element]. *)
  let arguments_with focus =
    match proper_types index context with
    | None -> [config_sort]
    | Some (value, element) ->
        (context.frame.components
         |> List.filteri (fun position _ ->
              position <> context.frame.sequence_position)
         |> List.map (Term.translate_sort index))
        @ [ (Hintd.typed_sequence_representation value).sort
          ; focus element
          ; Term.translate_sort index context.sequence ]
  in
  let arguments = arguments_with Hintd.nonvalue_sort in
  let frozen = Frozen (List.init (List.length arguments) (fun i -> i + 1)) in
  let search =
    if unfold then [] else
    [ SortDecl (name "FocusSearch")
    ; SortDecl (name "FocusTarget")
    ; SubsortDecl (name "FocusTarget", name "FocusSearch")
    ; op ~attrs:[frozen] (name "identifyFocus") arguments (name "FocusSearch")
    ]
    (* hint(k_focus_det): the overload on <E>Det, the elements whose
       identifyFocus is an equation. *)
    @ (match proper_types index context with
       | Some (_, element) when has_det index element ->
           [op ~attrs:[frozen] (name "identifyFocus")
              (arguments_with Hintd.det_sort) (name "FocusSearch")]
       | _ -> [])
  in
  search @ [op (name "hasFocus") arguments "Bool"]
  @ (if unfold then [] else
       [op ~attrs:[Ctor] (name (target_operator context))
          (sorts context.left @ [config_sort] @ sorts context.right)
          (name "FocusTarget")])
  @ open_declarations index context

(* One identifyFocus rule per focus pattern: the pattern's input sequence
   anywhere in the context's sequence, and an hasFocus equation
   with the same pattern and conditions, which holds exactly where the rule
   finds a focus:
     rl identifyFocus(C[l p r]) => {l | C[p] | r} .
     eq hasFocus(C[l p r]) = true .                              *)
(* hint(k_focus_det): whether the element that identifyFocus splits out of
   its arguments (the one before the rest) is a k_focus_det constructor. *)
let focus_det index (context : Hintd.context) arguments =
  let metadata = Prescan.sort_metadata index in
  match proper_types index context, List.rev arguments with
  | Some _, _ :: (Const name | App (name, _)) :: _ ->
      List.exists (fun (mixop, _) ->
          Prescan.mixop_name index mixop = name && Hintd.is_det metadata mixop)
        metadata.owners
  | _ -> false

let translate_pattern ~unfold cache index (context : Hintd.context) (before, after)
    (pattern : Hintd.focus_pattern) =
  let name = helper index context in
  let call, conditions = outer_call cache index pattern in
  let focus, rebuild =
    split_config index context.frame (relation_input index context call)
      pattern.rule.at
  in
  let call_variables =
    List.fold_left condition_variables (term_variables [] call) conditions
  in
  let slots = slots_apart call_variables (slots index context) in
  let hole_typ = snd context.hole in
  let concat = (Prescan.sequence_representation index hole_typ).concat in
  let focus_parts = flatten concat focus in
  (* The singleton proof needs a non-value in the focus itself, even
     when there are other parts around it in the identifyFocus input. *)
  if Option.is_some context.partial_eval then
    Option.iter (fun types ->
      ignore (split_at_nonvalue index types pattern.rule.at focus_parts))
      (proper_types index context);
  let sequence =
    Term.sequence_of_typ index hole_typ
      (variable_terms slots.left @ focus_parts @ variable_terms slots.right)
  in
  let arguments = focus_args index context pattern.rule.at (rebuild sequence) in
  let left = App (name "identifyFocus", arguments) in
  (* hasFocus tests the context rule's whole sequence: the parts
     outside the group, renamed apart from the pattern's variables, around
     the group. *)
  let outside = List.fold_left term_variables [] (before @ after) in
  let pattern_variables =
    call_variables @ slots.left @ [slots.focus] @ slots.right
  in
  let rename =
    rename_apart (variable_names pattern_variables)
      (variable_names (pattern_variables @ outside))
  in
  let around parts = List.map (map_term_variables rename) parts in
  let whole =
    Term.sequence_of_typ index context.sequence
      (around before @ flatten concat sequence @ around after)
  in
  let right = focus_target index context slots (rebuild focus) in
  let conditions =
    try schedule_rule_conditions left conditions with
    | Unsupported reason ->
        unsupported pattern.rule.at
          ("focus of " ^ (Hintd.rule_id pattern.rule).it ^ ": " ^ reason)
  in
  let label = focus_label index pattern in
  let equation_conditions =
    conditions |> List.map (function
      | EqCondition condition -> condition
      | RewriteCond _ ->
          unsupported pattern.rule.at
            ("focus of " ^ (Hintd.rule_id pattern.rule).it
             ^ ": hasFocus cannot use a rewrite condition"))
  in
  let focus =
    if focus_det index context arguments then
      equation ~attrs:[Label label] left right equation_conditions
    else rule ~label left right conditions
  in
  (if unfold then [] else [focus]) @
  [ equation ~attrs:[Label ("context-" ^ label)]
      (App (name "hasFocus",
            focus_args index context pattern.rule.at (rebuild whole)))
      (Const "true")
      equation_conditions
  ]

(* hint(substitution_partition): the heating rule's instances under substitutions that
   partition the sequence variables x_1 ... x_k of its heating pattern, in
   order, by the first nonempty one:
     theta_i     = {x_1 |-> nil, ..., x_(i-1) |-> nil, x_i |-> x_i+}
     theta_(k+1) = {x_1 |-> nil, ..., x_k |-> nil} .
   Every ground instance of the rule is an instance of exactly one of them.
   Partitioning alone keeps every condition. *)
let partition_variables index parts =
  let metadata = Prescan.sort_metadata index in
  let list_sorts =
    "SpectecTerminals"
    :: List.map (fun owner -> (Hintd.typed_sequence_representation owner).sort)
         metadata.lists
  in
  List.filter_map (function
      | Var variable when List.mem variable.sort list_sorts -> Some variable
      | Var _ | Const _ | App _ -> None)
    parts

let nonempty_variable (variable : variable) =
  let base =
    if String.ends_with ~suffix:"*" variable.name
    then String.sub variable.name 0 (String.length variable.name - 1)
    else variable.name
  in
  let sort =
    if variable.sort = "SpectecTerminals" then "SpectecNeTerminals"
    else "Ne" ^ variable.sort
  in
  Var (generated_variable (base ^ "+") sort)

let partition variables =
  let empty = Const "nil" in
  let rec go before = function
    | [] -> [List.rev before]
    | variable :: rest ->
        List.rev ((variable, nonempty_variable variable) :: before)
        :: go ((variable, empty) :: before) rest
  in
  go [] variables

(* Drops the nil parts that a substitution leaves in a sequence. *)
let rec without_nil = function
  | App ("_ _", args) ->
      begin match List.filter (fun arg -> arg <> Const "nil")
                    (List.map without_nil args) with
      | [] -> Const "nil"
      | [arg] -> arg
      | args -> App ("_ _", args)
      end
  | App (name, args) -> App (name, List.map without_nil args)
  | (Var _ | Const _) as term -> term

(* For a singleton group, every successful focus has
   1 = |left| + |focus| + |right| and |focus| >= 1 (translate_pattern).
   Thus each residual sequence is nil. Check only the selected source IfPr
   under this substitution, never change the bindings of a retained rule. *)
let false_on_singleton index (context : Hintd.context) slots exp =
  let fail reason =
    unsupported exp.at
      ("hint(partial_eval) on " ^ context.source.id.it ^ "/"
       ^ (Hintd.rule_id context.rule).it ^ ": " ^ reason)
  in
  let residuals = slots.left @ slots.right in
  let lists = partition_variables index (variable_terms residuals) in
  if List.length lists <> List.length residuals then
    fail "expected sequence variables around the focus";
  let sigma = List.map (fun v -> v, Const "nil") lists in
  let empty_slot e =
    match Term.translate_exp index e with
    | Var _ as term when substitute sigma term = Const "nil" -> ()
    | _ -> fail "expected a residual sequence variable"
  in
  let rec eval e =
    match e.it with
    | BinE (`OrOp, `BoolT, a, b) ->
        let x = eval a and y = eval b in x || y
    | CmpE ((`EqOp | `NeOp) as op, _, a, b) ->
        begin match a.it, b.it with
        | ListE [], _ -> empty_slot b
        | _, ListE [] -> empty_slot a
        | _ -> fail "expected a comparison with eps"
        end;
        op = `EqOp
    | _ -> fail "expected IfPr with residual sequence comparisons to eps or their disjunction"
  in
  not (eval exp)

let heat_rules index (context : Hintd.context) label (before, group, after) slots
    left right conditions =
  if not context.partitioned then [rule ~label:(label "heat") left right conditions]
  else
    match partition_variables index (before @ group @ after) with
    | [] -> unsupported context.rule.at
        "substitution_partition: the heating pattern has no sequence variable"
    | variables ->
        let prune_singletons =
          match context.partial_eval with
          | None -> false
          | Some exp -> false_on_singleton index context slots exp
        in
        partition variables
        |> List.mapi (fun position bindings ->
             let apply term = without_nil (substitute bindings term) in
             let singleton =
               match group with
               | [prefix; _; suffix] ->
                   apply prefix = Const "nil" && apply suffix = Const "nil"
               | _ -> false
             in
             if prune_singletons && singleton then None
             else
               Some (rule ~label:(label ("heat-" ^ string_of_int (position + 1)))
                 (apply left) (apply right)
                 (List.map (map_rule_condition_terms apply) conditions)))
        |> List.filter_map Fun.id

(* The context rule lowered, with its sequence, the configuration around it,
   and the sequence parts before and after the group, which is a run of slot
   variables: a and b of C[a l x r b]. *)
let outside_group index (context : Hintd.context) =
  let lowered =
    Reld.lower_execution_rule index context.source.id context.source.params
      (execution_policy index context.source.id) [] context.ordinal context.rule
  in
  let sequence, rebuild =
    split_config index context.frame (relation_input index context lowered.left)
      context.rule.at
  in
  let slots = slots index context in
  let concat = (Prescan.sequence_representation index context.sequence).concat in
  let group_slots = slots.left @ [slots.focus] @ slots.right in
  let rec run slots parts =
    match slots, parts with
    | [], rest -> Some rest
    | slot :: slots, Var variable :: parts when same_variable slot variable ->
        run slots parts
    | _ -> None
  in
  let rec split before parts =
    match run group_slots parts, parts with
    | Some after, _ -> List.rev before, after
    | None, part :: parts -> split (part :: before) parts
    | None, [] -> unsupported context.rule.at
        "the group is not a run of its translated sequence"
  in
  let before, after = split [] (flatten concat sequence) in
  lowered, rebuild, slots, before, after

(* The group as the heating pattern matches it. With hint(k_heatcool_proper)
   it is VALS PINSTR GROUP (names from the types val and instr): the values
   before its first element that is not a value, PINSTR (of sort <E>NonValue, hint(k_proper "v") on the element
   type e: proper or hint(maude_result)), and the rest.
   Every sequence with a non-value element has exactly one such split; a
   sequence of values only has nothing to execute and is not heated. *)
let group_parts index (context : Hintd.context) taken group =
  match proper_types index context with
  | None -> [group]
  | Some (value, element) ->
      let fresh name sort =
        Var (rename_apart taken taken (generated_variable name sort))
      in
      [ fresh (list_variable value) (Hintd.typed_sequence_representation value).sort
      ; fresh (nonvalue_variable element) (Hintd.nonvalue_sort element)
      ; group
      ]

(* With hint(k_proper) on the sequence element, the hole of a rule whose
   premise steps a whole nested sequence (a block such as LABEL) is plugged
   back only when that sequence has nothing left to heat, a NonProper list
   (K's KResult): the inner result's sequence variable x becomes NPx of that
   sort. [] without k_proper. The hole of the sequence context itself is
   always plugged: its focus is a redex whose result may need the values
   around it, e.g. the arguments of the CALL_REF that CALL steps to. *)
let nonproper_binding index (context : Hintd.context) result at =
  let metadata = Prescan.sort_metadata index in
  match Option.bind (Hintd.typed_list_owner metadata context.sequence)
          (Hintd.nonproper_list metadata) with
  | None -> []
  | Some sort ->
      match fst (split_config index context.frame result at) with
      | Var variable ->
          [variable, Var (generated_variable ("NP" ^ variable.name) sort)]
      | Const _ | App _ ->
          unsupported at "the inner result's sequence is not a variable"

let execution_input_count index name =
  match Prescan.relation_policy index (name $ no_region) with
  | Ok (Prescan.Execution {input_count; _}) -> Some input_count
  | Ok (Prescan.Compute _ | Prescan.Check _) | Error _ -> None

(* Whether the hole of [premise] of [rule] stays open while its sequence is
   Proper, read off the hint and the rule itself: the rule has
   hint(k_heatcool_proper "x*") ([proper]), its sequence type has
   hint(k_proper "v"), and the rule steps a block,
     z; (LABEL_ n `{instr_0*} instr* )  ~>  z'; (LABEL_ n `{instr_0*} instr'* )
   (Hintd.reapplies_with_block: x* is a whole constructor argument and the
   output is the input with each premise input variable replaced by its
   premise output variable). The hint states that no other rule
   steps the configuration while x* is Proper; the translator does not check
   other rules. *)
let opens_block ~proper index (context : Hintd.context) (source : Hintd.relation) rule premise =
  proper
  && Option.is_some (proper_config index context)
  && Option.is_some (proper_types index {context with proper = true})
  && match
       Hintd.reapplies_with_block (Prescan.sort_metadata index)
         (execution_input_count index) context.frame source rule premise
     with
     | Some (true, Some _) -> true
     | Some _ | None -> false

(* Whether the hole of [premise] of [rule] stays open over an open term
   (KOpen): its rule applies again to its own output (Hintd.reapplies_with_block),
   and, for a block, the block opens (opens_block). *)
let hole_stacks ~proper index (context : Hintd.context) (source : Hintd.relation) rule premise =
  match
    Hintd.reapplies_with_block (Prescan.sort_metadata index)
      (execution_input_count index) context.frame source rule premise
  with
  | Some (true, Some _) -> opens_block ~proper index context source rule premise
  | Some (true, None) -> true
  | Some (false, _) | None -> false

(* The KCont declarations of a hole of a sequence-context relation. With
   [stacks], a hole around a KOpen is open; with [opens] too, so is a hole
   around a ProperConfig. close plugs the hole. An open hole that one step
   returns moves onto the stack, where [cool], the hole's cooling equation
   (c' ~> H = C'), plugs it back:
     eq < K-OPEN ~> H | HS > = < K-OPEN | H HS > .
     eq < c' | H HS > = < C' | HS > .                                       *)
let open_hole ~stacks ~opens ~cool index (context : Hintd.context) hole_sort hole
    result right =
  let name = helper index context in
  let kopen = Var (generated_variable "K-OPEN" (name "KOpen")) in
  let open_hole = Var (generated_variable "K-HOLE" hole_sort) in
  let stack = Var (generated_variable "K-STACK" (name "HoleStack")) in
  let state term holes = App ("<_|_>", [term; holes]) in
  let push term = App ("_ _", [term; stack]) in
  let close term = App (name "close", [term]) in
  let config = Var (generated_variable "K-CONFIG"
                      (Term.translate_sort index context.frame.config_typ)) in
  let cool_left, cool_right = cool in
  (* Over an open term the hole stays open only if its rule applies again
     to its own output (stacks); otherwise the open term is closed and the
     hole plugged. A hole over anything else is a request (R(c) ~> H), not
     a KCont: if its cooling fails, it is no state of the driver. *)
  (if stacks then
       [ op ~attrs:[Frozen [2]] "_~>_" [name "KOpen"; hole_sort] (name "KOpen")
       ; Ceq (close (App ("_~>_", [kopen; hole])), close right,
              [MatchCond (result, close kopen)], [])
       ; SubsortDecl (hole_sort, name "Hole")
       ; Eq (state (App ("_~>_", [kopen; open_hole])) stack,
             state kopen (push open_hole), [])
       ; Eq (state cool_left (push hole), state cool_right stack, [])
       ; Ceq (close (state config (push hole)), close (state right stack),
              [MatchCond (result, config)], []) ]
     else
       [ Eq (App ("_~>_", [kopen; open_hole]),
             App ("_~>_", [close kopen; open_hole]), []) ])
  @ match stacks && opens, proper_config index context with
    | true, Some (proper, _) ->
        let config = Var (generated_variable "K-PROPER" proper) in
        [ op ~attrs:[Frozen [2]] "_~>_" [proper; hole_sort] (name "KOpen")
        ; Ceq (close (App ("_~>_", [config; hole])), close right,
               [MatchCond (result, config)], [])
        ; Eq (state (App ("_~>_", [config; open_hole])) stack,
              state config (push open_hole), [])
        ]
    | _ -> []

(* The sequence context rule itself: match the group as one sequence GROUP,
   heat at the focus that identifyFocus finds in it, and plug the inner result
   back between the context variables.
     crl R(C[a GROUP b]) => R'(C[x]) ~> hole-R-r(a, l, r, b)
       if identifyFocus(C[GROUP]) => {l | C[x] | r} /\ ... .
     eq c' ~> hole-R-r(a, l, r, b) = C'[a l x' r b] .
   The premises stay in the rule. *)
let context_transitions ~unfold index (context : Hintd.context) =
  let lowered, rebuild, slots, before, after = outside_group index context in
  let (inner_call, inner_result), remaining =
    delegated_condition context.rule.at
      (Prescan.rel_name index context.inner_relation) lowered.conditions
  in
  let taken =
    variable_names
      (List.fold_left condition_variables
         (term_variables (term_variables [] lowered.left) lowered.right)
         lowered.conditions)
  in
  (* The group, named after the hole's element type: INSTRS for instr*. *)
  let group =
    let name = sequence_variable index (snd context.hole) in
    Var (rename_apart taken taken
           (generated_variable name (Term.translate_sort index context.sequence)))
  in
  let parts = group_parts index context taken group in
  let sequence parts = Term.sequence_of_typ index context.sequence parts in
  let left =
    relation_call index context.source [rebuild (sequence (before @ parts @ after))]
  in
  let label = stage_label index context.source context.ordinal context.rule in
  (* The context rule's own variables are the slots: nothing to rename. *)
  let identify = focus_condition index context slots (rebuild (sequence parts)) in
  let conditions = schedule_rule_conditions left (identify :: remaining) in
  let needed = term_variables [] lowered.right in
  let captures =
    List.fold_left term_variables [] before
    |> List.rev
    |> (fun outer -> outer @ slots.left @ slots.right
                     @ List.rev (List.fold_left term_variables [] after))
    |> List.filter (fun variable -> List.exists (same_variable variable) needed)
  in
  let name = context_hole index context in
  let hole_sort = String.capitalize_ascii name in
  let hole = App (name, variable_terms captures) in
  let request_sort = request_sort index context in
  [ SortDecl hole_sort
  ; op ~attrs:[Ctor] name (List.map (fun variable -> variable.sort) captures) hole_sort
  ; op ~attrs:[Frozen [2]] "_~>_" [request_sort; hole_sort] request_sort
  ]
  @ (let RuleD (_, _, _, _, prems) = context.rule.it in
     let holds decide =
       prems |> List.exists (fun premise ->
         match premise.it with
         | RulePr (id, _, _, _) when id.it = context.inner_relation.it ->
             decide index context context.source context.rule premise
         | RulePr _ | IfPr _ | LetPr _ | ElsePr | IterPr _ -> false)
     in
     open_hole ~stacks:(holds (hole_stacks ~proper:context.proper))
       ~opens:(holds (opens_block ~proper:context.proper))
       ~cool:(inner_result, lowered.right)
       index context hole_sort hole inner_result lowered.right)
  @ (if unfold then [] else heat_rules index context label (before, parts, after) slots
      left (App ("_~>_", [inner_call; hole])) conditions)
  @ [ Eq (App ("_~>_", [inner_result; hole]), lowered.right, [Label (label "cool")]) ]

let unlabeled attrs =
  List.filter (function Label _ -> false | Owise -> true) attrs

let unique_candidates candidates =
  let key statement =
    let names = ref [] in
    let rename variable =
      let existing =
        List.find_opt (fun (original, _) -> same_variable original variable) !names
      in
      match existing with
      | Some (_, canonical) -> canonical
      | None ->
          let canonical =
            source_variable (string_of_int (List.length !names)) variable.sort
          in
          names := (variable, canonical) :: !names;
          canonical
    in
    let statement =
      match statement with
      | Rl (_, left, right) -> Rl (None, left, right)
      | Crl (_, left, right, conditions) -> Crl (None, left, right, conditions)
      | Eq (left, right, attrs) -> Eq (left, right, unlabeled attrs)
      | Ceq (left, right, conditions, attrs) ->
          Ceq (left, right, conditions, unlabeled attrs)
      | _ -> raise (Unsupported "expected a focus candidate or an equation")
    in
    map_statement_variables rename statement
  in
  let _, kept =
    List.fold_left
      (fun (seen, kept) candidate ->
        let canonical = key candidate in
        if List.mem canonical seen then seen, kept
        else canonical :: seen, candidate :: kept)
      ([], []) candidates
  in
  List.rev kept

(* Heated rules *)

(* Whether a heated rule gets an enabled<Rule> start condition: it is
   translated by heatcool_rule and its first execution premise steps a
   relation without a sequence context. *)
let has_enabled index (heated : Hintd.heatcool) =
  let RuleD (_, _, _, _, premises) = heated.rule.it in
  Option.is_none heated.unfolding
  && not heated.unfold_bridge
  && not (Prescan.is_context_rule index heated.source.id heated.rule)
  && match Hintd.execution_premises (execution_input_count index) premises with
     | (target, _, _, _) :: _ -> Option.is_none (sequence_context index target)
     | [] -> false

(* The name of an enabled<Rule> helper: the hinted rule's name
   (Step/pure -> enabledPure), or an unnamed rule's relation name. Rule names
   repeat across relations, so a name that another such helper would also
   take keeps its relation (RunA/w -> enabledRunA-w). *)
let enabled_name index (heated : Hintd.heatcool) =
  let short (h : Hintd.heatcool) =
    let id = Hintd.rule_id h.rule in
    if id.it <> "" then Prescan.sanitize id.it
    else rule_name index h.source h.ordinal h.rule
  in
  let shared =
    List.exists (fun (other : Hintd.heatcool) ->
        not (other.source.id.it = heated.source.id.it
             && other.ordinal = heated.ordinal)
        && has_enabled index other
        && short other = short heated)
      (Prescan.heatcool index)
  in
  "enabled" ^ String.capitalize_ascii
    (if shared then rule_name index heated.source heated.ordinal heated.rule
     else short heated)

(* The start condition of a premise whose relation has no sequence context:
 * enabled<Rule>(inputs) = true for an input that the conclusion input
 * of some rule of the relation matches, with the conditions of its input
 * patterns and the premises that its hint(identifyFocus) selects, as in a
 * focus rule. On any other input it stays unreduced and the condition fails.
 * The rule checks all its premises when the suspended request executes.
 * Returns the statements and the condition; the helper is named after the
 * source rule. *)
let identify_statements index (heated : Hintd.heatcool) target args =
  let metadata = Prescan.sort_metadata index in
  let relation = Hintd.find_relation metadata.relations target heated.rule.at in
  let name = enabled_name index heated in
  let params, _, typ, _ = Il.Env.find_rel metadata.type_env target in
  let _, count = execution_shape index target in
  let input_types, _ = Prem.split count (Reld.component_types typ) in
  let domain = Param.translate_sorts index params
    @ List.map (Term.translate_sort index) input_types in
  let equation ordinal rule =
    let label =
      "focus-" ^ rule_label index heated.source heated.ordinal heated.rule ^ "-"
      ^ rule_label index relation ordinal rule
    in
    let premises =
      Hintd.selected_premises metadata (execution_input_count index) relation rule
    in
    match pattern_call index relation rule premises with
    | App (_, inputs), conditions ->
        let left = App (name, inputs) in
        let conditions =
          schedule_rule_conditions left conditions
          |> List.map (function
               | EqCondition condition -> condition
               | RewriteCond _ ->
                   unsupported rule.at
                     (name ^ " cannot use a rewrite condition"))
        in
        Maude_il.equation ~attrs:[Label label] left (Const "true") conditions
    | (Var _ | Const _), _ ->
        unsupported heated.rule.at "rule input is not a relation call"
  in
  op name domain "Bool"
  :: unique_candidates
       (relation.rules
        |> List.mapi (fun ordinal rule -> ordinal, rule)
        |> List.filter (fun (_, rule) ->
             not (Prescan.is_context_rule index relation.id rule))
        |> List.map (fun (ordinal, rule) -> equation ordinal rule)),
  [EqCondition (BoolCond (App (name, args)))]

(* The start condition of the first execution premise: its input has a focus,
 * a part that some rule of the premise's relation can step. For a relation
 * with a sequence context, hasFocus holds where identifyFocus
 * finds one in the input's sequence; the split itself is not needed here.
 * Otherwise an enabled<Rule> equation must match. *)
let start_condition index (heated : Hintd.heatcool) target call =
  match sequence_context index target, call with
  | Some context, _ ->
      if context.proper && not heated.proper then
        unsupported heated.rule.at
          "hasFocus of a k_heatcool_proper context needs \
           hint(k_heatcool_proper) on the premise sequence of this rule";
      let input = call_input index target call heated.rule.at in
      [], [EqCondition (BoolCond
             (App (helper index context "hasFocus",
                   focus_args index context heated.rule.at input)))]
  | None, App (_, args) -> identify_statements index heated target args
  | None, (Var _ | Const _) ->
      unsupported heated.rule.at "execution premise is not a relation call"

(* hint(k_heatcool_proper "x*") on a rule that is not a sequence context: its
   first execution premise steps x*, the sequence of a configuration of a
   k_heatcool_proper context. x* becomes VALS PINSTR XS, its split at the
   first element that is not a value, throughout the rule, so that
   hasFocus takes the parts; a sequence of values only has
   nothing to step. *)
let split_premise_sequence index (heated : Hintd.heatcool) (body : Reld.rule_body) =
  let at = heated.rule.at in
  let fail reason = unsupported at ("k_heatcool_proper: " ^ reason) in
  let RuleD (_, quants, _, _, prems) = heated.rule.it in
  (* The hinted variable, e.g. instr* of hint(k_heatcool_proper "instr*"). *)
  let named =
    match heated.group with
    | Some [member] ->
        let id, typ = Hintd.quant_type quants member.it at in
        Prescan.source_variable index id typ
    | Some _ | None -> fail "requires one sequence variable"
  in
  (* The sequence contexts of the execution premises whose input sequence is
     the hinted variable. *)
  let contexts =
    prems |> List.concat_map (fun prem ->
      match prem.it with
      | RulePr (target, _, _, _) ->
          begin match sequence_context index target with
          | None -> []
          | Some context ->
              body.conditions |> List.filter_map (function
                | RewriteCond ((App (name, _) as call), _)
                  when name = Prescan.rel_name index target ->
                    let input = call_input index target call at in
                    begin match fst (split_config index context.frame input at) with
                    | Var variable when variable.name = named.name -> Some (context, variable)
                    | Var _ | Const _ | App _ -> None
                    end
                | RewriteCond _ | EqCondition _ -> None)
          end
      | IfPr _ | LetPr _ | ElsePr | IterPr _ -> [])
  in
  let context, variable =
    match contexts with
    | (context, variable) :: rest
      when List.for_all (fun ((other : Hintd.context), other_variable) ->
             other.source.id.it = context.Hintd.source.id.it
             && other_variable = variable) rest -> context, variable
    | _ :: _ -> fail "the hinted sequence is stepped by different relations"
    | [] -> fail ("no execution premise steps `" ^ named.name ^ "` as its sequence")
  in
  if proper_types index context = None then
    fail "the premise's sequence context has no hint(k_heatcool_proper)";
  let taken =
    variable_names
      (List.fold_left condition_variables
         (term_variables (term_variables [] body.left) body.right) body.conditions)
  in
  let group =
    generated_variable (sequence_variable index context.sequence)
      (Term.translate_sort index context.sequence)
  in
  let split =
    Term.sequence_of_typ index context.sequence
      (group_parts index context taken (Var (rename_apart taken taken group)))
  in
  let bindings = [variable, split] in
  { body with
    left = substitute bindings body.left
  ; right = substitute bindings body.right
  ; conditions = List.map (map_rule_condition_terms (substitute bindings)) body.conditions }

(* A RulePr suspends this rule. Its result pattern resumes the remaining
   premises in source order; only live, already-bound variables enter a hole. *)
let heatcool_rule index (heated : Hintd.heatcool) =
  let source = heated.source in
  let RuleD (id, _, _, _, prems) = heated.rule.it in
  let fail reason =
    unsupported heated.rule.at
      ("RuleD " ^ source.id.it ^ "/" ^ id.it ^ ": " ^ reason)
  in
  let policy = execution_policy index source.id in
  let outer_sort, _ = execution_shape index source.id in
  let executions =
    prems |> List.filter_map (fun prem -> match prem.it with
      | RulePr (target, _, _, _) ->
          begin match Prescan.relation_policy index target with
          | Ok (Prescan.Execution {request_sort; _}) -> Some (target, request_sort, prem)
          | _ -> None
          end
      | IfPr _ | LetPr _ ->
          if Prem.prem_has_rewrite_call index prem then
            fail "rewrite-backed expression requires a separate hint contract";
          None
      | ElsePr | IterPr _ ->
          fail "unsupported premise under k_heatcool")
  in
  let body =
    Reld.lower_rule_body ~head:(Prescan.rel_name index source.id)
      index source.id source.params policy heated.rule
  in
  if body.otherwise then fail "ElsePr requires an explicit complement";
  let body = if heated.proper then split_premise_sequence index heated body else body in
  let suffix = rule_name index source heated.ordinal heated.rule in
  let label = stage_label index source heated.ordinal heated.rule in
  let bound_condition variables = function
    | RewriteCond (_, pattern) | EqCondition (MatchCond (pattern, _)) ->
        term_variables variables pattern
    | EqCondition _ -> variables
  in
  let rec before_execution equations = function
    | EqCondition condition :: rest -> before_execution (condition :: equations) rest
    | rest -> List.rev equations, rest
  in
  let rec resume initial stage left right conditions remaining =
    let guards, pending = before_execution [] conditions in
    let bound = List.fold_left bound_condition (term_variables [] left)
        (List.map (fun guard -> EqCondition guard) guards) in
    match pending, remaining with
    | [], [] ->
        if initial then fail "hint has no execution condition";
        if not (variables_bound bound right) then
          fail "plug has an unbound output";
        [equation ~attrs:[Label (label "cool")] left right guards]
    | RewriteCond (call, result) :: rest, (target, inner_sort, premise) :: targets ->
        if not (variables_bound bound call) then
          fail "RulePr input is not bound before split";
        let needed = List.fold_left condition_variables
            (term_variables (term_variables [] body.right) result) rest in
        let captures = List.filter
            (fun variable -> List.exists (same_variable variable) needed) bound in
        (* With several execution premises, a hole is named after the relation
           of the premise it waits for, numbered only if that repeats. *)
        let stage_suffix =
          let same (other, _, _) = other.it = target.it in
          match List.length executions, List.length (List.filter same executions) with
          | 1, _ -> ""
          | _, 1 -> "-" ^ Prescan.rel_name index target
          | _ -> "-" ^ Prescan.rel_name index target ^ "-" ^ string_of_int stage
        in
        let name = "hole-" ^ suffix ^ stage_suffix in
        let sort = "Hole-" ^ suffix ^ stage_suffix in
        let hole = App (name, List.map (fun variable -> Var variable) captures) in
        let suspended = App ("_~>_", [call; hole]) in
        (* A premise of a relation with a sequence context may return an open
           configuration (KCont). In a context rule of that relation it stays
           open until its sequence is NonProper; elsewhere the rest needs it
           plugged: close. *)
        let opened, returned, right, rest =
          match sequence_context index target with
          | Some context when target.it = source.id.it ->
              (* A premise after this one is checked only by the cooling, which
                 an open hole postpones: such a hole is plugged at every step. *)
              let last =
                match List.rev prems with
                | final :: _ -> final == premise
                | [] -> false
              in
              let opens =
                last
                && opens_block ~proper:heated.proper index context source heated.rule premise
              in
              let np =
                if opens then nonproper_binding index context result heated.rule.at
                else []
              in
              open_hole
                ~stacks:(last
                         && hole_stacks ~proper:heated.proper index context source heated.rule premise)
                ~opens ~cool:(substitute np result, substitute np right)
                index context sort hole result right,
              App ("_~>_", [substitute np result; hole]), substitute np right,
              List.map (map_rule_condition_terms (substitute np)) rest
          | Some context ->
              let open_term =
                Var (generated_variable "K-CONT" (helper index context "KCont"))
              in
              [],
              App ("_~>_", [open_term; hole]), right,
              EqCondition (MatchCond
                (result, App (helper index context "close", [open_term])))
              :: rest
          | None -> [], App ("_~>_", [result; hole]), right, rest
        in
        let transition =
          if initial then
            let statements, start =
              start_condition index heated target call
            in
            statements
            @ [rule ~label:(label "heat") left suspended
                 (List.map (fun guard -> EqCondition guard) guards @ start)]
          else [equation ~attrs:[Label (label "next")] left suspended guards]
        in
        [ SortDecl sort
        ; op ~attrs:[Ctor] name (List.map (fun variable -> variable.sort) captures) sort
        ; op ~attrs:[Frozen [2]] "_~>_" [inner_sort; sort] outer_sort
        ] @ opened @ transition
        @ resume false (stage + 1) returned right rest targets
    | _ -> fail "lowered execution conditions do not match direct RulePr premises"
  in
  resume true 1 body.left body.right body.conditions executions

(* Only variables and free constructors can be matched structurally here.
   A SubE, for example, could lose a narrower variable's domain. *)
let rec bridge_pattern index exp =
  match exp.it with
  | VarE _ -> true
  | CaseE (_, {it = TupE fields; _}, _) -> List.for_all (bridge_pattern index) fields
  | IterE (body, iter) ->
      Iter.identity_source ~pattern:false index body iter
      |> Option.fold ~none:false ~some:(fun source ->
           Il.Eq.eq_typ source.note exp.note && bridge_pattern index source)
  | _ -> false

(* Unfold L -> T -- R(P) -> Y once. Only the bridge variables are
   instantiated. Each child R(A) -> B if C supplies P := A and Y := B. *)
let unfold_bridge cache index (heated : Hintd.heatcool) =
  let source = heated.source in
  let RuleD (id, _, _, _, premises) = heated.rule.it in
  let fail reason =
    unsupported heated.rule.at
      ("RuleD " ^ source.id.it ^ "/" ^ id.it ^ ": unfold_bridge " ^ reason)
  in
  let target, arguments =
    match premises with
    | [{it = RulePr (target, [], op, exp); _}] -> target, Prem.components op exp
    | _ -> fail "requires a single unparameterized RulePr"
  in
  let child = Hintd.find_relation (Prescan.sort_metadata index).relations target target.at in
  if child.rules = [] || List.exists (Prescan.is_heatcool_rule index target) child.rules then
    fail "requires a nonempty relation of ordinary execution rules";
  let _, arity = execution_shape index target in
  let inputs, outputs = Prem.split arity arguments in
  let domains, ranges = Prem.split arity (Reld.component_types child.typ) in
  let at_type arg typ = Il.Eq.eq_typ arg.note typ && bridge_pattern index arg in
  if not (List.for_all2 at_type inputs domains) then
    fail "requires structural inputs at the declared types";
  let result_sort =
    match outputs, ranges with
    | [result], [typ] when at_type result typ -> Term.translate_sort index typ
    | _ -> fail "requires one result at the declared output type"
  in
  let policy = execution_policy index source.id in
  let outer =
    Reld.lower_execution_rule index source.id [] policy [] heated.ordinal heated.rule
  in
  let _, count = execution_shape index source.id in
  let _, results = Prem.split count (Reld.component_types source.typ) in
  let rhs, conditions = Reld.execution_parts (Reld.output_sort index results) outer in
  let call, output, rest =
    match conditions with
    | RewriteCond (call, Var y) :: rest
      when y.sort = result_sort && not (occurs y outer.left || occurs y call)
        && variables_bound (term_variables [] outer.left) call -> call, y, rest
    | _ -> fail "requires bound inputs and a fresh result without preceding guards"
  in
  let outer_vars = List.fold_left condition_variables
      (term_variables (term_variables [] outer.left) rhs) conditions in
  let unfold (inner : Reld.execution_rule) =
    let right, checks = Reld.execution_parts result_sort inner in
    let vars = List.fold_left condition_variables
        (term_variables (term_variables [] inner.left) right) checks in
    let rename = rename_apart (variable_names vars) (variable_names (outer_vars @ vars)) in
    let apart = map_term_variables rename in
    match match_term [] (apart call) inner.left with
    | None ->
        let id = Hintd.rule_id (List.nth child.rules inner.ordinal) in
        fail ("cannot structurally match " ^ target.it ^ "/" ^ id.it)
    | Some bindings ->
        let bindings = (rename output, right) :: bindings in
        let apply term = substitute bindings (apart term) in
        rule (apply outer.left) (apply rhs)
          (checks @ List.map (map_rule_condition_terms apply) rest)
  in
  List.map unfold (lower_relation cache index child)

let translate_relation index id =
  let outside context =
    let _, _, _, before, after = outside_group index context in
    before, after
  in
  let cache = Hashtbl.create 4 in
  let sequence =
    match sequence_context index id with
    | None -> []
    | Some context ->
        let unfold = List.exists (fun (h : Hintd.heatcool) ->
          h.rule == context.rule && Option.is_some h.unfolding) (Prescan.heatcool index) in
        declarations ~unfold index context
        @ (context.patterns
           |> List.concat_map
                (translate_pattern ~unfold cache index context (outside context))
           |> unique_candidates)
        @ context_transitions ~unfold index context
  in
  let heated =
    Prescan.heatcool index
    |> List.filter (fun (heated : Hintd.heatcool) ->
         heated.source.id.it = id.it
         && Option.is_none heated.unfolding
         && not (Prescan.is_context_rule index heated.source.id heated.rule))
    |> List.concat_map (fun heated ->
         if heated.Hintd.unfold_bridge then unfold_bridge cache index heated
         else heatcool_rule index heated)
  in
  sequence @ heated
