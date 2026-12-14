(* The analysis driver and its output: a copy of the SpecTec files with each
   added hint written in its declaration, as a person would write it: a field
   hint after the field's type, a syntax hint before its `=`, a relation or
   definition hint at the end of its header. A target declared several times
   gets its hints at its first declaration. *)

open Util.Source
open Source

let field_hints source record field =
  type_insts source record
  |> Option.value ~default:[]
  |> List.concat_map (fun inst ->
       match inst.it with
       | Il.Ast.InstD (_, _, {it = StructT fields; _}) ->
           List.concat_map
             (fun (atom, _, hints) ->
               if Il.Print.string_of_atom atom = field then hints else [])
             fields
       | InstD _ -> [])

(* maude_assume and maude_trans: fixed hints, not analysed, added in normal
   mode where the rule or definition has a premise of each named relation;
   with --strict the user writes them. Each is an assumption; its reason
   says what is assumed (docs/TRANSLATION.md, Application in Wasm). *)
let fixed =
  [ Rule ("Ref_ok", "sub"), "maude_assume \"Reftype_ok\"",
    "assumed: rt is closed and well-formed, a type of a validated module or of a store instance"
  ; Rule ("Heaptype_sub", "trans"),
    "maude_trans \"ANY\" \"EQ\" \"I31\" \"STRUCT\" \"ARRAY\" \"FUNC\" \"EXN\" \"EXTERN\"",
    "assumed: the intermediate heap type of a chain is one of these abstract heap types"
  ; Rule ("Heaptype_sub", "trans"), "maude_assume \"Heaptype_ok\"",
    "assumed: every intermediate of maude_trans is OK (Heaptype_ok/abs)"
  ; Definition "instantiate", "maude_assume \"Module_ok\" \"Externaddr_ok\"",
    "assumed: the module is valid and the external addresses match its imports" ]

let fixed_hints source =
  let premises target =
    match target with
    | Rule (relation, rule) ->
        relations source
        |> List.concat_map (fun (id, _, _, rules) ->
             if id.it <> relation then []
             else
               List.concat_map
                 (fun r -> let Il.Ast.RuleD (rid, _, _, _, prems) = r.it in if rid.it = rule then prems else [])
                 rules)
    | Definition name ->
        definitions source
        |> List.concat_map (fun (id, _, clauses) ->
             if id.it <> name then []
             else List.concat_map (fun c -> let Il.Ast.DefD (_, _, _, prems) = c.it in prems) clauses)
    | Syntax _ | Relation _ | Field _ -> []
  in
  let rec relation_of (prem : Il.Ast.prem) =
    match prem.it with
    | RulePr (id, _, _, _) -> Some id.it
    | IterPr (prem, _) -> relation_of prem
    | IfPr _ | LetPr _ | ElsePr -> None
  in
  List.filter_map
    (fun (target, hint, reason) ->
      let used = List.filter_map relation_of (premises target) in
      let name, args = parse_hint hint in
      let needed = if name = "maude_assume" then args else [] in
      if used <> [] && List.for_all (fun r -> List.mem r used) needed then
        Some {target; hint; status = Assumed; reason}
      else None)
    fixed

(* Hints that later analyses read are added to the source first: the fixed
   maude_assume and maude_trans decide which relations the translation
   reaches, k_heatcool decides the sequence contexts of identifyFocus. *)
let analyse ~strict ~builtins ~implemented ?(written_rules = []) source =
  let fixed = if strict then [] else fixed_hints source in
  let source = with_results source fixed in
  let sorts = Sorts.analyze source in
  let relations, relation_notes = Relations.analyze ~strict source in
  let stored, stored_notes = Stored.analyze ~strict source in
  let heatcool, heatcool_notes = if strict then [], [] else Rewrites.heatcool source in
  (* the user's maude_rule seeds the rule analysis and the others *)
  let source' = with_results source written_rules in
  (* the rule analysis of the source, plus what the user's maude_rule adds
     to it (callers of a function the analysis does not find rewriting) *)
  let rule =
    let inferred = Rewrites.rule_definitions source in
    inferred
    @ List.filter
        (fun (r : result) ->
          not (List.exists (fun (r' : result) -> r'.target = r.target) (inferred @ written_rules)))
        (Rewrites.rule_definitions source')
  in
  let kind, kind_notes, partial = Kind.analyze ~builtins ~implemented (with_results source' rule) in
  let focus, focus_notes = Focus.analyze ~partial (with_results source heatcool) in
  (* the user's maude_rule counts too: a condition on such a call
     contradicts nothing *)
  let disjoint = Disjoint.analyze (with_results source' rule) in
  fixed @ sorts @ relations @ stored @ heatcool @ rule @ kind @ focus @ disjoint,
  relation_notes @ stored_notes @ heatcool_notes @ kind_notes @ focus_notes

(* The hints that the analysis decides. maude_assume and maude_trans are
   fixed; with --strict they and k_heatcool are the user's. *)
let decided ~strict =
  [ "maude_sort"; "maude_subsort"; "maude_check"; "maude_compute"; "maude_subsume";
    "maude_map"; "maude_array"; "maude_disjoint"; "identifyFocus"; "maude_rule"; "maude_kind" ]
  @ if strict then [] else ["k_heatcool"]

(* A builtin, or a definition without clauses that a builtin file gives
   equations ($utf8), is implemented by hand (translator/builtins/): a
   builtin's arrow is declared there, such a definition's maude_kind is the
   user's. The analysis leaves them alone. *)
let builtin ~implemented source name =
  has "builtin" (definition_hints source name)
  || List.exists (fun (id, _, clauses) -> id.it = name && clauses = []) (definitions source)
     && Kind.implemented implemented name

let without_decided ~strict ~implemented source =
  let decided = decided ~strict in
  let keep = List.filter (fun (hint : Il.Ast.hint) -> not (List.mem hint.hintid.it decided)) in
  let keep_def name =
    List.filter (fun (hint : Il.Ast.hint) ->
        not (List.mem hint.hintid.it decided) || (hint.hintid.it = "maude_kind" && builtin ~implemented source name))
  in
  let strip (hintdef : Il.Ast.hintdef) =
    { hintdef with
      it =
        (match hintdef.it with
         | TypH (id, hints) -> Il.Ast.TypH (id, keep hints)
         | RelH (id, hints) -> RelH (id, keep hints)
         | DecH (id, hints) -> DecH (id, keep_def id.it hints)
         | GramH (id, hints) -> GramH (id, hints)
         | RuleH (relation, rule, hints) -> RuleH (relation, rule, keep hints)) }
  in
  {source with hints = List.map strip source.hints}

let hint_text (hint : Il.Ast.hint) =
  let name = hint.hintid.it in
  name ^ String.concat "" (List.map (Printf.sprintf " %S") (texts name [hint]))

(* The decided hints written in the source, as results. *)
let written ~strict ~implemented source =
  let decided = decided ~strict in
  let result target (hint : Il.Ast.hint) =
    if List.mem hint.hintid.it decided then
      Some {target; hint = hint_text hint; status = Proven; reason = "written in the source"}
    else None
  in
  let declared =
    List.concat_map
      (fun (hintdef : Il.Ast.hintdef) ->
        match hintdef.it with
        | TypH (id, hints) -> List.filter_map (result (Syntax id.it)) hints
        | RelH (id, hints) -> List.filter_map (result (Relation id.it)) hints
        | DecH (id, hints) ->
            List.filter_map (result (Definition id.it))
              (if builtin ~implemented source id.it
               then List.filter (fun (h : Il.Ast.hint) -> h.hintid.it <> "maude_kind") hints
               else hints)
        | RuleH (relation, rule, hints) -> List.filter_map (result (Rule (relation.it, rule.it))) hints
        | GramH _ -> [])
      source.hints
  in
  let fields =
    List.concat_map
      (fun (def : Il.Ast.def) ->
        match def.it with
        | TypD (id, _, insts) ->
            List.concat_map
              (fun (inst : Il.Ast.inst) ->
                match inst.it with
                | InstD (_, _, {it = StructT fields; _}) ->
                    List.concat_map
                      (fun (atom, _, hints) ->
                        List.filter_map (result (Field (id.it, Il.Print.string_of_atom atom))) hints)
                      fields
                | InstD _ -> [])
              insts
        | _ -> [])
      source.defs
  in
  List.sort_uniq compare (declared @ fields)

(* The analysis of the source without its decided hints. A decided hint
   written in the source that the analysis does not give is reported, and a
   hint of the same name on the same declaration is not added. *)
let analyze ~strict ?(builtins = []) ?(implemented = []) source =
  let written_rules =
    List.filter_map
      (fun (id, _, _) ->
        if has "maude_rule" (definition_hints source id.it) then
          Some {target = Definition id.it; hint = "maude_rule"; status = Proven; reason = "written in the source"}
        else None)
      (definitions source)
  in
  let results, notes =
    analyse ~strict ~builtins ~implemented ~written_rules
      (without_decided ~strict ~implemented source)
  in
  let written = written ~strict ~implemented source in
  (* Hints that exclude each other are of one kind. *)
  let name result =
    match fst (parse_hint result.hint) with
    | "maude_check" | "maude_compute" -> "maude_check/compute"
    | "maude_map" | "maude_array" -> "maude_map/array"
    | name -> name
  in
  let same_kind a b = a.target = b.target && name a = name b in
  let conflicts result =
    List.exists (fun w -> same_kind w result && w.hint <> result.hint) written
  in
  let checks =
    List.filter_map
      (fun w ->
        if List.exists (fun r -> r.target = w.target && r.hint = w.hint) results then None
        else
          Some
            (target_string w.target ^ ": the source has hint(" ^ w.hint ^ "), the analysis gives "
             ^ (match List.find_opt (same_kind w) results with
                | Some r -> "hint(" ^ r.hint ^ ")"
                | None -> "none")))
      written
  in
  List.filter (fun r -> not (conflicts r)) results, notes @ checks

(* A hint the source already has, with the same arguments. *)
let present source result =
  let name, args = parse_hint result.hint in
  let hints =
    match result.target with
    | Syntax t -> type_hints source t
    | Relation r -> relation_hints source r
    | Definition d -> definition_hints source d
    | Field (record, field) -> field_hints source record field
    | Rule (relation, rule) -> rule_hints source relation rule
  in
  List.exists
    (fun (hint : Il.Ast.hint) -> hint.hintid.it = name && texts name [hint] = args)
    hints

(* The position just after the last non-blank character before pos. *)
let rec back lines (pos : pos) =
  let line = lines.(pos.line - 1) in
  if pos.column > 0 && (line.[pos.column - 1] = ' ' || line.[pos.column - 1] = '\t') then
    back lines {pos with column = pos.column - 1}
  else if pos.column = 0 && pos.line > 1 then
    back lines {pos with line = pos.line - 1; column = String.length lines.(pos.line - 2)}
  else pos

(* The position of the `=` that precedes pos. *)
let rec equals lines (pos : pos) =
  let line = lines.(pos.line - 1) in
  match String.rindex_from_opt line (min (pos.column - 1) (String.length line - 1)) '=' with
  | Some column when pos.column > 0 -> Some {pos with column}
  | _ when pos.line > 1 ->
      equals lines {pos with line = pos.line - 1; column = String.length lines.(pos.line - 2)}
  | _ -> None

(* Where the hints of target go in file, if it is declared there. *)
let position file lines target =
  Frontend.Parse.parse_file file
  |> List.find_map (fun (def : El.Ast.def) ->
       match def.it, target with
       | TypD (id, _, _, {it = StrT (_, _, fields, _); _}, _), Field (record, field)
         when id.it = record ->
           List.find_map
             (function
               | El.Ast.Elem (atom, ((typ : El.Ast.typ), prems), _)
                 when El.Print.string_of_atom atom = field ->
                   let ends =
                     List.filter_map
                       (function El.Ast.Elem (prem : El.Ast.prem) -> Some prem.at.right | Nl -> None)
                       prems
                   in
                   Some (List.fold_left max typ.at.right ends)
               | _ -> None)
             fields
       | (FamD (id, _, _) | HintD {it = TypH (id, {it = ""; _}, _); _}), Syntax t when id.it = t ->
           Some (back lines def.at.right)
       | TypD (id, {it = ""; _}, _, typ, _), Syntax t when id.it = t ->
           Option.map (back lines) (equals lines typ.at.left)
       | RelD (id, _, _, _), Relation r when id.it = r -> Some (back lines def.at.right)
       | DecD (id, _, _, _), Definition d when id.it = d -> Some (back lines def.at.right)
       | RuleD (id, _, rule, _, _, _), Rule (r, n) when id.it = r && rule.it = n ->
           Some (back lines def.at.right)
       | _ -> None)

let insert_at lines insertions =
  (* Later positions first, so earlier ones stay valid. *)
  List.sort (fun ((p : pos), _) ((q : pos), _) -> compare (q.line, q.column) (p.line, p.column))
    insertions
  |> List.iter (fun ((pos : pos), text) ->
       let line = lines.(pos.line - 1) in
       let column = min pos.column (String.length line) in
       lines.(pos.line - 1) <-
         String.sub line 0 column ^ text ^ String.sub line column (String.length line - column));
  lines

let read_lines file = In_channel.with_open_bin file In_channel.input_all |> String.split_on_char '\n'

let write_file path contents =
  Out_channel.with_open_bin path (fun channel -> output_string channel contents)

(* Writes the files to dir and returns the results that were added. *)
let annotate files dir results =
  let source = Source.load files in
  let added = List.filter (fun result -> not (present source result)) results in
  let targets =
    List.fold_left
      (fun targets result -> if List.mem result.target targets then targets else targets @ [result.target])
      [] added
  in
  let text target =
    added
    |> List.filter_map (fun result ->
         if result.target <> target then None
         else
           match target with
           (* A rule hint on its own line after the premises, as written in the source. *)
           | Rule _ -> Some ("\n  hint(" ^ result.hint ^ ")")
           | Syntax _ | Relation _ | Definition _ | Field _ -> Some (" hint(" ^ result.hint ^ ")"))
    |> String.concat ""
  in
  let placed = ref [] in
  let file_lines =
    List.map
      (fun file ->
        let lines = Array.of_list (read_lines file) in
        let insertions =
          List.filter_map
            (fun target ->
              if List.mem target !placed then None
              else
                position file lines target
                |> Option.map (fun pos -> placed := target :: !placed; pos, text target))
            targets
        in
        file, insert_at lines insertions)
      files
  in
  List.iter
    (fun target ->
      if not (List.mem target !placed) then
        failwith ("spec2maude analyze: no declaration of " ^ target_string target))
    targets;
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  List.iter
    (fun (file, lines) ->
      write_file (Filename.concat dir (Filename.basename file))
        (String.concat "\n" (Array.to_list lines)))
    file_lines;
  added

let report results notes =
  List.iter
    (fun result ->
      Printf.printf "%-8s %s hint(%s)\n         %s\n"
        (match result.status with Proven -> "proven" | Assumed -> "ASSUMED" | Choice -> "choice")
        (target_string result.target) result.hint result.reason)
    results;
  List.iter (fun note -> Printf.printf "note     %s\n" note) notes;
  let chosen = List.filter (fun result -> result.status = Choice) results in
  if chosen <> [] then
    Printf.printf
      "\nchoice: %d hint(s) choose how to translate, for speed, not what (see above).\n"
      (List.length chosen);
  let assumed = List.filter (fun result -> result.status = Assumed) results in
  if assumed <> [] then
    Printf.printf
      "\nASSUMED: %d hint(s) rest on a fact the analysis could not prove (see above); \
       --strict leaves them out.\n"
      (List.length assumed)
