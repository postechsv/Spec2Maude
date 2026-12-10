(* The analysis driver and its output: a copy of the SpecTec files with each
   added hint written in its declaration, as a person would write it: a field
   hint after the field's type, a syntax hint before its `=`, a relation or
   definition hint at the end of its header. A target declared several times
   gets its hints at its first declaration. *)

open Util.Source
open Source

let analyze ~strict source =
  let sorts = Sorts.analyze source in
  let relations, relation_notes = Relations.analyze ~strict source in
  let stored, stored_notes = Stored.analyze source in
  let focus, focus_notes = Focus.analyze source in
  let disjoint = Disjoint.analyze source in
  sorts @ relations @ stored @ focus @ disjoint, relation_notes @ stored_notes @ focus_notes

(* The name and string arguments of a hint text such as maude_subsort "u". *)
let parse_hint text =
  match String.index_opt text ' ' with
  | None -> text, []
  | Some i ->
      let args = String.sub text (i + 1) (String.length text - i - 1) in
      String.sub text 0 i,
      String.split_on_char '"' args |> List.filteri (fun k _ -> k mod 2 = 1)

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
        (match result.status with Proven -> "proven" | Assumed -> "ASSUMED")
        (target_string result.target) result.hint result.reason)
    results;
  List.iter (fun note -> Printf.printf "note     %s\n" note) notes;
  let assumed = List.filter (fun result -> result.status = Assumed) results in
  if assumed <> [] then
    Printf.printf
      "\nASSUMED: %d hint(s) rest on a fact the analysis could not prove (see above); \
       --strict leaves them out.\n"
      (List.length assumed)
