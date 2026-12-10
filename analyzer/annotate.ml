(* The analysis driver and its output: a copy of the SpecTec files with the
   hints added. A field hint is written after the field's type, since SpecTec
   has no standalone declaration for one; the others are standalone hint
   declarations in one added file, read after the source files. *)

open Util.Source
open Source

let hints_file = "zz-analysis-hints.spectec"

let analyze ~strict source =
  let sorts, sort_notes = Sorts.analyze ~strict source in
  let relations, relation_notes = Relations.analyze ~strict source in
  let stored, stored_notes = Stored.analyze source in
  sorts @ relations @ stored, sort_notes @ relation_notes @ stored_notes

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
  in
  List.exists
    (fun (hint : Il.Ast.hint) -> hint.hintid.it = name && texts name [hint] = args)
    hints

(* Where a field hint goes: after the field's type (and premises) in the
   EL source, as a 1-based line and 0-based column. *)
let field_position file record field =
  Frontend.Parse.parse_file file
  |> List.find_map (fun (def : El.Ast.def) ->
       match def.it with
       | TypD (id, _, _, {it = StrT (_, _, fields, _); _}, _) when id.it = record ->
           List.find_map
             (function
               | El.Ast.Elem (atom, ((typ : El.Ast.typ), prems), _)
                 when El.Print.string_of_atom atom = field ->
                   let ends =
                     typ.at.right
                     :: List.filter_map
                          (function El.Ast.Elem (prem : El.Ast.prem) -> Some prem.at.right | Nl -> None)
                          prems
                   in
                   Some (List.fold_left max typ.at.right ends)
               | _ -> None)
             fields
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

let declaration = function
  | Syntax t -> "syntax " ^ t
  | Relation r -> "relation " ^ r
  | Definition d -> "def $" ^ d
  | Field _ -> assert false

(* Writes the files to dir and returns the results that were added. *)
let annotate files dir results =
  let added = List.filter (fun result -> not (present (Source.load files) result)) results in
  let fields, others =
    List.partition (fun result -> match result.target with Field _ -> true | _ -> false) added
  in
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  List.iter
    (fun file ->
      let insertions =
        List.filter_map
          (fun result ->
            match result.target with
            | Field (record, field) ->
                field_position file record field
                |> Option.map (fun pos -> pos, " hint(" ^ result.hint ^ ")")
            | _ -> None)
          fields
      in
      let lines = insert_at (Array.of_list (read_lines file)) insertions in
      write_file (Filename.concat dir (Filename.basename file))
        (String.concat "\n" (Array.to_list lines)))
    files;
  let targets =
    List.fold_left
      (fun targets result -> if List.mem result.target targets then targets else targets @ [result.target])
      [] others
  in
  let lines =
    List.map
      (fun target ->
        declaration target ^ " "
        ^ String.concat " "
            (List.filter_map
               (fun result -> if result.target = target then Some ("hint(" ^ result.hint ^ ")") else None)
               others))
      targets
  in
  write_file (Filename.concat dir hints_file)
    (";; Hints added by spec2maude analyze; field hints are in the files.\n\n"
     ^ String.concat "\n" lines ^ "\n");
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
