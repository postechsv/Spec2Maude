(* The hint analysis tool (static_analysis/docs/STATIC_ANALYSIS_PLAN.md).

   main list [--all] SPECTEC...
     One line per hint the analysis infers (every hint with --all): kind,
     target, hint, argument, source location, separated by tabs.
   main annotate --add LIST -o DIR SPECTEC...
     Copy the SpecTec files to DIR with the hints of LIST (lines as list prints
     them): field hints inserted after the field's type, the others as
     standalone declarations in DIR/zz-static-analysis-hints.spectec.
   main infer SPECTEC...
     The hints the analysis infers, as list prints them plus a reason
     column; diagnostics on stderr. So far: maude_rule (P1), maude_kind and
     maude_disjoint (P2).
   main compare EXPECTED ACTUAL
     Compare two lists by kind, target, hint, and argument. *)

open Static_analysis

let die message =
  prerr_endline ("static_analysis: " ^ message);
  exit 2

let usage =
  "usage: main list [--all] SPECTEC...\n\
  \       main annotate --add LIST -o DIR SPECTEC...\n\
  \       main infer SPECTEC...\n\
  \       main compare EXPECTED ACTUAL"

let load_script files =
  files |> List.concat_map Frontend.Parse.parse_file |> Frontend.Elab.elab |> fst

let list all files =
  load_script files
  |> Hint_table.collect
  |> List.filter (fun (entry : Hint_table.entry) -> all || Hint_table.inferred entry.hint)
  |> List.iter (fun entry -> print_endline (Hint_table.to_line entry))

let infer files =
  let script = load_script files in
  let results = [Maude_rule.infer script; Maude_kind.infer script; Maude_disjoint.infer script] in
  let hints = List.concat_map fst results and diagnostics = List.concat_map snd results in
  List.iter (fun (entry, reason) -> print_endline (Hint_table.to_line entry ^ "\t" ^ reason)) hints;
  List.iter (fun message -> prerr_endline ("[static_analysis] " ^ message)) diagnostics

let read_lines file =
  In_channel.with_open_bin file In_channel.input_lines
  |> List.filter (fun line -> line <> "")

let read_entries file =
  read_lines file
  |> List.map (fun line ->
         match Hint_table.entry_of_line line with
         | Ok entry -> entry
         | Error message -> die (file ^ ": " ^ message))

let write_file path contents =
  Out_channel.with_open_bin path (fun channel -> output_string channel contents)

(* Insert texts into a file's lines; positions are 1-based lines and 0-based
   byte columns, as in source regions. Later positions are inserted first. *)
let insert_into lines (insertions : Hint_table.insertion list) =
  let lines = Array.of_list lines in
  insertions
  |> List.sort (fun (a : Hint_table.insertion) b -> compare (b.line, b.column) (a.line, a.column))
  |> List.iter (fun (i : Hint_table.insertion) ->
         let line = lines.(i.line - 1) in
         lines.(i.line - 1) <-
           String.sub line 0 i.column ^ i.text
           ^ String.sub line i.column (String.length line - i.column));
  Array.to_list lines

let annotate list_file dir files =
  let script = load_script files in
  let entries = read_entries list_file in
  let insertions =
    entries
    |> List.filter_map (fun (entry : Hint_table.entry) ->
           match entry.place with
           | Field _ ->
               (match Hint_table.insertion script entry with
                | Some insertion -> Some insertion
                | None -> die ("no such field: " ^ Hint_table.to_line entry))
           | Case _ -> die ("a hint on a variant case is not supported: " ^ Hint_table.to_line entry)
           | Typ _ | Rel _ | Dec _ | Gram _ | Rule _ -> None)
  in
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  List.iter
    (fun file ->
      let lines = In_channel.with_open_bin file In_channel.input_lines in
      let mine = List.filter (fun (i : Hint_table.insertion) -> i.file = file) insertions in
      let lines = insert_into lines mine in
      write_file (Filename.concat dir (Filename.basename file)) (String.concat "\n" lines ^ "\n"))
    files;
  let declarations = List.filter_map Hint_table.declaration entries in
  write_file
    (Filename.concat dir "zz-static-analysis-hints.spectec")
    (String.concat "\n" (";; Hints added by static_analysis" :: declarations) ^ "\n");
  Printf.eprintf "[static_analysis] %d field hints inserted, %d hint declarations, in %s\n"
    (List.length insertions) (List.length declarations) dir

(* The key of a line: its first four fields. *)
let read_keys file =
  read_lines file
  |> List.map (fun line ->
         match String.split_on_char '\t' line with
         | kind :: target :: hint :: argument :: _ -> kind, target, hint, argument
         | _ -> die (file ^ ": not a hint line: " ^ line))

(* Remove one occurrence of key from keys. *)
let rec remove key = function
  | [] -> None
  | key' :: rest when key' = key -> Some rest
  | key' :: rest -> Option.map (fun rest -> key' :: rest) (remove key rest)

let compare_lists expected_file actual_file =
  let expected = read_keys expected_file and actual = read_keys actual_file in
  let matched, missing, extra =
    List.fold_left
      (fun (matched, missing, actual) key ->
        match remove key actual with
        | Some actual -> key :: matched, missing, actual
        | None -> matched, key :: missing, actual)
      ([], [], actual) expected
  in
  let names =
    List.map (fun (_, _, hint, _) -> hint) (expected @ actual)
    |> List.sort_uniq String.compare
  in
  let count hint keys = List.length (List.filter (fun (_, _, h, _) -> h = hint) keys) in
  print_endline "hint\tmatched\tmissing\textra";
  List.iter
    (fun hint ->
      Printf.printf "%s\t%d\t%d\t%d\n" hint (count hint matched) (count hint missing)
        (count hint extra))
    names;
  let show label (kind, target, hint, argument) =
    Printf.printf "%s\t%s\t%s\t%s\t%s\n" label kind target hint argument
  in
  List.iter (show "missing") (List.rev missing);
  List.iter (show "extra") extra

let () =
  try
    match List.tl (Array.to_list Sys.argv) with
    | "list" :: "--all" :: (_ :: _ as files) -> list true files
    | "list" :: (_ :: _ as files) -> list false files
    | "annotate" :: "--add" :: list_file :: "-o" :: dir :: (_ :: _ as files) ->
        annotate list_file dir files
    | "infer" :: (_ :: _ as files) -> infer files
    | ["compare"; expected; actual] -> compare_lists expected actual
    | _ -> die usage
  with
  | Util.Error.Error (region, message) ->
      Util.Error.print_error region message;
      exit 1
  | Sys_error message -> die message
