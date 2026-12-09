(* The representation of the record fields that wasm2maude builds, as the
   translated semantics stores them: a field with SpecTec hint(maude_map) is
   sized-map(size, map), with hint(maude_array) sized-array(size, array), and
   any other field is its value (translator/hintd.ml, translator/term.ml). The
   hints are read from the SpecTec source of the selected version
   (Wasm_version.spectec_source), which must be the source of the loaded
   semantics. *)
module H = Spec2maude_translate.Hintd
module M = Maude_term

type value =
  | Value of M.t  (* the field's value; a sequence term for a sequence field *)
  | Zeros of M.t  (* 0^count, count zero bytes *)

let spectec_files dir =
  if not (Sys.file_exists dir) then
    failwith ("wasm2maude: cannot find the SpecTec source " ^ dir);
  Sys.readdir dir
  |> Array.to_list
  |> List.filter (fun name -> Filename.check_suffix name ".spectec")
  |> List.sort String.compare
  |> List.map (Filename.concat dir)

let tables = Hashtbl.create 3

let stored_fields () =
  let version = !Wasm_version.current in
  match Hashtbl.find_opt tables version with
  | Some fields -> fields
  | None ->
      let fields =
        H.stored_fields_of_files (spectec_files (Wasm_version.spectec_source version))
      in
      Hashtbl.add tables version fields;
      fields

(* The field's value as the translator stores a source value into it
   (Term.translate_stored_value): 0^n is the empty array of size n, another
   sequence is converted. A byte 0 is #_ 0 (Encode.terminal). *)
let rec field record name value =
  match List.assoc_opt (record, name) (stored_fields ()), value with
  | Some H.Array, Zeros count -> M.app "sized-array" [count; M.atom "empty"]
  | _, Zeros count ->
      field record name (Value (M.app "repeatSeq" [count; M.app "#_" [M.atom "0"]]))
  | None, Value value -> value
  | Some H.Map, Value value -> M.app "map-of" [value]
  | Some H.Array, Value value -> M.app "array-of" [value]
