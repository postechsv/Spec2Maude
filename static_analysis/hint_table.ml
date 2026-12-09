(* The hints of an elaborated IL script, each with the place it is attached
   to. A hint written on a declaration is elaborated into a HintD; a hint on a
   record field or variant case stays in that field or case.

   Used to measure the hint analysis: list the hints a script carries, read
   such a list back, and write listed hints into SpecTec source. *)

open Il.Ast
open Util.Source

type place =
  | Typ of string
  | Rel of string
  | Dec of string
  | Gram of string
  | Rule of string * string             (* relation, rule name *)
  | Field of string * int * string      (* type, instance index, field atom *)
  | Case of string * int * string       (* type, instance index, case mixop *)

type entry = {place : place; hint : hint}

(* The hints the analysis infers (static_analysis/docs/STATIC_ANALYSIS_PLAN.md §1). *)
let inferred_names =
  [ "maude_kind"; "maude_rule"; "maude_disjoint"; "maude_compute"
  ; "maude_check"; "maude_subsume"; "identifyFocus"; "maude_sort"
  ; "maude_subsort"; "maude_array"; "maude_map" ]

let inferred hint = List.mem hint.hintid.it inferred_names


(* Printing: one tab-separated line per hint. *)

let place_kind = function
  | Typ _ -> "syntax"
  | Rel _ -> "relation"
  | Dec _ -> "def"
  | Gram _ -> "grammar"
  | Rule _ -> "rule"
  | Field _ -> "field"
  | Case _ -> "case"

let instance_suffix index = if index = 0 then "" else "#" ^ string_of_int index

let place_target = function
  | Typ x | Rel x | Gram x -> x
  | Dec x -> "$" ^ x
  | Rule (relation, "") -> relation
  | Rule (relation, rule) -> relation ^ "/" ^ rule
  | Field (typ, index, atom) | Case (typ, index, atom) ->
      typ ^ instance_suffix index ^ "." ^ atom

let argument hint =
  match hint.hintexp.it with
  | El.Ast.SeqE [] -> ""
  | _ -> El.Print.string_of_exp hint.hintexp

let to_line entry =
  String.concat "\t"
    [ place_kind entry.place
    ; place_target entry.place
    ; entry.hint.hintid.it
    ; argument entry.hint
    ; string_of_region entry.hint.hintid.at ]


(* Reading a line back. An argument is empty or one string, as the
   arguments of the inferred hints are. *)

let place_of kind target =
  let split_at char text =
    match String.index_opt text char with
    | Some i -> Some (String.sub text 0 i, String.sub text (i + 1) (String.length text - i - 1))
    | None -> None
  in
  let instance typ =
    match split_at '#' typ with
    | Some (typ, index) -> typ, int_of_string index
    | None -> typ, 0
  in
  match kind, split_at '.' target with
  | "syntax", _ -> Some (Typ target)
  | "relation", _ -> Some (Rel target)
  | "grammar", _ -> Some (Gram target)
  | "def", _ when String.starts_with ~prefix:"$" target ->
      Some (Dec (String.sub target 1 (String.length target - 1)))
  | "rule", _ ->
      Some (match split_at '/' target with
        | Some (relation, rule) -> Rule (relation, rule)
        | None -> Rule (target, ""))
  | "field", Some (typ, atom) -> let typ, index = instance typ in Some (Field (typ, index, atom))
  | "case", Some (typ, mixop) -> let typ, index = instance typ in Some (Case (typ, index, mixop))
  | _ -> None

let entry_of_line line =
  match String.split_on_char '\t' line with
  | kind :: target :: name :: argument :: _ ->
      let hintexp =
        let n = String.length argument in
        if argument = "" then Some (El.Ast.SeqE [])
        else if n >= 2 && argument.[0] = '"' && argument.[n - 1] = '"'
                && not (String.contains (String.sub argument 1 (n - 2)) '"') then
          Some (El.Ast.TextE (String.sub argument 1 (n - 2)))
        else None
      in
      (match place_of kind target, hintexp with
       | Some place, Some hintexp ->
           Ok {place; hint = {hintid = name $ no_region; hintexp = hintexp $ no_region}}
       | None, _ -> Error ("unknown place: " ^ kind ^ " " ^ target)
       | _, None -> Error ("unsupported hint argument: " ^ argument))
  | _ -> Error ("not a hint line: " ^ line)


(* Collecting *)

let hintdef_hints hintdef =
  match hintdef.it with
  | TypH (_, hints) | RelH (_, hints) | DecH (_, hints) | GramH (_, hints)
  | RuleH (_, _, hints) -> hints

let hintdef_place hintdef =
  match hintdef.it with
  | TypH (id, _) -> Typ id.it
  | RelH (id, _) -> Rel id.it
  | DecH (id, _) -> Dec id.it
  | GramH (id, _) -> Gram id.it
  | RuleH (relation, rule, _) -> Rule (relation.it, rule.it)

let inst_entries typ index inst =
  let InstD (_, _, deftyp) = inst.it in
  let entries place hints = List.map (fun hint -> {place; hint}) hints in
  match deftyp.it with
  | AliasT _ -> []
  | StructT fields ->
      List.concat_map
        (fun (atom, _, hints) ->
          entries (Field (typ, index, Il.Print.string_of_atom atom)) hints)
        fields
  | VariantT cases ->
      List.concat_map
        (fun (mixop, _, hints) ->
          entries (Case (typ, index, Il.Print.string_of_mixop mixop)) hints)
        cases

let rec def_entries def =
  match def.it with
  | HintD hintdef ->
      let place = hintdef_place hintdef in
      List.map (fun hint -> {place; hint}) (hintdef_hints hintdef)
  | TypD (id, _, insts) -> List.concat (List.mapi (inst_entries id.it) insts)
  | RecD defs -> List.concat_map def_entries defs
  | RelD _ | DecD _ | GramD _ -> []

let collect script = List.concat_map def_entries script


(* Writing hints into SpecTec source. A hint on a declaration or rule is
   written as a standalone hint declaration. A hint on a record field is
   inserted after that field's type, since a standalone declaration cannot
   carry it: elaboration drops the hints of `syntax t ATOM hint(..)`
   (spectec/lib/frontend/elab.ml, AtomH). *)

let hint_text hint =
  let argument = argument hint in
  "hint(" ^ hint.hintid.it ^ (if argument = "" then "" else " " ^ argument) ^ ")"

(* The standalone declaration of a hint not on a field or case. *)
let declaration entry =
  let hint = hint_text entry.hint in
  match entry.place with
  | Typ x -> Some ("syntax " ^ x ^ " " ^ hint)
  | Rel x -> Some ("relation " ^ x ^ " " ^ hint)
  | Dec x -> Some ("def $" ^ x ^ " " ^ hint)
  | Gram x -> Some ("grammar " ^ x ^ " " ^ hint)
  | Rule _ as place -> Some ("rule " ^ place_target place ^ " " ^ hint)
  | Field _ | Case _ -> None

(* The source region of the type of a record field. *)
let field_type_region script typ index atom =
  let in_inst inst =
    let InstD (_, _, deftyp) = inst.it in
    match deftyp.it with
    | StructT fields ->
        List.find_map
          (fun (atom', (t, _, _), _) ->
            if Il.Print.string_of_atom atom' = atom then Some t.at else None)
          fields
    | AliasT _ | VariantT _ -> None
  in
  let rec in_def def =
    match def.it with
    | TypD (id, _, insts) when id.it = typ ->
        Option.bind (List.nth_opt insts index) in_inst
    | RecD defs -> List.find_map in_def defs
    | TypD _ | RelD _ | DecD _ | GramD _ | HintD _ -> None
  in
  List.find_map in_def script

(* Where to insert a field hint: the end of the field's type. *)
type insertion = {file : string; line : int; column : int; text : string}

let insertion script entry =
  match entry.place with
  | Field (typ, index, atom) ->
      Option.map
        (fun region ->
          { file = region.right.file; line = region.right.line
          ; column = region.right.column; text = " " ^ hint_text entry.hint })
        (field_type_region script typ index atom)
  | Typ _ | Rel _ | Dec _ | Gram _ | Rule _ | Case _ -> None
