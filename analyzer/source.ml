(* The SpecTec facts that the hint analysis reads: the elaborated IL script,
   its declarations by name, the hints already written, and relation markers.
   Nothing here depends on the translator. *)

open Util.Source
open Il.Ast

type t =
  { script : script
  ; defs : def list  (* recursive groups flattened, in source order *)
  ; env : Il.Env.t
  ; hints : hintdef list
  }

let rec flatten def =
  match def.it with
  | RecD defs -> List.concat_map flatten defs
  | TypD _ | RelD _ | DecD _ | GramD _ | HintD _ -> [def]

let load files =
  let script =
    files |> List.concat_map Frontend.Parse.parse_file |> Frontend.Elab.elab |> fst
  in
  let defs = List.concat_map flatten script in
  { script
  ; defs
  ; env = Il.Env.env_of_script script
  ; hints =
      List.filter_map
        (fun def -> match def.it with HintD hint -> Some hint | _ -> None)
        defs
  }

let reduce source typ =
  match Il.Eval.reduce_typ source.env typ with Ok typ | Error typ -> typ

let type_insts source name =
  List.find_map
    (fun def ->
      match def.it with
      | TypD (id, _, insts) when id.it = name -> Some insts
      | _ -> None)
    source.defs

let relations source =
  List.filter_map
    (fun def ->
      match def.it with
      | RelD (id, _, mixop, typ, rules) -> Some (id, mixop, typ, rules)
      | _ -> None)
    source.defs

let definitions source =
  List.filter_map
    (fun def ->
      match def.it with
      | DecD (id, _, typ, clauses) -> Some (id, typ, clauses)
      | _ -> None)
    source.defs

(* Hints written in the source, by the declaration they belong to. *)

let type_hints source name =
  List.concat_map
    (fun hint -> match hint.it with TypH (id, hints) when id.it = name -> hints | _ -> [])
    source.hints

let relation_hints source name =
  List.concat_map
    (fun hint -> match hint.it with RelH (id, hints) when id.it = name -> hints | _ -> [])
    source.hints

let definition_hints source name =
  List.concat_map
    (fun hint -> match hint.it with DecH (id, hints) when id.it = name -> hints | _ -> [])
    source.hints

let rule_hints source relation rule =
  List.concat_map
    (fun hint ->
      match hint.it with
      | RuleH (id, rule_id, hints) when id.it = relation && rule_id.it = rule -> hints
      | _ -> [])
    source.hints

let has name hints = List.exists (fun hint -> hint.hintid.it = name) hints

(* The string arguments of the hints named name: hint(name "a" "b"). *)
let texts name hints =
  hints
  |> List.filter (fun hint -> hint.hintid.it = name)
  |> List.concat_map (fun hint ->
       let text (exp : El.Ast.exp) =
         match exp.it with El.Ast.TextE text -> [text] | _ -> []
       in
       match hint.hintexp.it with
       | El.Ast.SeqE exps -> List.concat_map text exps
       | _ -> text hint.hintexp)

(* Relation markers. A marker in the mixop separates the arguments before it
   (the inputs) from those after it. *)

let marker_positions markers mixop =
  Xl.Mixop.flatten mixop
  |> List.mapi (fun index atoms ->
       atoms
       |> List.filter_map (fun atom ->
            if List.mem atom.it markers then
              Some (index + if Xl.Atom.is_sub atom then 1 else 0)
            else None))
  |> List.concat

(* An execution relation has ~> or ~>* in its mixop. *)
let is_execution mixop =
  marker_positions Xl.Atom.[SqArrow; SqArrowSub; SqArrowStar; SqArrowStarSub] mixop <> []

let execution_input_count mixop =
  match marker_positions Xl.Atom.[SqArrow; SqArrowStar] mixop with
  | [count] -> Some count
  | _ -> None

(* The number of inputs of a relation that can compute its outputs: the
   arguments before its one plain : or ~~ marker. *)
let compute_input_count mixop =
  match marker_positions Xl.Atom.[Approx; Colon] mixop with
  | [count] when count > 0 && count < Xl.Mixop.arity mixop -> Some count
  | _ -> None

(* The argument expressions of a relation head, one per hole. *)
let components mixop (exp : exp) =
  match Xl.Mixop.arity mixop, exp.it with
  | 0, _ -> []
  | 1, _ -> [exp]
  | _, TupE exps -> exps
  | _ -> [exp]

let component_types (typ : typ) =
  match typ.it with TupT typs -> List.map snd typs | _ -> [typ]

let rec take count = function
  | x :: xs when count > 0 -> x :: take (count - 1) xs
  | _ -> []

let rec drop count = function
  | _ :: xs when count > 0 -> drop (count - 1) xs
  | xs -> xs

module Names = Il.Free.Set

let free_vars exps =
  List.fold_left
    (fun names exp -> Names.union names Il.Free.(free_exp exp).varid)
    Names.empty exps

let region_string (at : region) =
  Printf.sprintf "%s:%d" (Filename.basename at.left.file) at.left.line

(* An analysis result: a hint for a declaration, with the reason. A Proven
   hint follows from the source; an Assumed one rests on a fact the analysis
   cannot establish, which the reason states. *)

type target =
  | Syntax of string
  | Relation of string
  | Definition of string
  | Field of string * string  (* record type, field atom *)
  | Rule of string * string   (* relation, rule *)

type status = Proven | Assumed

type result = {target : target; hint : string; status : status; reason : string}

let target_string = function
  | Syntax name -> "syntax " ^ name
  | Relation name -> "relation " ^ name
  | Definition name -> "def $" ^ name
  | Field (record, field) -> "syntax " ^ record ^ " field " ^ field
  | Rule (relation, rule) -> "rule " ^ relation ^ "/" ^ rule
