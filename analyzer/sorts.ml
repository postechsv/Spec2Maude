(* maude_sort and maude_subsort.

   Sorted types: the element types of the sequences that execution relations
   rewrite, take, or produce (a component t* of an execution relation's type,
   aliases expanded), and the types the source already marks. Each gets
   maude_sort, so its sequences are typed lists matched by sort.

   Subsort: each sorted type t gets maude_subsort "u" for the least other
   sorted type u with t <: u in the IL subtype relation (Il.Eval.sub_typ):
   exact, every value of t is a value of u.

   A sorted type may have several incomparable least supersorts; it then
   gets one maude_subsort for each. Two incomparable sorted types that share
   values (CONST is both val and instr) get their intersection sort from the
   translator (Hintd.add_meets), so no edge has to be assumed. *)

open Util.Source
open Il.Ast
open Source

let var name = VarT (name $ no_region, []) $ no_region

let seeds source =
  relations source
  |> List.filter (fun (_, mixop, _, _) -> is_execution mixop)
  |> List.concat_map (fun (relation, _, typ, _) ->
       component_types typ
       |> List.filter_map (fun typ ->
            match (reduce source typ).it with
            | IterT ({it = VarT (element, []); _}, (List | List1 | ListN _)) ->
                Some (element.it, relation.it)
            | _ -> None))

let marked source =
  source.defs
  |> List.filter_map (fun def ->
       match def.it with
       | TypD (id, _, _) when has "maude_sort" (type_hints source id.it) ->
           Some (id.it, "")
       | _ -> None)

let analyze source =
  let sub t u = t <> u && Il.Eval.sub_typ source.env (var t) (var u) in
  let least sorted t =
    let supers = List.filter (sub t) sorted in
    List.filter (fun u -> not (List.exists (fun v -> v <> u && sub v u) supers)) supers
  in
  let origins = seeds source @ marked source in
  let names =
    List.fold_left (fun names (name, _) -> if List.mem name names then names else names @ [name])
      [] origins
  in
  let sort_hint name =
    let reason =
      match List.assoc name origins with
      | "" -> "marked maude_sort in the source"
      | relation -> "element type of a sequence of execution relation " ^ relation
    in
    {target = Syntax name; hint = "maude_sort"; status = Proven; reason}
  in
  let subsort_hints name =
    least names name
    |> List.map (fun parent ->
         {target = Syntax name; hint = Printf.sprintf "maude_subsort %S" parent;
          status = Proven; reason = name ^ " <: " ^ parent ^ " in the IL subtype relation"})
  in
  List.concat_map (fun name -> sort_hint name :: subsort_hints name) names
