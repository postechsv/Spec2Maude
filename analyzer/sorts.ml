(* maude_sort and maude_subsort.

   Sorted types: the element types of the sequences that execution relations
   rewrite, take, or produce (a component t* of an execution relation's type,
   aliases expanded), and the types the source already marks. Each gets
   maude_sort, so its sequences are typed lists matched by sort.

   Only variant types get a sort. Subsort: each sorted type t gets
   maude_subsort "u" for the least other sorted type u that includes t case
   by case (same_case_inclusion): every value of t is a value of u, and each
   shared constructor has the same payload and premises in both.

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

(* The cases of a variant type, through aliases; None for any other type
   (a number alias or a record has values that are not terms of its own
   constructors, so it gets no sort). *)
let cases source name =
  match Il.Eval.reduce_typdef source.env (var name) with
  | Ok {it = VariantT cases; _} -> Some cases
  | _ | exception _ -> None

(* Same-case inclusion (techrep, Sorts): every case of t is a case of u
   with the same payload type and the same premises, compared after naming
   the payload's binders by position. A constructor has one result sort for
   all its owners, so a larger payload in u would give u's values t's sort. *)
let same_case_inclusion source t u =
  match cases source t, cases source u with
  | Some ct, Some cu ->
      List.for_all
        (fun (m, (typ, _, prems), _) ->
          List.exists
            (fun (m', (typ', _, prems'), _) ->
              Xl.Mixop.eq m m'
              &&
              match typ.it, typ'.it with
              | TupT fields, TupT fields' when List.length fields = List.length fields' ->
                  let s =
                    List.fold_left2
                      (fun s ((x : id), (t : typ)) ((x' : id), _) ->
                        if x.it = x'.it then s else Il.Subst.add_varid s x (VarE x' $$ x'.at % t))
                      Il.Subst.empty fields fields'
                  in
                  List.for_all2 (fun (_, a) (_, b) -> Il.Eq.eq_typ (Il.Subst.subst_typ s a) b) fields fields'
                  && Il.Eq.eq_list Il.Eq.eq_prem (Il.Subst.subst_prems s prems) prems'
              | _ -> Il.Eq.eq_typ typ typ' && Il.Eq.eq_list Il.Eq.eq_prem prems prems')
            cu)
        ct
  | _ -> false

let analyze source =
  let sub t u = t <> u && same_case_inclusion source t u in
  let least sorted t =
    let supers = List.filter (sub t) sorted in
    List.filter (fun u -> not (List.exists (fun v -> v <> u && sub v u) supers)) supers
  in
  let origins = List.filter (fun (name, _) -> cases source name <> None) (seeds source @ marked source) in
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
