(* maude_sort and maude_subsort.

   Sorted types: the element types of the sequences that execution relations
   rewrite, take, or produce (a component t* of an execution relation's type,
   aliases expanded), and the types the source already marks. Each gets
   maude_sort, so its sequences are typed lists matched by sort.

   Subsort: each sorted type t gets maude_subsort "u" for the least other
   sorted type u with t <: u in the IL subtype relation (Il.Eval.sub_typ):
   exact, every value of t is a value of u.

   The typed lists must form one subsort chain (their shared empty list needs
   a least sort). If two sorted types are incomparable, the edge t < u that
   leaves out the fewest constructors of t is used and reported as Assumed,
   with the constructors of t that u lacks. In strict mode such a type is not
   sorted instead. *)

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

let constructors source name =
  type_insts source name
  |> Option.value ~default:[]
  |> List.concat_map (fun inst ->
       match inst.it with
       | InstD (_, _, {it = VariantT cases; _}) ->
           List.map (fun (mixop, _, _) -> mixop) cases
       | InstD _ -> [])

(* The constructors of t that u does not have. *)
let missing source t u =
  let theirs = constructors source u in
  constructors source t
  |> List.filter (fun mixop -> not (List.exists (Xl.Mixop.eq mixop) theirs))
  |> List.map Il.Print.string_of_mixop

let analyze ~strict source =
  let sub t u = t <> u && Il.Eval.sub_typ source.env (var t) (var u) in
  let rec solve sorted =
    let least t =
      let supers = List.filter (sub t) sorted in
      List.filter (fun u -> not (List.exists (fun v -> v <> u && sub v u) supers)) supers
    in
    let edges =
      List.filter_map
        (fun t ->
          match least t with
          | [u] -> Some (t, (u, None))
          | _ -> None)
        sorted
    in
    let rec below edges t u =
      t = u
      || match List.assoc_opt t edges with
         | Some (parent, _) -> below edges parent u
         | None -> false
    in
    (* Repair incomparable pairs, one edge at a time. *)
    let rec repair edges budget =
      let incomparable =
        List.find_map
          (fun t ->
            List.find_map
              (fun u ->
                if t < u && not (below edges t u || below edges u t) then Some (t, u)
                else None)
              sorted)
          sorted
      in
      match incomparable with
      | None -> edges
      | Some _ when budget = 0 -> edges
      | Some (t, u) ->
          let t_u = missing source t u and u_t = missing source u t in
          let t, u, lacking =
            if List.length t_u <= List.length u_t then t, u, t_u else u, t, u_t
          in
          repair ((t, (u, Some lacking)) :: List.remove_assoc t edges) (budget - 1)
    in
    let edges = repair edges (List.length sorted * List.length sorted) in
    let assumed = List.filter_map (fun (t, (_, lacking)) -> Option.map (fun _ -> t) lacking) edges in
    if strict && assumed <> [] then
      solve (List.filter (fun t -> not (List.mem t assumed)) sorted)
    else sorted, edges
  in
  let origins = seeds source @ marked source in
  let names =
    List.fold_left (fun names (name, _) -> if List.mem name names then names else names @ [name])
      [] origins
  in
  let sorted, edges = solve names in
  let dropped = List.filter (fun name -> not (List.mem name sorted)) names in
  let sort_hint name =
    let reason =
      match List.assoc name origins with
      | "" -> "marked maude_sort in the source"
      | relation -> "element type of a sequence of execution relation " ^ relation
    in
    {target = Syntax name; hint = "maude_sort"; status = Proven; reason}
  in
  let subsort_hint name =
    List.assoc_opt name edges
    |> Option.map (fun (parent, lacking) ->
         let hint = Printf.sprintf "maude_subsort %S" parent in
         match lacking with
         | None ->
             {target = Syntax name; hint; status = Proven;
              reason = name ^ " <: " ^ parent ^ " in the IL subtype relation"}
         | Some lacking ->
             {target = Syntax name; hint; status = Assumed;
              reason =
                name ^ " is not a subtype of " ^ parent ^ " (" ^ String.concat ", " lacking
                ^ " are " ^ name ^ " but not " ^ parent
                ^ "); typed lists need one subsort chain, and this edge leaves out the fewest constructors"})
  in
  let results =
    List.concat_map
      (fun name -> sort_hint name :: Option.to_list (subsort_hint name))
      sorted
  in
  let notes =
    List.map
      (fun name ->
        "strict: " ^ name ^ " is not sorted; its typed list would need an assumed subsort")
      dropped
  in
  results, notes
