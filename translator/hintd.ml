(* Source hints that need whole-script analysis. Nothing here emits Maude
 * code; the results are read through Prescan.
 *
 * Part 1: sorts. hint(maude_sort) and hint(maude_subsort) decide the Maude
 *   sort of each type, its subsorts, and the representation of typed
 *   sequences. hint(maude_array) and
 *   hint(maude_map) on a record field store that sequence field as a size and
 *   a prelude ARRAY or MAP.
 * Part 2: hint(k_heatcool). The hinted rules are checked against the shapes
 *   that Heatcool supports. A rule whose hint names a group of sequence
 *   variables, hint(k_heatcool "l* x* r*"), is a sequence context and gets
 *   its focus patterns
 *   (TRANSLATION_MAP.md, section 2). *)

open Util.Source
open Il.Ast

(* Part 1: sorts *)

type maude_sort = string
type constructor = mixop

type sequence_representation =
  { sort : maude_sort
  ; empty : string
  ; concat : string
  ; occurs : string
  ; size : string
  ; repeat : string
  ; lift : string
  ; typed : bool
  }

type relation =
  { id : id
  ; params : param list
  ; mixop : mixop
  ; typ : typ
  ; rules : rule list
  }

type t =
  { type_env : Il.Env.t
  ; type_definitions : (string * inst list) list
  ; relations : relation list
  ; split_heads : id list
  ; context_hints : (id * id * hint list * hintdef) list
  ; origins : (maude_sort * region) list
  ; annotated : maude_sort list
  ; edges : (maude_sort * maude_sort) list
  ; owners : (constructor * maude_sort list) list
  ; lists : maude_sort list
  ; proper : (maude_sort * maude_sort) list
  ; results : (constructor * region) list
  ; dets : (constructor * region) list
  ; stored : stored_fields
  }

(* hint(maude_array) and hint(maude_map) fields: (record type, field) pairs
   with their representation, and the type environment that resolves a record
   type to its name. *)
and stored_fields =
  { stored_env : Il.Env.t
  ; fields : ((string * string) * stored) list
  }

and stored = Array | Map


(* Il.Eval reports a reduction that cannot continue as Error with the last
   term reached; that term is the reduced type, as before the result type. *)
let reduce_typ env typ =
  match Il.Eval.reduce_typ env typ with Ok typ | Error typ -> typ

let reduce_typdef env typ =
  match Il.Eval.reduce_typdef env typ with Ok deftyp | Error deftyp -> deftyp

let unsupported_sort at reason =
  Util.Error.error at "translation" ("Unsupported: maude sort hints " ^ reason)

let add_unique equal value values =
  if List.exists (equal value) values then values else values @ [value]

let add_assoc key values entries =
  let rec add = function
    | [] -> [key, values]
    | (key', values') :: entries when key = key' ->
        (key, values' @ values) :: entries
    | entry :: entries -> entry :: add entries
  in
  add entries

let hint_values name values =
  values |> List.filter (fun hint -> hint.hintid.it = name)

let require_flags name values =
  List.iter
    (fun hint ->
      match hint.hintexp.it with
      | El.Ast.SeqE [] -> ()
      | _ -> unsupported_sort hint.hintid.at (name ^ " must be a flag"))
    values

type source_index =
  { definitions : (string * inst list) list
  ; type_hints : (string * hint list) list
  ; relations : relation list
  ; split_heads : id list
  ; context_hints : (id * id * hint list * hintdef) list
  ; list_uses : string list
  }

let scan_source script =
  let definitions = ref [] in
  let type_hints = ref [] in
  let relations = ref [] in
  let context_hints = ref [] in
  let split_heads = ref [] in
  let list_uses = ref [] in
  let module Visitor = Il.Iter.Make (struct
    include Il.Iter.Skip

    let visit_def def =
      match def.it with
      | TypD (id, _, insts) ->
          definitions := add_assoc id.it insts !definitions
      | RelD (id, params, mixop, typ, rules) ->
          relations := {id; params; mixop; typ; rules} :: !relations
      | HintD {it = RelH (id, values); _} ->
          let flags = hint_values "split_head" values in
          require_flags "split_head" flags;
          List.iter (fun flag ->
            if List.exists (fun prev -> prev.it = id.it) !split_heads then
              unsupported_sort flag.hintid.at "duplicate split_head";
            split_heads := id :: !split_heads) flags
      | HintD ({it = TypH (id, values); _}) ->
          type_hints := add_assoc id.it values !type_hints
      | HintD ({it = RuleH (relation, rule, values); _} as hint) ->
          context_hints := (relation, rule, values, hint) :: !context_hints
      | DecD _ | GramD _ | RecD _ | HintD _ -> ()

    let visit_typ typ =
      match typ.it with
      | IterT ({it = VarT (id, _); _}, (List | List1 | ListN _)) ->
          list_uses := add_unique String.equal id.it !list_uses
      | VarT _ | BoolT | NumT _ | TextT | TupT _ | IterT _ -> ()
  end)
  in
  Visitor.list Visitor.def script;
  { definitions = !definitions
  ; type_hints = !type_hints
  ; relations = List.rev !relations
  ; split_heads = List.rev !split_heads
  ; context_hints = List.rev !context_hints
  ; list_uses = !list_uses
  }

let annotated_sorts_of hints =
  hints
  |> List.filter_map (fun (source, values) ->
       let markers = hint_values "maude_sort" values in
       require_flags "maude_sort" markers;
       match markers with
       | hint :: _ -> Some (source, hint.hintid.at)
       | [] -> None)

let explicit_edges hints annotated =
  hints
  |> List.concat_map (fun (source, values) ->
       hint_values "maude_subsort" values
       |> List.map (fun hint ->
            let target =
              match hint.hintexp.it with
              | El.Ast.TextE target -> target
              | _ -> unsupported_sort hint.hintid.at
                  "maude_subsort must name a syntax type"
            in
            if not (List.mem source annotated) then
              unsupported_sort hint.hintid.at
                "maude_subsort requires maude_sort on its source";
            if not (List.mem target annotated) then
              unsupported_sort hint.hintid.at
                "maude_subsort target must have maude_sort";
            source, target))

(* hint(maude_array) on a record field stores that sequence field as
   sized-array(size, array), where array entries equal to 0 are absent
   (prelude ARRAY with default 0). hint(maude_map) stores it as
   sized-map(size, map), with an entry for every index (prelude MAP). The
   record type must be monomorphic. *)
let stored_hints = ["maude_array", Array; "maude_map", Map]

let stored_field_of insts source (atom, (typ, _, _), hints) =
  match
    List.concat_map
      (fun (name, kind) ->
        List.map (fun hint -> name, kind, hint) (hint_values name hints))
      stored_hints
  with
  | [] -> None
  | (name, kind, hint) :: others ->
      if others <> [] then
        unsupported_sort hint.hintid.at
          "a field takes one of maude_array and maude_map";
      require_flags name [hint];
      let sequence =
        match typ.it with IterT (_, (List | List1 | ListN _)) -> true | _ -> false
      in
      let monomorphic =
        match insts with [{it = InstD ([], [], _); _}] -> true | _ -> false
      in
      if not (sequence && monomorphic) then
        unsupported_sort hint.hintid.at
          (name ^ " requires a sequence field of a monomorphic record type");
      Some ((source, Il.Print.string_of_atom atom), kind)

let stored_of type_env definitions type_hints =
  type_hints
  |> List.iter (fun (_, values) ->
       stored_hints
       |> List.iter (fun (name, _) ->
            match hint_values name values with
            | hint :: _ ->
                unsupported_sort hint.hintid.at
                  (name ^ " is a field hint: write it after the field type")
            | [] -> ()));
  { stored_env = type_env
  ; fields =
      definitions
      |> List.concat_map (fun (source, insts) ->
           insts
           |> List.concat_map (fun inst ->
                match inst.it with
                | InstD (_, _, {it = StructT fields; _}) ->
                    List.filter_map (stored_field_of insts source) fields
                | InstD _ -> []))
  }

(* Only the stored-field hints, for the pass before Prescan (Def.stored_script). *)
let scan_stored script =
  let source = scan_source script in
  stored_of (Il.Env.env_of_script script) source.definitions source.type_hints

(* The encoder needs both record layouts and execution request signatures. *)
let source_hints_of_files files =
  let script =
    files |> List.concat_map Frontend.Parse.parse_file |> Frontend.Elab.elab |> fst
  in
  let source = scan_source script in
  let stored = stored_of (Il.Env.env_of_script script) source.definitions source.type_hints in
  stored.fields, List.map (fun id -> id.it) source.split_heads

let stored_record_name stored typ =
  match (reduce_typ stored.stored_env typ).it with
  | VarT (id, []) -> Some id.it
  | _ -> None

(* The representation of field atom of the record type typ, if it is stored. *)
let stored_field stored typ atom =
  Option.bind (stored_record_name stored typ) (fun record ->
    List.assoc_opt (record, Il.Print.string_of_atom atom) stored.fields)

(* The record type typ has a maude_array field. *)
let array_record stored typ =
  match stored_record_name stored typ with
  | Some record ->
      List.exists (fun ((record', _), kind) -> record' = record && kind = Array)
        stored.fields
  | None -> false

let sort_origin origins sort =
  Option.value (List.assoc_opt sort origins) ~default:no_region

let subsort_edges_of hints annotated =
  let explicit = explicit_edges hints annotated in
  let roots =
    annotated
    |> List.filter (fun sort ->
         not (List.exists (fun (subsort, _) -> subsort = sort) explicit))
    |> List.map (fun sort -> sort, "SpectecTerminal")
  in
  explicit @ roots

let rec is_subsort edges seen source target =
  source = target
  ||
  (not (List.mem source seen)
   && List.exists
        (fun (subsort, supersort) ->
          subsort = source
          && is_subsort edges (source :: seen) supersort target)
        edges)

let validate_edges origins edges =
  List.iter
    (fun (subsort, supersort) ->
      if is_subsort edges [] supersort subsort then
        unsupported_sort (sort_origin origins subsort)
          "maude_subsort graph must be acyclic")
    edges

let order_sorts origins edges sorts =
  let rec order ordered = function
    | [] -> List.rev ordered
    | remaining ->
        let ready, blocked =
          List.partition
            (fun sort ->
              not
                (List.exists
                   (fun (subsort, supersort) ->
                     supersort = sort && List.mem subsort remaining)
                   edges))
            remaining
        in
        match ready with
        | [] ->
            let at =
              match remaining with
              | sort :: _ -> sort_origin origins sort
              | [] -> no_region
            in
            unsupported_sort at "maude_subsort graph must be acyclic"
        | _ -> order (List.rev_append ready ordered) blocked
  in
  order [] sorts


let rec constructors_of_name definitions seen name =
  if List.mem name seen then []
  else
    match List.assoc_opt name definitions with
    | None -> []
    | Some insts ->
        insts
        |> List.concat_map (constructors_of_inst definitions (name :: seen))
        |> List.fold_left
             (fun constructors constructor ->
               add_unique Il.Eq.eq_mixop constructor constructors)
             []

and constructors_of_inst definitions seen inst =
  match inst.it with
  | InstD (_, _, {it = AliasT typ; _}) ->
      constructors_of_transparent_typ definitions seen typ
  | InstD (_, _, {it = StructT _; _}) -> []
  | InstD (_, _, {it = VariantT cases; _}) ->
      List.concat_map
        (fun (mixop, (typ, _, _), _) ->
          if Mixop.is_hole_only mixop then
            constructors_of_transparent_typ definitions seen typ
          else [mixop])
        cases

and constructors_of_transparent_typ definitions seen typ =
  match typ.it with
  | VarT (id, _) -> constructors_of_name definitions seen id.it
  | TupT [(_, typ)] -> constructors_of_transparent_typ definitions seen typ
  | IterT (typ, _) -> constructors_of_transparent_typ definitions seen typ
  | BoolT | NumT _ | TextT | TupT _ -> []

let constructor_owners_of definitions annotated =
  List.fold_left
    (fun owners owner ->
      constructors_of_name definitions [] owner
      |> List.fold_left
           (fun owners constructor ->
             let rec add = function
               | [] -> [constructor, [owner]]
               | (constructor', owners') :: entries
                 when Il.Eq.eq_mixop constructor constructor' ->
                   (constructor', add_unique String.equal owner owners') :: entries
               | entry :: entries -> entry :: add entries
             in
             add owners)
           owners)
    [] annotated

let typed_list_sorts_of list_uses annotated edges =
  let lists = List.filter (fun sort -> List.mem sort annotated) list_uses in
  let rec close lists =
    let supersorts =
      edges
      |> List.filter_map (fun (source, target) ->
           if List.mem source lists && List.mem target annotated
           then Some target else None)
    in
    let lists' =
      List.fold_left
        (fun lists sort -> add_unique String.equal sort lists)
        lists supersorts
    in
    if List.length lists = List.length lists' then lists else close lists'
  in
  let closed = close lists in
  List.filter (fun sort -> List.mem sort closed) annotated

let primitive_sort typ =
  match typ.it with
  | NumT `NatT -> "Nat"
  | NumT `IntT -> "Int"
  | IterT _ -> "SpectecTerminals"
  | VarT _ | BoolT | NumT (`RatT | `RealT) | TextT | TupT _ ->
      "SpectecTerminal"

let common_sort = function
  | sort :: sorts when List.for_all (String.equal sort) sorts -> sort
  | [] | _ -> "SpectecTerminal"

let list_sort sort =
  String.capitalize_ascii sort ^ "List"

(* The name of the intersection sort of marked sorts (see add_meets). *)
let meet_name components = String.concat "&" (List.sort_uniq String.compare components)
let components sort = String.split_on_char '&' sort

let constructor_result_sort metadata constructor =
  let owners =
    metadata.owners
    |> List.find_opt (fun (constructor', _) ->
         Il.Eq.eq_mixop constructor constructor')
    |> Option.map snd
    |> Option.value ~default:[]
  in
  let fail reason =
    let at =
      match owners with
      | owner :: _ -> sort_origin metadata.origins owner
      | [] -> no_region
    in
    unsupported_sort at reason
  in
  let most_specific =
    owners
    |> List.filter (fun candidate ->
         List.for_all
           (fun owner -> is_subsort metadata.edges [] candidate owner)
           owners)
  in
  let minimal =
    List.filter
      (fun candidate ->
        not (List.exists
               (fun owner -> owner <> candidate && is_subsort metadata.edges [] owner candidate)
               owners))
      owners
  in
  match most_specific with
  | [owner] -> owner
  | [] when owners = [] -> "SpectecTerminal"
  | [] when List.mem (meet_name minimal) metadata.annotated -> meet_name minimal
  | [] -> fail "constructor has incomparable annotated owners"
  | _ -> fail "constructor has ambiguous annotated owners"

(* The sort of a type whose cases have these sorts: their common sort, or
 * the greatest of them if it lies above all the others (a case sort below an
 * intersection, such as val&instr below val). *)
let common_sort_of metadata sorts =
  match
    List.filter
      (fun sort -> List.for_all (fun other -> is_subsort metadata.edges [] other sort) sorts)
      (List.sort_uniq String.compare sorts)
  with
  | [sort] -> sort
  | _ -> common_sort sorts

let rec sort_of_typ_seen metadata seen typ =
  match typ.it with
  | VarT (id, _) when List.mem id.it metadata.annotated -> id.it
  | IterT ({it = VarT (id, _); _}, iter)
    when List.mem id.it metadata.lists ->
      begin match iter with
      | List | List1 | ListN _ -> list_sort id.it
      | Opt -> "SpectecTerminals"
      end
  | VarT (id, _) when not (List.mem id.it seen) ->
      begin match List.assoc_opt id.it metadata.type_definitions with
      | None -> "SpectecTerminal"
      | Some insts ->
          insts
          |> List.map (sort_of_inst metadata (id.it :: seen))
          |> common_sort_of metadata
      end
  | VarT _ -> "SpectecTerminal"
  | _ -> primitive_sort typ

and sort_of_inst metadata seen inst =
  match inst.it with
  | InstD (_, _, {it = AliasT typ; _}) ->
      sort_of_typ_seen metadata seen typ
  | InstD (_, _, {it = StructT _; _}) ->
      "SpectecTerminal"
  | InstD (_, _, {it = VariantT cases; _}) ->
      cases
      |> List.map (fun (mixop, (typ, _, _), _) ->
           if Mixop.is_hole_only mixop then
             match typ.it with
             | TupT [(_, payload)] -> sort_of_typ_seen metadata seen payload
             | _ -> "SpectecTerminal"
           else constructor_result_sort metadata mixop)
      |> common_sort_of metadata

(* The cases (payload type and premises) of [constructor] in type [name],
 * through hole-only cases and aliases, as in constructors_of_name. *)
let rec constructor_cases definitions seen name constructor =
  if List.mem name seen then []
  else
    List.assoc_opt name definitions
    |> Option.value ~default:[]
    |> List.concat_map (fun inst ->
         match inst.it with
         | InstD (_, _, {it = AliasT typ; _}) ->
             transparent_cases definitions (name :: seen) typ constructor
         | InstD (_, _, {it = StructT _; _}) -> []
         | InstD (_, _, {it = VariantT cases; _}) ->
             List.concat_map
               (fun (mixop, (typ, _, prems), _) ->
                 if Mixop.is_hole_only mixop then
                   transparent_cases definitions (name :: seen) typ constructor
                 else if Il.Eq.eq_mixop mixop constructor then [typ, prems]
                 else [])
               cases)

and transparent_cases definitions seen typ constructor =
  match typ.it with
  | VarT (id, _) -> constructor_cases definitions seen id.it constructor
  | TupT [(_, typ)] | IterT (typ, _) -> transparent_cases definitions seen typ constructor
  | BoolT | NumT _ | TextT | TupT _ -> []

(* Intersection sorts. Two incomparable marked sorts may share terms: a
 * constructor of both types, and, for two typed lists, nil and the lists of
 * shared elements. Such a term has both sorts and no least one, so the
 * signature is not preregular (Maude manual, "Terms and preregularity").
 * Their intersection gets its own sort a&b, as the prelude declares NzNat
 * below Nat and NzInt; it is the result sort of the shared constructors, and
 * a typed list if all its components are.
 *
 * An intersection is named by its components, an antichain of marked sorts.
 * Needed: the minimal owners of each constructor that has several, and,
 * closed under union, every set of typed lists. The order over marked sorts
 * and intersections is inclusion of the marked sorts above: x <= y iff every
 * marked sort above y is above x. So c < a&b exactly when c < a and c < b, and
 * a&b&c < a&b. Each intersection gets the edges to and from the sorts next to
 * it in this order. A constructor whose minimal owners give it different
 * payload types or premises is not one value of both types: no intersection,
 * so constructor_result_sort rejects it. *)
let add_meets definitions owners annotated edges lists =
  let below a b = is_subsort edges [] a b in
  let minimal sorts =
    let sorts = List.sort_uniq String.compare sorts in
    List.filter (fun a -> not (List.exists (fun b -> b <> a && below b a) sorts)) sorts
  in
  let same_case constructor sorts =
    match List.concat_map (fun sort -> constructor_cases definitions [] sort constructor) sorts with
    | [] -> false
    | (typ, prems) :: cases ->
        List.for_all
          (fun (typ', prems') ->
            Il.Eq.eq_typ typ typ' && Il.Eq.eq_list Il.Eq.eq_prem prems prems')
          cases
  in
  let constructor_meets =
    List.filter_map
      (fun (constructor, sorts) ->
        match minimal sorts with
        | _ :: _ :: _ as meet when same_case constructor meet -> Some meet
        | _ -> None)
      owners
  in
  let rec close sets =
    let unions =
      List.concat_map (fun a -> List.map (fun b -> minimal (a @ b)) sets) sets
      |> List.filter (fun set -> not (List.mem set sets))
      |> List.sort_uniq compare
    in
    if unions = [] then sets else close (sets @ unions)
  in
  let list_meets = close (List.map (fun sort -> [sort]) lists) in
  let meets =
    List.sort_uniq compare (constructor_meets @ list_meets)
    |> List.filter (fun set -> List.length set > 1)
  in
  let up components =
    List.filter (fun sort -> List.exists (fun c -> below c sort) components) annotated
  in
  let nodes =
    List.map (fun sort -> sort, up [sort]) annotated
    @ List.map (fun set -> meet_name set, up set) meets
  in
  let less (x, ux) (y, uy) =
    x <> y && List.for_all (fun u -> List.mem u ux) uy && not (List.for_all (fun u -> List.mem u uy) ux)
  in
  let covers x y =
    less x y && not (List.exists (fun z -> less x z && less z y) nodes)
  in
  let meet_edges =
    List.concat_map
      (fun x ->
        List.filter_map
          (fun y ->
            if (String.contains (fst x) '&' || String.contains (fst y) '&') && covers x y
            then Some (fst x, fst y) else None)
          nodes)
      nodes
  in
  annotated @ List.map meet_name meets,
  meet_edges @ edges,
  lists @ List.map meet_name (List.filter (List.for_all (fun c -> List.mem c lists)) meets)

(* Shared list constructors need a least sort: two incomparable lists need
 * their intersection list (add_meets). *)
let validate_list_families origins lists edges =
  let below source target = is_subsort edges [] source target in
  let meet a b =
    List.exists (fun m -> below m a && below m b
      && List.for_all (fun c -> not (below c a && below c b) || below c m) lists) lists
  in
  List.iter
    (fun source ->
      List.iter
        (fun target ->
          if not (below source target || below target source || meet source target) then
            Util.Error.error (sort_origin origins source) "translation"
              ("Unsupported: independent or branching typed lists " ^ source
               ^ " and " ^ target ^ "; shared list constructors require a greatest common subsort"))
        lists)
    lists

(* hint(k_proper "v") on syntax e: the values of e are the terms of its
   subsort v. Every other constructor of e or of a sort below e (not below v)
   gets the subsort <C>Proper of its own sort C, and each <C>Proper is below
   <E>Proper: a term of sort <E>Proper is an element of e that is not a value. *)
let proper_of hints annotated edges =
  hints
  |> List.concat_map (fun (source, values) ->
       hint_values "k_proper" values
       |> List.map (fun hint ->
            let value =
              match hint.hintexp.it with
              | El.Ast.TextE value -> value
              | _ -> unsupported_sort hint.hintid.at
                  "k_proper must name the value syntax type"
            in
            if not (List.mem source annotated) then
              unsupported_sort hint.hintid.at "k_proper requires maude_sort";
            if not (List.mem value annotated
                    && is_subsort edges [] value source) then
              unsupported_sort hint.hintid.at
                "k_proper must name a maude_sort subsort of its type";
            source, value))

(* The variant cases that carry the flag hint [tag], with its location. *)
let marked_of tag definitions =
  definitions
  |> List.concat_map (fun (_, insts) ->
       insts
       |> List.concat_map (fun inst ->
            match inst.it with
            | InstD (_, _, {it = VariantT cases; _}) ->
                cases
                |> List.filter_map (fun (mixop, _, hints) ->
                     match hint_values tag hints with
                     | [] -> None
                     | (hint :: _) as markers ->
                         require_flags tag markers;
                         Some (mixop, hint.hintid.at))
            | _ -> []))

(* hint(maude_result) on a variant case: its constructor is not a value, yet
   has no step inside an evaluation context; an enclosing context consumes it
   (a jump or a trap). Like a value, it ends the work of a context. *)
let results_of = marked_of "maude_result"

(* hint(k_focus_det) on a variant case: every identifyFocus rule whose focus
   starts at this constructor has a unique result, so it is an equation. The
   hint asserts this; the translator does not prove it. *)
let dets_of = marked_of "k_focus_det"

let scan_sorts script =
  let source = scan_source script in
  let definitions = source.definitions in
  let hints = source.type_hints in
  let origins = annotated_sorts_of hints in
  let annotated = List.map fst origins in
  let edges = subsort_edges_of hints annotated in
  validate_edges origins edges;
  let annotated = order_sorts origins edges annotated in
  (* A split request uses a value list even if the source only uses
     individual operands. *)
  let proper = proper_of hints annotated edges in
  let uses = match source.split_heads with
    | [] -> source.list_uses
    | _ -> List.fold_left (fun uses (element, value) ->
             if List.mem element uses then value :: uses else uses)
             source.list_uses proper
  in
  let lists = typed_list_sorts_of uses annotated edges in
  let owners = constructor_owners_of definitions annotated in
  let annotated, edges, lists = add_meets definitions owners annotated edges lists in
  validate_list_families origins lists edges;
  let type_env = Il.Env.env_of_script script in
  { type_env
  ; type_definitions = definitions
  ; relations = source.relations
  ; split_heads = source.split_heads
  ; context_hints = source.context_hints
  ; origins
  ; annotated
  ; edges
  ; owners
  ; lists
  ; proper
  ; results = results_of definitions
  ; dets = dets_of definitions
  ; stored = stored_of type_env definitions hints
  }

let annotated_sorts metadata = metadata.annotated

let subsort_edges metadata = metadata.edges

let proper_sort sort = String.capitalize_ascii sort ^ "Proper"
let result_sort sort = String.capitalize_ascii sort ^ "Result"
let nonproper_sort sort = String.capitalize_ascii sort ^ "NonProper"
let nonvalue_sort sort = String.capitalize_ascii sort ^ "NonValue"
let det_sort sort = String.capitalize_ascii sort ^ "Det"

(* The k_proper type above a sort that is not a value. *)
let proper_top metadata sort =
  metadata.proper
  |> List.find_opt (fun (top, value) ->
       is_subsort metadata.edges [] sort top
       && not (is_subsort metadata.edges [] sort value))
  |> Option.map fst

(* The sorts whose own constructors are proper, each with the hinted type. *)
let proper_owners metadata =
  metadata.proper
  |> List.concat_map (fun (top, value) ->
       metadata.annotated
       |> List.filter (fun sort ->
            is_subsort metadata.edges [] sort top
            && not (is_subsort metadata.edges [] sort value)
            && (sort = top
                || List.exists (fun (constructor, _) ->
                       constructor_result_sort metadata constructor = sort)
                     metadata.owners))
       |> List.map (fun sort -> sort, top))

let is_result metadata constructor =
  List.exists (fun (constructor', _) -> Il.Eq.eq_mixop constructor constructor')
    metadata.results

let is_det metadata constructor =
  List.exists (fun (constructor', _) -> Il.Eq.eq_mixop constructor constructor')
    metadata.dets

(* The sorts of the maude_result constructors, each with its proper type. *)
let result_owners metadata =
  metadata.results
  |> List.map (fun (constructor, at) ->
       let sort = constructor_result_sort metadata constructor in
       match proper_top metadata sort with
       | Some top -> sort, top
       | None -> unsupported_sort at
           "maude_result needs hint(k_proper) on a type above its \
            constructor, and the constructor must not be a value")
  |> List.sort_uniq compare

let proper_families_of metadata =
  let below a b = is_subsort metadata.edges [] a b in
  metadata.proper
  |> List.concat_map (fun (top, value) ->
       metadata.lists
       |> List.filter (fun list -> below list top && not (below list value))
       |> List.map (fun list -> list, value, top))

(* hint(k_focus_det): <C>ProperDet (or <C>ResultDet for a maude_result one)
   below <C>Proper (<C>Result) and, as <C>Proper < <E>Proper, below
   <E>ProperDet; <E>ProperDet below <E>Proper and <E>Det; <E>Det <
   <E>NonValue, for the k_proper type e above the constructor's sort c. *)
let det_edges metadata =
  metadata.dets
  |> List.concat_map (fun (constructor, at) ->
       let sort = constructor_result_sort metadata constructor in
       let top =
         match proper_top metadata sort with
         | Some top when List.exists (fun (_, _, top') -> top' = top)
                           (proper_families_of metadata) -> top
         | _ -> unsupported_sort at
             "k_focus_det needs hint(k_proper) on a type above its \
              constructor, with a typed list, and the constructor must not \
              be a value"
       in
       let name = if is_result metadata constructor then result_sort else proper_sort in
       let det sort = name sort ^ "Det" in
       let below_top =
         if sort = top then [] else [det sort, name sort; det sort, det top]
       in
       below_top
       @ [ det top, name top; det top, det_sort top
         ; det_sort top, nonvalue_sort top ])

(* <C>Proper < C and <C>Result < C, each below <E>Proper or <E>Result of
   the k_proper type e. *)
let proper_edges metadata =
  let below name (sort, top) =
    (name sort, sort) :: (if sort = top then [] else [name sort, name top])
  in
  List.concat_map (below proper_sort) (proper_owners metadata)
  @ List.concat_map (fun (top, _) -> [result_sort top, top]) metadata.proper
  @ List.concat_map (fun (list, _, top) ->
        below proper_sort (list, top) @ below result_sort (list, top)
        @ below nonvalue_sort (list, top)
        @ [proper_sort list, nonvalue_sort list; result_sort list, nonvalue_sort list])
      (proper_families_of metadata)
  @ List.concat_map (below result_sort) (result_owners metadata)
  @ det_edges metadata
  |> List.sort_uniq compare

(* The sort of a constructor's declaration: <C>Result for a maude_result one,
   <C>Proper for another proper one. *)
let constructor_sort metadata constructor =
  let sort = constructor_result_sort metadata constructor in
  let det name = if is_det metadata constructor then name ^ "Det" else name in
  if is_result metadata constructor then det (result_sort sort)
  else if List.mem_assoc sort (proper_owners metadata) then det (proper_sort sort)
  else sort

(* The value sort of a k_proper type. *)
let proper_value metadata sort = List.assoc_opt sort metadata.proper

(* The typed lists that get the proper-list sorts of hint(k_proper "v")
   on e: every typed list l <= e that is not a list of values, with the
   greatest typed list of values below l. A list sort between two of them
   (a list of instr below a list of admininstr) needs its own sorts: the shared list
   constructor needs a least sort. *)
let proper_families metadata =
  let below a b = is_subsort metadata.edges [] a b in
  metadata.proper
  |> List.concat_map (fun (top, value) ->
       metadata.lists
       |> List.filter (fun list -> below list top && not (below list value))
       |> List.map (fun list ->
            let values =
              List.filter (fun v -> below v value && below v list) metadata.lists
            in
            match List.filter (fun v -> List.for_all (fun w -> below w v) values) values with
            | [greatest] -> (list, greatest, top)
            | _ -> unsupported_sort (sort_origin metadata.origins top)
                ("k_proper: the typed list of " ^ list
                 ^ " has no greatest typed list of values below it")))

(* NonProperEList, K's KResult, for a typed list element e with proper-list
   sorts: a list of e with nothing left to heat. *)
let nonproper_list metadata element =
  if List.exists (fun (list, _, _) -> list = element) (proper_families metadata)
  then Some ("NonProper" ^ String.capitalize_ascii element ^ "List")
  else None

(* ProperEList, K's KProper: a list of e with something left to heat. *)
let proper_list metadata element =
  Option.map (fun _ -> "Proper" ^ String.capitalize_ascii element ^ "List")
    (nonproper_list metadata element)

(* Pairs of proper-list families, the first below the second. *)
let proper_family_edges metadata =
  let families = List.map (fun (list, _, _) -> list) (proper_families metadata) in
  List.concat_map (fun a ->
      List.filter_map (fun b ->
          if a <> b && is_subsort metadata.edges [] a b then Some (a, b) else None)
        families)
    families
let typed_list_sorts metadata = metadata.lists

let typed_parents metadata sort =
  metadata.edges
  |> List.filter_map (fun (source, target) ->
       if source = sort && List.mem target metadata.lists then Some target
       else None)

let typed_parent metadata sort =
  let parents = typed_parents metadata sort in
  (* Ignore redundant transitive edges from explicit subsort hints. *)
  let immediate =
    List.filter
      (fun parent ->
        not (List.exists
          (fun other -> other <> parent && is_subsort metadata.edges [] other parent)
          parents))
      parents
    |> List.sort_uniq String.compare
  in
  match immediate with
  | [] -> None
  | [parent] -> Some parent
  (* An intersection lies below several lists; it is never a root, and the
     roots are reached from any of them. *)
  | parent :: _ when String.contains sort '&' -> Some parent
  | _ -> unsupported_sort (sort_origin metadata.origins sort)
      "typed-list subsort has multiple immediate supersorts"

let rec find_typed_list_root metadata seen sort =
  if List.mem sort seen then
    unsupported_sort (sort_origin metadata.origins sort)
      "typed-list subsort graph contains a cycle"
  else
    match typed_parent metadata sort with
    | None -> sort
    | Some parent -> find_typed_list_root metadata (sort :: seen) parent

let typed_list_root metadata sort =
  find_typed_list_root metadata [] sort

let typed_list_roots metadata =
  metadata.lists
  |> List.filter (fun sort -> typed_list_root metadata sort = sort)

let sort_of_typ metadata typ =
  let reduced = reduce_typ metadata.type_env typ in
  match typ.it with
  | VarT (id, _) when List.mem id.it metadata.annotated -> id.it
  | IterT ({it = VarT (id, _); _}, _) when List.mem id.it metadata.lists ->
      sort_of_typ_seen metadata [] typ
  | _ -> sort_of_typ_seen metadata [] reduced

let rec typed_list_owner metadata typ =
  match typ.it with
  | IterT ({it = VarT (id, _); _}, (List | List1 | ListN _))
    when List.mem id.it metadata.lists ->
      Some id.it
  | _ ->
      let reduced = reduce_typ metadata.type_env typ in
      if Il.Eq.eq_typ typ reduced then None else typed_list_owner metadata reduced

let untyped_sequence_representation =
  { sort = "SpectecTerminals"
  ; empty = "nil"
  ; concat = "_ _"
  ; occurs = "occurs"
  ; size = "size"
  ; repeat = "repeatSeq"
  ; lift = "lift"
  ; typed = false
  }

let typed_sequence_representation owner =
  { untyped_sequence_representation with
    sort = list_sort owner
  ; repeat = owner ^ "Repeat"
  ; lift = owner ^ "Lift"
  ; typed = true
  }

let sequence_representation metadata typ =
  match typed_list_owner metadata typ with
  | Some owner -> typed_sequence_representation owner
  | None -> untyped_sequence_representation

let representation_inclusion metadata source target =
  match typed_list_owner metadata source, typed_list_owner metadata target with
  | Some source, Some target -> is_subsort metadata.edges [] source target
  | None, None ->
      is_subsort metadata.edges []
        (sort_of_typ metadata source) (sort_of_typ metadata target)
  | Some _, None | None, Some _ -> false

let sequence_element_wrappers metadata typ =
  match typed_list_owner metadata typ with
  | Some _ -> Some ("seq", "unseq")
  | None when sort_of_typ metadata typ = "SpectecTerminals" ->
      Some ("seq", "unseq")
  | None -> None

(* Part 2: hint(k_heatcool)
 *
 * Rule-level hints are analyzed here as certificates for later RuleD
 * translation. *)

(* The configuration constructor whose argument at sequence_position is the
   sequence that a sequence context splits. *)
type frame =
  { mixop : mixop
  ; config_typ : typ
  ; components : typ list
  ; sequence_position : int
  }

type bridge =
  { source : relation
  ; ordinal : int
  ; rule : rule
  ; premise : prem
  }

(* A rule that identifyFocus finds inside a sequence: a rule of the inner
   relation of a sequence context, or of a relation reached through bridges.
   parts are the top-level parts of its conclusion input sequence; premises
   are those that its hint(identifyFocus "i_1 ... i_k") selects. *)
type focus_pattern =
  { source : relation
  ; ordinal : int
  ; rule : rule
  ; parts : exp list
  ; bridges : bridge list
  ; premises : prem list
  }

(* A sequence context, hint(k_heatcool "l_1 ... l_m x* r_1 ... r_n") on
     C[a l_1 ... l_m x* r_1 ... r_n b] ~> C'[a l_1 ... l_m x'* r_1 ... r_n b]
     -- R: ...x*... ~> ...x'*...
   The hint names the group, a run of variables of the conclusion input
   sequence that the heating matches as one variable; identifyFocus splits it.
   The hole x* is the group variable that is the premise's input sequence;
   l_i and r_j are the other group variables. The parts a and b outside the
   group stay in the heating pattern; the premises stay in the heating rule. *)
type context =
  { source : relation
  ; ordinal : int
  ; rule : rule
  ; inner_relation : id
  ; left : (id * typ) list
  ; hole : id * typ
  ; right : (id * typ) list
  ; sequence : typ
  ; frame : frame
  ; patterns : focus_pattern list
  ; partitioned : bool
  ; partial_eval : exp option
  ; proper : bool
  }

type sequence_input = {layout : frame option; list_type : typ}

type unfolding =
  { input : sequence_input
  ; prefix : (id * typ) list
  ; focus : id * typ
  ; suffix : (id * typ) list
  }

type heatcool =
  { source : relation
  ; ordinal : int
  ; rule : rule
  ; group : id list option  (* the variables of hint(k_heatcool "...") *)
  ; partitioned : bool  (* hint(substitution_partition) *)
  ; proper : bool  (* hint(k_heatcool_proper) *)
  ; unfolding : unfolding option
  ; unfold_bridge : bool
  }

let unsupported at reason =
  Util.Error.error at "translation" ("Unsupported: k_heatcool " ^ reason)

let unique at absent ambiguous = function
  | [value] -> value
  | [] -> unsupported at absent
  | _ -> unsupported at ambiguous

let context_hint values =
  values |> List.filter (fun hint ->
    hint.hintid.it = "k_heatcool" || hint.hintid.it = "k_heatcool_proper")

let execution_hints values =
  context_hint values @ hint_values "unfold_bridge" values @ hint_values "unfold_context" values

(* hint(k_heatcool) or hint(k_heatcool "v_1 ... v_k"), where v_1 ... v_k name
   the group: consecutive variables of the conclusion's input sequence. *)
let heatcool_group hint =
  let at = hint.hintexp.at in
  match hint.hintexp.it with
  | El.Ast.SeqE [] -> None
  | El.Ast.TextE text ->
      begin match String.split_on_char ' ' text |> List.filter ((<>) "") with
      | [] -> unsupported at "expects variable names"
      | names -> Some (List.map (fun name -> name $ at) names)
      end
  | _ -> unsupported at "expects no argument or variable names"

let find_relation relations id at =
  relations
  |> List.filter (fun relation -> relation.id.it = id.it)
  |> unique at "refers to an unknown relation" "refers to an ambiguous relation"

let rule_id rule =
  let RuleD (id, _, _, _, _) = rule.it in
  id

let find_rule (relation : relation) id at =
  relation.rules
  |> List.mapi (fun ordinal rule -> ordinal, rule)
  |> List.filter (fun (_, rule) -> (rule_id rule).it = id.it)
  |> unique at "refers to an unknown rule" "refers to an ambiguous rule"

let relation_inputs execution_input_count relation mixop head at =
  let input_count =
    match execution_input_count relation.id.it with
    | Some count -> count
    | None -> unsupported at "refers to a non-execution relation"
  in
  match Mixop.components mixop head with
  | None -> unsupported head.at "rule head does not match its relation"
  | Some exps ->
      match Mixop.split input_count exps with
      | Some split -> split
      | None -> unsupported at "execution input arity exceeds its rule head"

let quant_type quants name at =
  quants
  |> List.filter_map (fun quant ->
       match quant.it with
       | ExpP (id, typ) when id.it = name -> Some (id, typ)
       | ExpP _ | TypP _ | DefP _ | GramP _ -> None)
  |> unique at ("names an unknown variable `" ^ name ^ "`")
       ("names an ambiguous variable `" ^ name ^ "`")

let rec source_name exp =
  match exp.it with
  | VarE id -> Some id.it
  | IterE (_, (_, [(_, source)])) -> source_name source
  | SubE (source, _, _) -> source_name source
  | _ -> None

let children ~deep exp =
  match exp.it with
  | TupE exps | ListE exps -> exps
  | CaseE (_, payload, _) | SubE (payload, _, _) -> [payload]
  | LiftE payload when deep -> [payload]
  | CatE (left, right) when deep -> [left; right]
  | IterE (body, (_, bindings)) when deep -> body :: List.map snd bindings
  | VarE _ | BoolE _ | NumE _ | TextE _ | UnE _ | BinE _ | CmpE _
  | ProjE _ | UncaseE _ | OptE _ | TheE _ | StrE _ | DotE _ | CompE _
  | LiftE _ | MemE _ | LenE _ | CatE _ | IdxE _ | SliceE _ | UpdE _
  | ExtE _ | CallE _ | IterE _ | CvtE _ -> []

let rec sequence_subjects metadata owner exp =
  match typed_list_owner metadata exp.note with
  | Some candidate when candidate = owner -> [exp]
  | _ -> children ~deep:false exp
      |> List.concat_map (sequence_subjects metadata owner)

let sequence_subject metadata owner inputs at =
  inputs
  |> List.concat_map (sequence_subjects metadata owner)
  |> unique at "cannot locate the focused repeated field"
       "has more than one possible focused repeated field"

let rec locate_unique ~deep at ambiguous locate exp =
  match locate exp with
  | Some result -> Some result
  | None ->
      begin match
        children ~deep exp
        |> List.filter_map (locate_unique ~deep at ambiguous locate)
      with
      | [] -> None
      | [result] -> Some result
      | _ -> unsupported at ambiguous
      end

let locate_inputs ~deep at ambiguous locate inputs =
  List.filter_map (locate_unique ~deep at ambiguous locate) inputs

(* The configuration in the rule inputs that has subject as an argument. *)
let sequence_frame subject inputs at =
  let find exp =
    match exp.it with
    | CaseE (mixop, {it = TupE components; _}, _) ->
        begin match
          components
          |> List.mapi (fun position component -> position, component)
          |> List.filter (fun (_, component) -> component == subject)
        with
        | [sequence_position, _] ->
            Some {mixop; config_typ = exp.note;
                  components = List.map (fun (component : exp) -> component.note) components;
                  sequence_position}
        | [] -> None
        | _ -> unsupported exp.at
            "focused sequence occurs more than once in its configuration"
        end
    | _ -> None
  in
  match locate_inputs ~deep:false at
    "focused sequence has more than one enclosing configuration" find inputs with
  | [frame] -> frame
  | [] -> unsupported at "focused sequence is not an argument of a configuration"
  | _ -> unsupported at
      "focused sequence has more than one enclosing input configuration"

(* The sequence at the position of the frame in the configuration of the
   rule inputs that has the frame's constructor. *)
let framed_subject (expected : frame) inputs at =
  let find exp =
    match exp.it with
    | CaseE (mixop, {it = TupE components; _}, _)
      when mixop = expected.mixop ->
        begin match List.nth_opt components expected.sequence_position with
        | Some subject -> Some subject
        | None -> unsupported exp.at
            "focused configuration has no argument at the sequence position"
        end
    | _ -> None
  in
  match locate_inputs ~deep:true at
    "rule input contains more than one focused configuration" find inputs with
  | [subject] -> subject
  | [] -> unsupported at "cannot locate the focused configuration"
  | _ -> unsupported at
      "focused configuration occurs in more than one relation input"

let sequence_parts exp =
  let rec collect exp parts =
    match exp.it with
    | CatE (left, right) -> collect left (collect right parts)
    | SubE (source, _, _) -> collect source parts
    | LiftE element -> element :: parts
    | ListE elements -> List.fold_right collect elements parts
    | _ -> exp :: parts
  in
  collect exp []

let rule_hint_values (metadata : t) relation_id rule_id =
  metadata.context_hints
  |> List.concat_map (fun (relation, rule, values, _) ->
       if relation.it = relation_id.it && rule.it = rule_id.it then values
       else [])

(* Whether region [inner] lies within region [outer]. *)
let within (outer : Util.Source.region) (inner : Util.Source.region) =
  let before (a : Util.Source.pos) (b : Util.Source.pos) =
    a.line < b.line || (a.line = b.line && a.column <= b.column)
  in
  inner.left.file = outer.left.file
  && before outer.left inner.left && before inner.right outer.right

(* hint(identifyFocus "i_1 ... i_k") on a rule: the premises at positions
   i_1 < ... < i_k (from 1) that its identifyFocus rule also checks. Positions
   count the premises written in the rule; a premise that elaboration adds
   from another definition (e.g. a length bound of a list type) lies outside
   the rule and is not counted. They are conditions of the rule, so they hold
   wherever the rule applies; each must be a non-execution premise. *)
let selected_premises (metadata : t) execution_input_count
    (relation : relation) rule =
  let RuleD (rule_id, _, _, _, premises) = rule.it in
  let premises =
    List.filter (fun premise -> within rule.at premise.at) premises
  in
  let fail at reason =
    unsupported at
      ("hint(identifyFocus) on " ^ relation.id.it ^ "/" ^ rule_id.it ^ ": "
       ^ reason)
  in
  match hint_values "identifyFocus" (rule_hint_values metadata relation.id rule_id) with
  | [] -> []
  | _ :: _ :: _ -> fail rule.at "rule has more than one identifyFocus hint"
  | [hint] ->
      let at = hint.hintexp.at in
      let positions =
        match hint.hintexp.it with
        | El.Ast.TextE text ->
            String.split_on_char ' ' text
            |> List.filter ((<>) "")
            |> List.map (fun word ->
                 match int_of_string_opt word with
                 | Some position -> position
                 | None -> fail at ("`" ^ word ^ "` is not a premise position"))
        | _ -> fail at "expects premise positions"
      in
      if positions = [] then fail at "expects premise positions";
      let rec increasing = function
        | first :: (second :: _ as rest) -> first < second && increasing rest
        | _ -> true
      in
      if not (increasing positions) then
        fail at "premise positions must be increasing";
      positions
      |> List.map (fun position ->
           match
             if position < 1 then None else List.nth_opt premises (position - 1)
           with
           | None ->
               fail at ("premise " ^ string_of_int position ^ " does not exist")
           | Some premise ->
               begin match premise.it with
               | IfPr _ | LetPr _ -> premise
               | RulePr (id, _, _, _)
                 when Option.is_none (execution_input_count id.it) -> premise
               | RulePr _ ->
                   fail premise.at
                     ("premise " ^ string_of_int position ^ " is an execution premise")
               | ElsePr | IterPr _ ->
                   fail premise.at
                     ("premise " ^ string_of_int position
                      ^ " is not an if, let, or relation premise")
               end)

let execution_premises execution_input_count premises =
  premises
  |> List.filter_map (fun premise ->
       match premise.it with
       | RulePr (id, _, mixop, head)
         when Option.is_some (execution_input_count id.it) ->
           Some (id, mixop, head, premise)
       | RulePr _ | IfPr _ | LetPr _ | ElsePr | IterPr _ -> None)

(* The focus patterns of a sequence context: one per rule of its inner
   relation, except sequence contexts. A rule whose only premise steps another
   execution relation is a bridge, e.g.
     rule Step/pure: z; instr* ~> z; instr'*  -- Step_pure: instr* ~> instr'*
   and the rules of that relation give the patterns instead. *)
let focus_patterns (metadata : t) execution_input_count contexts
    (context : context) owner =
  let is_context rule =
    List.exists (fun (candidate : context) -> candidate.rule == rule) contexts
  in
  let rec visit seen bridges relation_id =
    if List.mem relation_id.it seen then
      unsupported relation_id.at "execution-relation bridge contains a cycle";
    let relation = find_relation metadata.relations relation_id relation_id.at in
    relation.rules
    |> List.mapi (fun ordinal rule -> ordinal, rule)
    |> List.concat_map (fun (ordinal, rule) ->
         let RuleD (_, _, mixop, head, premises) = rule.it in
         let execution = execution_premises execution_input_count premises in
         let inputs () =
           fst (relation_inputs execution_input_count relation mixop head rule.at)
         in
         let subject () =
           if relation.id.it = context.source.id.it then
             framed_subject context.frame (inputs ()) rule.at
           else sequence_subject metadata owner (inputs ()) rule.at
         in
         (* A bridge passes its whole sequence x* on to the premise; a rule
            that steps a part of it (z; BOX instr* -- Steps: z; instr* ... )
            is a pattern of its own. *)
         let passes_whole_sequence premise =
           match source_name (subject ()), premise.it with
           | Some name, RulePr (_, _, _, premise_head) ->
               Il.Free.Set.mem name (Il.Free.free_exp premise_head).varid
           | None, _ | Some _, (IfPr _ | LetPr _ | ElsePr | IterPr _) -> false
         in
         match execution, premises with
         | _ when is_context rule -> []
         | [(target, _, _, premise)], [_]
           when target.it <> relation.id.it && passes_whole_sequence premise ->
             let bridge = {source = relation; ordinal; rule; premise} in
             visit (relation.id.it :: seen) (bridge :: bridges) target
         | _ ->
             let subject = subject () in
             [{ source = relation
              ; ordinal
              ; rule
              ; parts = sequence_parts subject
              ; bridges = List.rev bridges
              ; premises =
                  selected_premises metadata execution_input_count relation rule
              }])
  in
  visit [] [] context.inner_relation

(* hint(substitution_partition) on a rule with hint(k_heatcool "v_1 ... v_k"): its
   heating rule is split into instances whose substitutions partition the
   sequence variables of its heating pattern. *)
let check_substitution_partition (metadata : t) =
  metadata.context_hints
  |> List.iter (fun (relation_id, rule_id, values, (hintdef : hintdef)) ->
       hint_values "substitution_partition" values |> List.iter (fun hint ->
         let fail reason =
           Util.Error.error hintdef.at "translation"
             ("Unsupported: substitution_partition on " ^ relation_id.it ^ "/"
              ^ rule_id.it ^ ": " ^ reason)
         in
         begin match hint.hintexp.it with
         | El.Ast.SeqE [] -> ()
         | _ -> fail "expects no argument"
         end;
         let groups =
           context_hint (rule_hint_values metadata relation_id rule_id)
           |> List.filter_map heatcool_group
         in
         if groups = [] then
           fail "requires hint(k_heatcool \"v_1 ... v_k\") on the rule"))

(* Whether a rule applies again to its own output, so that its hole may
   stay open over the next step of its premise:
   - the rule output is its input with each variable of the premise input
     replaced by the variable at the same place of the premise output
     (z |-> z', instr* |-> instr'* ); and
   - its other premises are IfPr conditions on none of those variables
     (before or after the step), so they hold at every step.
   With it, the block that the premise steps, as (mixop, argument position):
   the premise's input sequence x* is, by itself, a whole argument of one
   constructor inside the configuration sequence of the rule input, as
   instr* in  z; (LABEL_ n `{instr_0*} instr* )  -- Step: z; instr* ~> ...,
   and not a part of a concatenation, as in  z; val* instr* instr_1*. *)
let reapplies_with_block (metadata : t) execution_input_count (frame : frame)
    (source : relation) rule premise =
  match premise.it with
  | RulePr (target, _, mixop, head) ->
      let RuleD (_, quants, rule_mixop, rule_head, premises) = rule.it in
      let inputs, outputs =
        relation_inputs execution_input_count source rule_mixop rule_head rule.at
      in
      let target = find_relation metadata.relations target premise.at in
      let inner_inputs, inner_outputs =
        relation_inputs execution_input_count target mixop head premise.at
      in
      begin match source_name (framed_subject frame inner_inputs premise.at) with
      | None -> None
      | Some name ->
          let whole exp =
            match sequence_parts exp with
            | [part] -> source_name part = Some name
            | _ -> false
          in
          let rec blocks exp =
            match exp.it with
            | CaseE (mixop, {it = TupE components; _}, _) ->
                List.concat
                  (List.mapi (fun position component ->
                       (if mixop <> frame.mixop && whole component
                        then [mixop, position] else [])
                       @ blocks component)
                     components)
            | CaseE (mixop, argument, _) ->
                (if mixop <> frame.mixop && whole argument then [mixop, 0] else [])
                @ blocks argument
            | TupE exps | ListE exps -> List.concat_map blocks exps
            | CatE (left, right) -> blocks left @ blocks right
            | SubE (exp, _, _) | LiftE exp -> blocks exp
            | _ -> []
          in
          let declared name =
            quants |> List.find_map (fun quant ->
              match quant.it with
              | ExpP (id, typ) when id.it = name -> Some typ
              | ExpP _ | TypP _ | DefP _ | GramP _ -> None)
          in
          let same_type x y =
            match declared x, declared y with
            | Some t, Some t' -> Il.Eq.eq_typ t t'
            | _ -> false
          in
          (* x |-> x' for the variables at the same places of the premise
             input and output; their declared types are the same, so the
             output value also matches the input pattern of x. *)
          let rec pairs input output =
            match source_name input, source_name output with
            | Some x, Some y when same_type x y -> Some [x, y]
            | Some _, Some _ -> None
            | _ ->
                match input.it, output.it with
                | CaseE (m, a, _), CaseE (m', b, _)
                  when Il.Eq.eq_mixop m frame.mixop && Il.Eq.eq_mixop m' frame.mixop ->
                    pairs a b
                | TupE xs, TupE ys -> pairs_all xs ys
                | _ -> None
          and pairs_all xs ys =
            if List.length xs <> List.length ys then None
            else
              List.fold_left2 (fun acc x y ->
                  match acc, pairs x y with
                  | Some acc, Some more -> Some (acc @ more)
                  | _ -> None)
                (Some []) xs ys
          in
          let rec same pairs input output =
            match source_name input with
            | Some x when List.mem_assoc x pairs ->
                source_name output = Some (List.assoc x pairs)
            | _ ->
                match input.it, output.it with
                | CaseE (m, a, _), CaseE (m', b, _) ->
                    Il.Eq.eq_mixop m m' && same pairs a b
                | TupE xs, TupE ys | ListE xs, ListE ys ->
                    List.length xs = List.length ys
                    && List.for_all2 (same pairs) xs ys
                | CatE (a, b), CatE (a', b') -> same pairs a a' && same pairs b b'
                | _ -> Il.Eq.eq_exp input output
          in
          (* Each x and each x' occurs once, and x' is a fresh name: then the premise
             output puts no constraint on the step, which the open hole does
             not check (z |-> z would require the step to keep z). *)
          let fresh pairs =
            let outputs = List.map snd pairs in
            let bound =
              List.fold_left (fun set exp -> Il.Free.Set.union set (Il.Free.free_exp exp).varid)
                Il.Free.Set.empty (inputs @ inner_inputs)
            in
            let inputs = List.map fst pairs in
            List.length (List.sort_uniq compare inputs) = List.length inputs
            && List.length (List.sort_uniq compare outputs) = List.length outputs
            && List.for_all (fun y -> not (Il.Free.Set.mem y bound)) outputs
          in
          let premise_pairs = pairs_all inner_inputs inner_outputs in
          let reapplies =
            List.length inputs = List.length outputs
            && match premise_pairs with
               | Some pairs -> fresh pairs && List.for_all2 (same pairs) inputs outputs
               | None -> false
          in
          let changed =
            match premise_pairs with
            | Some pairs -> List.concat_map (fun (x, y) -> [x; y]) pairs
            | None -> []
          in
          let others_hold =
            premises |> List.for_all (fun other ->
              other == premise
              || match other.it with
                 | IfPr _ ->
                     let free = (Il.Free.free_prem other).varid in
                     not (List.exists (fun x -> Il.Free.Set.mem x free) changed)
                 | RulePr _ | LetPr _ | ElsePr | IterPr _ -> false)
          in
          let block =
            match blocks (framed_subject frame inputs rule.at) with
            | [block] -> Some block
            | _ -> None
          in
          Some (reapplies && others_hold, block)
      end
  | IfPr _ | LetPr _ | ElsePr | IterPr _ -> None

let sequence_input metadata input =
  let candidate e =
    match e.note.it, typed_list_owner metadata e.note with
    | IterT (_, List), Some _ -> true
    | _ -> false
  in
  if candidate input then {layout = None; list_type = input.note} else
  match input.it with
  | CaseE (_, {it = TupE fields; _}, _) ->
      let subject = List.filter candidate fields
        |> unique input.at "expected a typed list field" "ambiguous list fields" in
      {layout = Some (sequence_frame subject [input] input.at); list_type = subject.note}
  | _ -> unsupported input.at "expected a list or a configuration constructor"

(* Closure under concatenation permits flattening nested contexts.
   The fields outside the sequence must pass through independently. *)
let infer_context metadata count (source : relation) rule =
  let RuleD (id, quants, op, head, premises) = rule.it in
  let fail reason =
    unsupported rule.at ("RuleD " ^ source.id.it ^ "/" ^ id.it ^ ": unfold_context " ^ reason)
  in
  let ends op head =
    match relation_inputs count source op head rule.at with
    | [x], [y] when source.params = [] && Il.Eq.eq_typ x.note y.note -> x, y
    | _ -> fail "requires an unparameterized transition on one type"
  in
  let lhs, rhs = ends op head in
  let input, output, guard =
    match premises with
    | [{it = RulePr (target, [], op, e); _}; {it = IfPr guard; _}]
      when target.it = source.id.it ->
        let x, y = ends op e in x, y, guard
    | _ -> fail "requires a recursive RulePr and the nonempty IfPr"
  in
  let shape = sequence_input metadata lhs in
  if not (Il.Eq.eq_typ lhs.note input.note) then fail "premise has another type";
  let variable e =
    let rec name e =
      match e.it with
      | VarE x -> x.it
      | IterE (body, (List, [(y, src)])) when name body = y.it -> name src
      | SubE (src, a, b) when representation_inclusion metadata a b -> name src
      | _ -> fail ("expected a variable: " ^ Il.Print.string_of_exp e)
    in
    quant_type quants (name e) e.at
  in
  let fields e =
    match shape.layout, e.it with
    | None, _ -> [], e
    | Some f, CaseE (op, {it = TupE es; _}, _) when Il.Eq.eq_mixop op f.mixop ->
        List.filteri (fun i _ -> i <> f.sequence_position) es,
        List.nth es f.sequence_position
    | _ -> fail "configuration shape changes"
  in
  let names xs = List.map (fun (x, _) -> x.it) xs in
  let side outer inner =
    let others, seq = fields outer and args, hole = fields inner in
    let simple e = match e.it with
      | VarE _ -> variable e
      | _ -> fail "expected plain variables outside the sequence"
    in
    let state = List.map simple others in
    if names state <> names (List.map simple args) then fail "changed fields";
    let x, t = variable hole in
    if not (Il.Eq.eq_typ t shape.list_type) then fail "narrowed premise sequence";
    let rec parts e =
      match e.it with
      | CatE (l, r) -> parts l @ parts r
      | _ -> [variable e]
    in
    let rec split left = function
      | [] -> fail "missing premise sequence"
      | (v, _) :: rest when v.it = x.it -> List.rev left, rest
      | a :: rest -> split (a :: left) rest
    in
    let l, r = split [] (parts seq) in
    state, (x, t), l, r
  in
  let a, focus, l, r = side lhs input and b, result, l', r' = side rhs output in
  if names l <> names l' || names r <> names r' then fail "changed context";
  let all = names (focus :: result :: a @ b @ l @ r) in
  if List.length all <> List.length (List.sort_uniq String.compare all)
    then fail "requires distinct variables";
  let check = function
    | [] -> ()
    | (_, t) :: rest ->
        (match t.it with IterT (_, List) -> () | _ -> fail "expected unrestricted lists");
        if not (List.for_all (fun (_, u) -> Il.Eq.eq_typ t u) rest)
        then fail "adjacent context lists must have the same type"
  in
  check l; check r;
  let rec nonempty e =
    match e.it with
    | BinE (`OrOp, `BoolT, x, y) -> nonempty x @ nonempty y
    | CmpE (`NeOp, _, x, {it = ListE []; _})
    | CmpE (`NeOp, _, {it = ListE []; _}, x) -> names [variable x]
    | _ -> fail "expected a disjunction of nonempty tests"
  in
  let sorted = List.sort String.compare in
  if sorted (nonempty guard) <> sorted (names (l @ r))
  then fail "guard must test exactly the context lists";
  {input = shape; prefix = l; focus; suffix = r}

let scan_heatcool (metadata : t) execution_input_count =
  check_substitution_partition metadata;
  metadata.context_hints
  |> List.filter_map (fun (relation_id, rule_id, values, hintdef) ->
       match execution_hints values with
       | [] -> None
       | hint :: _ ->
           let hints = rule_hint_values metadata relation_id rule_id in
           if List.length (execution_hints hints) > 1 then
             unsupported hintdef.at
               ("RuleD " ^ relation_id.it ^ "/" ^ rule_id.it ^
                ": choose only one of k_heatcool, k_heatcool_proper, unfold_bridge, unfold_context");
           let unfold_bridge = hint.hintid.it = "unfold_bridge" in
           let unfold_context = hint.hintid.it = "unfold_context" in
           let source = find_relation metadata.relations relation_id hintdef.at in
           let ordinal, rule = find_rule source rule_id hintdef.at in
           let fail reason =
             unsupported rule.at
               ("RuleD " ^ relation_id.it ^ "/" ^ rule_id.it ^ ": " ^ reason)
           in
           if Option.is_none (execution_input_count source.id.it) then
             fail "hint requires an execution relation";
           let RuleD (_, _, _, _, premises) = rule.it in
           List.iter (fun premise -> match premise.it with
             | RulePr _ | IfPr _ | LetPr _ -> ()
             | ElsePr -> fail "ElsePr is not supported in a heated rule"
             | IterPr _ -> fail "IterPr is not supported in a heated rule") premises;
           if execution_premises execution_input_count premises = [] then
             fail "hint requires a direct execution RulePr";
           let partitioned = hint_values "substitution_partition" hints <> [] in
           if unfold_context || unfold_bridge then require_flags hint.hintid.it [hint];
           let unfolding =
             if unfold_context then Some (infer_context metadata execution_input_count source rule)
             else None
           in
           let group, proper = match unfolding with
             | Some u ->
                 let group = Option.map (fun _ -> List.map fst (u.prefix @ [u.focus] @ u.suffix))
                               u.input.layout in
                 let owner = typed_list_owner metadata u.input.list_type in
                 group, Option.is_some (Option.bind owner (proper_value metadata))
             | None when unfold_bridge -> None, false
             | None -> heatcool_group hint, hint.hintid.it = "k_heatcool_proper"
           in
           if proper && not unfold_context && Option.is_none group then
             fail "k_heatcool_proper requires a group of variables";
           if unfold_bridge then begin
             match group, premises with
             | None, [{it = RulePr (target, [], _, _); _}]
               when target.it <> relation_id.it && source.params = [] -> ()
             | _ -> fail "unfold_bridge needs one RulePr \
                          to a different execution relation without parameters"
           end;
           Some ({source; ordinal; rule; group; partitioned; proper; unfolding; unfold_bridge} : heatcool))

(* Like identifyFocus, count source premises before lowering and scheduling. *)
let partial_eval metadata (heated : heatcool) =
  let RuleD (id, _, _, _, premises) = heated.rule.it in
  let fail at reason =
    unsupported at ("hint(partial_eval) on " ^ heated.source.id.it ^ "/"
                    ^ id.it ^ ": " ^ reason)
  in
  match hint_values "partial_eval" (rule_hint_values metadata heated.source.id id) with
  | [] -> None
  | _ :: second :: _ -> fail second.hintexp.at "duplicate hint"
  | [hint] ->
      let at = hint.hintexp.at in
      if not (heated.proper && heated.partitioned) then
        fail at "requires k_heatcool_proper and substitution_partition";
      let position =
        match hint.hintexp.it with
        | El.Ast.TextE text -> int_of_string_opt text
        | _ -> None
      in
      let written = List.filter (fun p -> within heated.rule.at p.at) premises in
      match position with
      | Some i when i > 0 ->
          begin match List.nth_opt written (i - 1) with
          | Some {it = IfPr exp; _} -> Some exp
          | Some prem -> fail prem.at "expected an IfPr"
          | None -> fail at ("no premise " ^ string_of_int i)
          end
      | _ -> fail at "expected one positive premise number"

(* The sequence context of a rule with hint(k_heatcool "v_1 ... v_k"): the
   conclusion input sequence that contains the group v_1 ... v_k as
   consecutive parts. The hole is the group variable that is the input
   sequence of the rule's one execution premise. *)
let extract_context (metadata : t) execution_input_count (heated : heatcool) =
  match heated.group with
  | None -> None
  | Some group ->
      let {source = relation; ordinal; rule; _} = heated in
      let RuleD (_, quants, _, head, premises) = rule.it in
      let names = String.concat " " (List.map (fun name -> name.it) group) in
      let at = (List.hd group).at in
      let fail reason = unsupported at ("group `" ^ names ^ "` " ^ reason) in
      let subjects owner exps =
        List.concat_map (sequence_subjects metadata owner) exps
      in
      (* A group that is only the input sequence of an execution premise has
         nothing around it: no sequence context. With k_heatcool_proper the
         rule only splits that sequence (Heatcool.split_premise_sequence). *)
      let premise_names =
        execution_premises execution_input_count premises
        |> List.concat_map (fun (target, mixop, premise_head, _) ->
             let target = find_relation metadata.relations target rule.at in
             let target_inputs =
               fst (relation_inputs execution_input_count target mixop premise_head rule.at)
             in
             List.concat_map (fun owner -> subjects owner target_inputs)
               metadata.annotated)
        |> List.filter_map source_name
      in
      match group with
      | [member] when heated.proper && List.mem member.it premise_names -> None
      | _ ->
      let inputs =
        fst (relation_inputs execution_input_count relation relation.mixop head rule.at)
      in
      let inner_relation, inner_inputs =
        match execution_premises execution_input_count premises with
        | [(inner_relation, inner_mixop, inner_head, _)] ->
            let inner = find_relation metadata.relations inner_relation rule.at in
            inner_relation,
            fst (relation_inputs execution_input_count inner inner_mixop inner_head rule.at)
        | _ -> fail "requires exactly one execution premise"
      in
      let in_group exp =
        match source_name exp with
        | Some name -> List.exists (fun member -> member.it = name) group
        | None -> false
      in
      let enclosing owner =
        subjects owner inputs
        |> List.filter (fun subject -> List.exists in_group (sequence_parts subject))
        |> List.map (fun subject -> subject, owner)
      in
      let subject, owner =
        match List.concat_map enclosing metadata.annotated with
        | [found] -> found
        | [] -> fail "is not in a sequence of the conclusion input"
        | _ -> fail "occurs in more than one sequence of the conclusion input"
      in
      let rec run members parts =
        match members, parts with
        | [], rest -> Some rest
        | member :: members, part :: parts
          when source_name part = Some member.it -> run members parts
        | _ -> None
      in
      let rec contains_run parts =
        Option.is_some (run group parts)
        || match parts with [] -> false | _ :: parts -> contains_run parts
      in
      let parts = sequence_parts subject in
      if not (contains_run parts) then
        fail "is not a run of consecutive parts of its sequence";
      if List.length (List.filter in_group parts) <> List.length group then
        fail "names a part more than once";
      let premise_sequences =
        subjects owner inner_inputs |> List.filter_map source_name
      in
      let rec around left = function
        | member :: right when List.mem member.it premise_sequences ->
            if List.exists (fun other -> List.mem other.it premise_sequences) right
            then fail "has more than one input sequence of the execution premise";
            List.rev left, member, right
        | member :: right -> around (member :: left) right
        | [] -> fail "has no input sequence of the execution premise"
      in
      let left, hole, right = around [] group in
      let variable name = quant_type quants name.it rule.at in
      Some
        ({ source = relation; ordinal; rule; inner_relation
         ; left = List.map variable left
         ; hole = variable hole
         ; right = List.map variable right
         ; sequence = subject.note
         ; frame = sequence_frame subject inputs rule.at
         ; patterns = []
         ; partitioned = heated.partitioned
         ; partial_eval = partial_eval metadata heated
         ; proper = heated.proper
         }, owner)

let scan_contexts metadata execution_input_count heated =
  let contexts =
    List.filter_map (extract_context metadata execution_input_count) heated
  in
  let all = List.map fst contexts in
  let contexts =
    contexts
    |> List.map (fun (context, owner) ->
         let patterns =
           focus_patterns metadata execution_input_count all context owner
         in
         {context with patterns})
  in
  (* Every hint(identifyFocus) belongs to a rule that identifyFocus finds.
     Without a hint(k_heatcool "v_1 ... v_k") sequence context there are no
     identifyFocus rules, and the hints, which only add conditions to those
     rules, have nothing to apply to: the direct translation ignores them. *)
  metadata.context_hints
  |> List.iter (fun (relation_id, hinted, values, (hintdef : hintdef)) ->
       if hint_values "partial_eval" values <> []
          && not (List.exists (fun (context : context) ->
                    context.source.id.it = relation_id.it
                    && (rule_id context.rule).it = hinted.it) contexts)
       then unsupported hintdef.at
         ("hint(partial_eval) on " ^ relation_id.it ^ "/" ^ hinted.it
          ^ ": requires a partitioned k_heatcool_proper sequence context");
       if contexts <> [] && hint_values "identifyFocus" values <> []
          && not (List.exists (fun (context : context) ->
                    List.exists (fun (pattern : focus_pattern) ->
                        pattern.source.id.it = relation_id.it
                        && (rule_id pattern.rule).it = hinted.it)
                      context.patterns)
                  contexts)
       then
         unsupported hintdef.at
           ("hint(identifyFocus) on " ^ relation_id.it ^ "/" ^ hinted.it
            ^ ": no identifyFocus rule comes from this rule"));
  (* A sequence context whose sequence has hint(k_proper) declares its
     configuration constructor again with codomain ProperConfig of its
     relation; two relations would give the constructor two codomains. *)
  let proper_config (context : context) =
    Option.is_some
      (Option.bind (typed_list_owner metadata context.sequence)
         (proper_list metadata))
  in
  let rec shared = function
    | [] -> ()
    | (context : context) :: rest ->
        if proper_config context then
          rest |> List.iter (fun (other : context) ->
            if proper_config other
               && other.source.id.it <> context.source.id.it
               && Il.Eq.eq_mixop other.frame.mixop context.frame.mixop
            then
              unsupported other.rule.at
                ("sequence contexts of two relations, " ^ context.source.id.it
                 ^ " and " ^ other.source.id.it
                 ^ ", on one configuration constructor with a k_proper"
                 ^ " sequence are not supported"));
        shared rest
  in
  shared contexts;
  contexts
