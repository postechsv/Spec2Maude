(* maude_map and maude_array.

   Candidates: the sequence fields F t* of the record types reachable from
   the types of the execution relations (the execution state). A map is the
   general representation. An array keeps only the cells that are not 0, so
   a field is an array when t is a number type whose premises admit 0 and
   either the source fills the field with zeros (stores 0^n or s 0^n into
   it) or a use needs an array (a slice read e.F[i : n], which a map does
   not give).

   A field gets its hint when every use in the source is one that the
   representation gives directly (docs/SUPPORT_AND_HINTS.md):
   - both: |e.F|, e.F[i], a record {F e} or update e[.F = e'] that stores a
     whole value, e[.F[i : n] = s] in an update, and copying e.F into a
     field of the same kind;
   - array: e.F[i : n], growing e.F ++ 0^n into a field;
   - map: e[.F[i] ...] paths, e[.F =++ s], e.F ++ s into a field, a record
     pattern {F p} whose p is not a variable (matched against the stored
     sequence), and a definition whose clauses all return e.F (it gets
     maude_map too, and its calls must be uses of the same kinds).
   Any other use reads the whole sequence, which neither representation
   keeps. A record pattern that binds a field to a variable outside
   m = {F x*} is not given either (the translation would drop that
   clause's definition). *)

open Util.Source
open Il.Ast
open Source

type kind = Map | Array

let kind_hint = function Map -> "maude_map" | Array -> "maude_array"

let record_name source typ =
  match (reduce source typ).it with VarT (id, []) -> Some id.it | _ -> None

let reachable_records source =
  let seen = ref [] and records = ref [] in
  let rec typ (t : typ) =
    match t.it with
    | VarT (id, args) ->
        if not (List.mem id.it !seen) then begin
          seen := id.it :: !seen;
          type_insts source id.it
          |> Option.value ~default:[]
          |> List.iter (fun inst -> let InstD (_, _, deftyp) = inst.it in definition id.it deftyp)
        end;
        List.iter (fun arg -> match arg.it with TypA t -> typ t | _ -> ()) args
    | IterT (t, _) -> typ t
    | TupT ts -> List.iter (fun (_, t) -> typ t) ts
    | BoolT | NumT _ | TextT -> ()
  and definition name deftyp =
    match deftyp.it with
    | AliasT t -> typ t
    | StructT fields ->
        if not (List.mem name !records) then records := name :: !records;
        List.iter (fun (_, (t, _, _), _) -> typ t) fields
    | VariantT cases -> List.iter (fun (_, (t, _, _), _) -> typ t) cases
  in
  relations source
  |> List.iter (fun (_, mixop, t, _) -> if is_execution mixop then typ t);
  List.rev !records

(* A number type, or a type of one number whose premises hold at 0. *)
let zero_element source (element : typ) =
  let number (t : typ) =
    match (reduce source t).it with NumT (`NatT | `IntT) -> true | _ -> false
  in
  number element
  ||
  match (reduce source element).it with
  | VarT (id, []) ->
      begin match type_insts source id.it with
      | Some [{it = InstD (_, _, {it = VariantT [(mixop, (payload, _, prems), _)]; _}); _}]
        when Xl.Mixop.flatten mixop |> List.for_all (( = ) []) ->
          begin match payload.it with
          | TupT [(x, t)] when number t ->
              let zero = NumE (`Nat Z.zero) $$ (no_region, t) in
              let subst = Il.Subst.add_varid Il.Subst.empty x zero in
              List.for_all
                (fun prem ->
                  match (Il.Subst.subst_prem subst prem).it with
                  | IfPr exp ->
                      begin match Il.Eval.reduce_exp source.env exp with
                      | Ok {it = BoolE true; _} -> true
                      | _ -> false
                      end
                  | _ -> false)
                prems
          | _ -> false
          end
      | _ -> false
      end
  | _ -> false

let candidates source =
  reachable_records source
  |> List.concat_map (fun record ->
       type_insts source record
       |> Option.value ~default:[]
       |> List.concat_map (fun inst ->
            match inst.it with
            | InstD (_, _, {it = StructT fields; _}) ->
                List.filter_map
                  (fun (atom, (t, _, _), _) ->
                    match (reduce source t).it with
                    | IterT (element, List) ->
                        Some ((record, Il.Print.string_of_atom atom), zero_element source element)
                    | _ -> None)
                  fields
            | InstD _ -> []))

(* How an occurrence of e.F or $d(..) is used by its context. *)
type context =
  | Plain                         (* the whole sequence *)
  | Length                        (* |_| *)
  | Indexed                       (* _[i] *)
  | Sliced                        (* _[i : n] *)
  | Stored of (string * string)   (* the value of field F' in {F' _} *)
  | Appended of (string * string) * bool  (* _ ++ s as the value of F'; s = 0^n *)
  | Body of string                (* the body of a clause of $d *)
  | Path_index                    (* e[.F[i] ...] *)
  | Path_slice_update of bool     (* e[.F[i : n] = s]; whether |s| = n is shown *)
  | Path_slice                    (* e[.F[i : n] ...] otherwise *)
  | Path_update                   (* e[.F = s] *)
  | Path_extend                   (* e[.F =++ s] *)
  | Pattern                       (* bound by a record pattern outside m = {F x*} *)
  | Filled                        (* 0^n or s 0^n stored into F *)
  | Listed                        (* matched by a record pattern that is not a variable *)
  | Composed                      (* in a record r ++ r' *)

type subject = Field of (string * string) | Def of string

type use = {subject : subject; context : context; at : region}

(* 0, possibly injected into a number type (0x00 : byte). *)
let rec is_zero (exp : exp) =
  match exp.it with
  | NumE (`Nat n | `Int n) -> Z.equal n Z.zero
  | SubE (inner, _, _) | CvtE (inner, _, _) -> is_zero inner
  | CaseE (mixop, {it = TupE [inner]; _}, _) | CaseE (mixop, inner, _)
    when Xl.Mixop.flatten mixop |> List.for_all (( = ) []) -> is_zero inner
  | _ -> false

let is_zeros (exp : exp) =
  match exp.it with
  | IterE (body, (ListN (_, None), [])) -> is_zero body
  | _ -> false

let collect source keys accessors =
  let uses = ref [] in
  let add subject context at = uses := {subject; context; at} :: !uses in
  let key record_typ atom =
    match record_name source record_typ with
    | Some record ->
        let key = record, Il.Print.string_of_atom atom in
        if List.mem_assoc key keys then Some key else None
    | None -> None
  in
  (* A premise e = {.., F x*, ..} (either side, either direction) states
     x* = e.F, so later premises and the result use e.F for x*. *)
  let aliases = ref [] in
  let field_bindings (e : exp) =
    match e.it with
    | StrE (fields, _) ->
        List.filter_map
          (fun (atom, (value : exp)) ->
            match key e.note atom, value.it with
            | Some key, VarE x -> Some (x.it, key)
            | Some key, IterE ({it = VarE y; _}, (_, [(y', {it = VarE x; _})]))
              when y.it = y'.it -> Some (x.it, key)
            | _ -> None)
          fields
    | _ -> []
  in
  let premise_bindings (p : prem) =
    match p.it with
    | IfPr {it = CmpE (`EqOp, _, l, r); _} -> field_bindings l @ field_bindings r
    | LetPr (_, pattern, _) -> field_bindings pattern
    | _ -> []
  in
  let same_length = ref false in
  let rec exp context (e : exp) =
    match e.it with
    | VarE x ->
        Option.iter (fun key -> add (Field key) context e.at) (List.assoc_opt x.it !aliases)
    | DotE (record, atom) ->
        Option.iter (fun key -> add (Field key) context e.at) (key record.note atom);
        exp Plain record
    | CallE (id, args) ->
        if List.mem_assoc id.it accessors then add (Def id.it) context e.at;
        List.iter arg args
    | LenE inner -> exp Length inner
    | IdxE (inner, index) -> exp Indexed inner; exp Plain index
    | SliceE (inner, start, length) -> exp Sliced inner; exp Plain start; exp Plain length
    | StrE (fields, _) ->
        List.iter
          (fun (atom, value) ->
            match key e.note atom with
            | Some target -> stored target value
            | None -> exp Plain value)
          fields
    | IterE ({it = VarE x; _}, (_, [(x', source)])) when x.it = x'.it -> exp context source
    | IterE (body, (_, generators)) ->
        exp Plain body; List.iter (fun (_, source) -> exp Plain source) generators
    | SubE (inner, _, _) -> exp context inner
    | UpdE (base, p, replacement) ->
        (* a slice update e[.F[i : n] = s] replaces n elements by |s|; the
           representations need |s| = n, shown when s is e'^n or a list of
           n elements *)
        same_length :=
          (match p.it, replacement.it with
           | SliceP (_, _, n), IterE (_, (ListN (n', _), _)) -> Il.Eq.eq_exp n n'
           | SliceP (_, _, {it = NumE (`Nat k); _}), ListE es -> Z.equal k (Z.of_int (List.length es))
           | _ -> false);
        exp Plain base; path `Update p; exp Plain replacement
    | ExtE (base, p, extension) ->
        exp Plain base; path `Extend p; exp Plain extension
    | CompE (left, right) ->
        Option.iter
          (fun record ->
            List.iter
              (fun ((record', _) as key, _) -> if record = record' then add (Field key) Composed e.at)
              keys)
          (record_name source e.note);
        exp Plain left; exp Plain right
    | CatE (left, right) -> exp Plain left; exp Plain right
    | BoolE _ | NumE _ | TextE _ -> ()
    | UnE (_, _, inner) | ProjE (inner, _) | UncaseE (inner, _) | TheE inner
    | LiftE inner | CvtE (inner, _, _) -> exp Plain inner
    | CaseE (_, inner, _) -> exp Plain inner
    | OptE inner -> Option.iter (exp Plain) inner
    | BinE (_, _, l, r) | CmpE (_, _, l, r) | MemE (l, r) -> exp Plain l; exp Plain r
    | TupE exps | ListE exps -> List.iter (exp Plain) exps
  (* The value of a stored field: a copy, a grown or appended field, or a
     sequence converted when stored. *)
  and stored target (value : exp) =
    match value.it with
    | CatE (left, right) ->
        if is_zeros right then add (Field target) Filled value.at;
        exp (Appended (target, is_zeros right)) left; exp Plain right
    | _ when is_zeros value -> add (Field target) Filled value.at
    | _ -> exp (Stored target) value
  and arg a = match a.it with ExpA e -> exp Plain e | TypA _ | DefA _ | GramA _ -> ()
  and path role (p : path) =
    match p.it with
    | RootP -> ()
    | DotP (parent, atom) ->
        let context =
          match role with
          | `Update -> Path_update
          | `Extend -> Path_extend
          | `Index -> Path_index
          | `Slice_update -> Path_slice_update !same_length
          | `Slice -> Path_slice
          | `Other -> Plain
        in
        Option.iter (fun key -> add (Field key) context p.at) (key parent.note atom);
        path `Other parent
    | IdxP (parent, index) -> exp Plain index; path `Index parent
    | SliceP (parent, start, length) ->
        exp Plain start; exp Plain length;
        path (if role = `Update then `Slice_update else `Slice) parent
  in
  (* Record patterns: a stored field bound to an unbound variable, outside a
     premise m = {F x*} that only names its fields. *)
  let pattern bound (e : exp) =
    let module V = Il.Iter.Make (struct
      include Il.Iter.Skip
      let visit_exp (e : exp) =
        match e.it with
        | StrE (fields, _) ->
            List.iter
              (fun (atom, value) ->
                let variable =
                  match value.it with
                  | VarE _ -> true
                  | IterE ({it = VarE y; _}, (_, [(y', {it = VarE _; _})])) -> y.it = y'.it
                  | _ -> false
                in
                let binds = not (Names.subset Il.Free.(free_exp value).varid bound) in
                match key e.note atom with
                | Some key when binds && not variable -> add (Field key) Listed value.at
                | Some key when binds -> add (Field key) Pattern value.at
                | _ -> ())
              fields
        | _ -> ()
    end) in
    V.exp e
  in
  (* The record pattern check of a premise m = {F x*} that only names its
     stored fields. *)
  let names_fields (e : exp) =
    match e.it with
    | StrE (fields, _) ->
        List.for_all
          (fun (atom, (value : exp)) ->
            key e.note atom = None
            ||
            match value.it with
            | VarE _ -> true
            | IterE ({it = VarE y; _}, (_, [(y', {it = VarE _; _})])) -> y.it = y'.it
            | _ -> false)
          fields
    | _ -> false
  in
  let rec prem (p : prem) =
    match p.it with
    | RulePr (_, args, _, e) -> List.iter arg args; exp Plain e
    | IfPr e -> exp Plain e
    | LetPr (_, l, r) -> exp Plain l; exp Plain r
    | ElsePr -> ()
    | IterPr (inner, (_, generators)) ->
        prem inner; List.iter (fun (_, source) -> exp Plain source) generators
  in
  let premises prems =
    aliases := [];
    List.iter (fun p -> prem p; aliases := !aliases @ premise_bindings p) prems
  in
  let premise_patterns bound prems =
    ignore
      (List.fold_left
         (fun bound (p : prem) ->
           begin match p.it with
           | IfPr {it = CmpE (`EqOp, _, l, r); _} when names_fields l || names_fields r -> ()
           | LetPr (_, l, _) when names_fields l -> ()
           | IfPr e | LetPr (_, e, _) | RulePr (_, _, _, e) -> pattern bound e
           | IterPr _ | ElsePr -> ()
           end;
           Names.union bound Il.Free.(free_prem p).varid)
         bound prems)
  in
  source.defs
  |> List.iter (fun def ->
       match def.it with
       | RelD (_, _, _, _, rules) ->
           List.iter
             (fun rule ->
               let RuleD (_, _, mixop, e, prems) = rule.it in
               let inputs =
                 match execution_input_count mixop with
                 | Some count -> take count (components mixop e)
                 | None -> []
               in
               premises prems;
               exp Plain e;
               List.iter (pattern Names.empty) inputs;
               premise_patterns (free_vars inputs) prems)
             rules
       | DecD (id, _, _, clauses) ->
           List.iter
             (fun clause ->
               let DefD (_, args, body, prems) = clause.it in
               aliases := [];
               List.iter arg args;
               premises prems;
               exp (Body id.it) body;
               let exps = List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args in
               List.iter (pattern Names.empty) exps;
               premise_patterns (free_vars exps) prems)
             clauses
       | TypD _ | GramD _ | HintD _ | RecD _ -> ());
  List.rev !uses

(* Definitions whose clauses all return the same candidate map field. *)
let accessor_candidates source keys =
  definitions source
  |> List.filter_map (fun (id, _, clauses) ->
       let field clause =
         let DefD (_, _, body, _) = clause.it in
         match body.it with
         | DotE (record, atom) ->
             Option.bind (record_name source record.note) (fun record ->
               let key = record, Il.Print.string_of_atom atom in
               if List.assoc_opt key keys = Some Map then Some key else None)
         | _ -> None
       in
       match List.map field clauses with
       | Some key :: rest when List.for_all (( = ) (Some key)) rest -> Some (id.it, key)
       | _ -> None)

let supported keys accessors kind context =
  let same target kind' = List.assoc_opt target keys = Some kind' in
  match kind, context with
  | _, (Length | Indexed | Path_update | Path_slice_update _ | Filled) -> true
  | k, Stored target -> same target k
  | Array, Sliced -> true
  | Array, Appended (target, zeros) -> zeros && same target Array
  | Map, Appended (target, _) -> same target Map
  | Map, (Path_index | Path_extend | Listed) -> true
  | Map, Body d -> List.mem_assoc d accessors
  | Array, Composed -> false
  | Map, Composed -> true
  | _, (Plain | Sliced | Path_index | Path_slice | Path_extend | Pattern | Body _ | Listed) -> false

let describe = function
  | Plain -> "whole read"
  | Length -> "|_|" | Indexed -> "_[i]" | Sliced -> "_[i : n]"
  | Stored (r, f) -> "stored into " ^ r ^ "." ^ f
  | Appended ((r, f), _) -> "appended into " ^ r ^ "." ^ f
  | Body d -> "body of $" ^ d
  | Path_index -> "path [.F[i]]" | Path_slice_update _ -> "update [.F[i : n] = s]"
  | Path_slice -> "path [.F[i : n]] outside an update"
  | Path_update -> "update [.F = s]" | Path_extend -> "extend [.F =++ s]"
  | Pattern -> "record pattern outside m = {F x*}"
  | Composed -> "record composition"
  | Filled -> "filled with 0^n"
  | Listed -> "record pattern (matched as a list)"

let analyze ~strict source =
  let fields = candidates source in
  let maps = List.map (fun (key, _) -> key, Map) fields in
  let all_accessors = accessor_candidates source maps in
  let uses = collect source maps all_accessors in
  let initial =
    List.map
      (fun (key, zero) ->
        let needs context =
          List.exists (fun use -> use.subject = Field key && use.context = context) uses
        in
        key, if zero && (needs Filled || needs Sliced) then Array else Map)
      fields
  in
  let failing keys accessors subject kind =
    List.find_opt
      (fun use -> use.subject = subject && not (supported keys accessors kind use.context))
      uses
  in
  let rejected = ref [] in
  let rec fix keys accessors =
    let accessors' =
      List.filter
        (fun (d, key) ->
          List.assoc_opt key keys = Some Map && failing keys accessors (Def d) Map = None)
        accessors
    in
    let keys' =
      List.filter_map
        (fun (key, kind) ->
          match failing keys accessors' (Field key) kind with
          | None -> Some (key, kind)
          | Some use ->
              rejected := (key, use) :: List.remove_assoc key !rejected;
              None)
        keys
    in
    if keys' = keys && accessors' = accessors then keys, accessors else fix keys' accessors'
  in
  let keys, accessors = fix initial all_accessors in
  let count subject =
    List.filter (fun use -> use.subject = subject) uses
    |> List.map (fun use -> describe use.context)
    |> List.sort_uniq compare |> String.concat ", "
  in
  (* A slice update whose replacement length is not shown is assumed to
     keep the length (the representations need it; techrep, Stored fields). *)
  let unshown key =
    List.exists (fun use -> use.subject = Field key && use.context = Path_slice_update false) uses
  in
  let fields =
    List.filter_map
      (fun ((record, field) as key, kind) ->
        let reason = "execution-state record; uses: " ^ count (Field key) in
        if not (unshown key) then
          Some {target = Source.Field (record, field); hint = kind_hint kind; status = Proven; reason}
        else if strict then None
        else
          Some {target = Source.Field (record, field); hint = kind_hint kind; status = Assumed;
                reason = reason ^ "; assumed: each slice update keeps the slice's length"})
      keys
  in
  let defs =
    List.map
      (fun (d, (record, field)) ->
        {target = Definition d; hint = "maude_map"; status = Proven;
         reason = "returns map field " ^ record ^ "." ^ field ^ "; calls: " ^ count (Def d)})
      accessors
  in
  let notes =
    List.rev_map
      (fun ((record, field), use) ->
        Printf.sprintf "%s.%s stays a list: %s at %s" record field (describe use.context)
          (region_string use.at))
      !rejected
  in
  fields @ defs, notes
