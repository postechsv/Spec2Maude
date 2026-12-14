(* maude_kind (techrep, "Coverage: maude_kind").

   A definition is declared with ~> when some input of its declared types
   may have no result: with ->, a call that no equation reduces has a sort
   and behaves like a value (Maude manual §3.5, §4.7). A definition is total
   when (K1) the heads of its clause groups that have a clause with safe
   premises cover every input of the parameter types (Maranget), and (K2)
   the result of every clause is defined, given that its premises held.

   An expression is defined unless it contains a failure point: an index,
   a slice, an update or extension through an index or slice, e!, an uncase
   of a type with several cases, a narrowing conversion, a division or
   modulus by anything but a nonzero literal or a power 2^e, a subtraction
   on nat, a power on int, rat or real, an iteration over several lists or
   over a list of a given length (and the length itself), a concatenation
   of options or a composition of records with an option field, a
   construction of a case with premises (the translator checks those, and
   for some declares the definition with ~> itself; the hint then repeats
   its arrow), and a call of a partial function. An operand of an order comparison that held
   earlier in the clause is a number, so it is defined.

   A premise is safe if it cannot fail: otherwise; a binding whose pattern
   is built from distinct fresh variables, tuples and identity iterations,
   with a defined expression; an iterated safe premise over one list.

   The partial functions are the least fixpoint over the definitions with
   clauses, starting from a base: builtins declared with ~> or by no
   builtin file, definitions without clauses for which the builtin files
   give no equations or that carry the user's maude_kind, definitions
   translated by rules (maude_rule, membership choices), and every name that
   is not a definition (a def parameter). Recursion counts as total, which
   is sound together with termination. *)

open Util.Source
open Il.Ast
open Source

(* Coverage of clause heads (Maranget, "Warnings for pattern matching"). *)

type pat = Any | Con of string * pat list | Opaque

(* The constructors of a column and their argument types; None when the
   values are not given by finitely many constructors (numbers, text,
   records, a family applied to an unknown argument). *)
type constructors = (string * typ list) list option

let case_key mixop = Il.Print.string_of_mixop mixop

let case_types (typ : typ) = match typ.it with TupT fields -> List.map snd fields | _ -> [typ]

let variant cases = Some (List.map (fun (m, (t, _, _), _) -> case_key m, case_types t) cases)

(* A family applied to arguments with variables (fam(tag)) may stand for
   any of its instances; reducing it picks one, so it has no finite
   signature unless the family has a single instance. *)
let open_family source (family : id) args =
  let insts =
    List.concat_map
      (fun def -> match def.it with TypD (id, _, insts) when id.it = family.it -> insts | _ -> [])
      source.defs
  in
  List.length insts > 1 && not (Names.is_empty Il.Free.(free_args args).varid)

let rec signature source depth (typ : typ) : constructors =
  if depth > 8 then None
  else
    match (reduce source typ).it with
    | BoolT -> Some [("true", []); ("false", [])]
    | IterT (t, List) -> Some [("nil", []); ("cons", [t; IterT (t, List) $ typ.at])]
    | IterT (t, List1) -> Some [("cons", [t; IterT (t, List) $ typ.at])]
    | IterT (t, Opt) -> Some [("none", []); ("some", [t])]
    | TupT fields -> Some [("tuple", List.map snd fields)]
    | VarT (family, args) when args <> [] && open_family source family args -> None
    | VarT _ ->
        begin match Il.Eval.reduce_typdef source.env (reduce source typ) with
        | Ok {it = VariantT cases; _} -> variant cases
        | Ok {it = AliasT t; _} -> signature source (depth + 1) t
        | Ok {it = StructT _; _} | Error _ -> None
        end
    | IterT (_, ListN _) | NumT _ | TextT -> None

let signature source typ = signature source 0 typ

let arity source typ key =
  match signature source typ with
  | Some cs -> Option.map List.length (List.assoc_opt key cs)
  | None -> None

(* Every case of the variant sub is a case of the variant super with the
   same payload type and premises: a pattern of sub then denotes the same
   values in super. Otherwise (a smaller payload or more premises, a record)
   an injection in a head is opaque. *)
let same_cases source (sub : typ) (super : typ) =
  match Il.Eval.reduce_typdef source.env (reduce source sub), Il.Eval.reduce_typdef source.env (reduce source super) with
  | Ok {it = VariantT cases; _}, Ok {it = VariantT cases'; _} ->
      List.for_all
        (fun (m, (t, _, prems), _) ->
          List.exists
            (fun (m', (t', _, prems'), _) ->
              Xl.Mixop.eq m m' && Il.Eq.eq_typ t t' && Il.Eq.eq_list Il.Eq.eq_prem prems prems')
            cases')
        cases
  | _ | exception _ -> false

(* An iteration of fresh variables, at any depth, matches every list. *)
let rec fresh_iteration seen (exp : exp) =
  match exp.it with
  | VarE x -> not (List.mem x.it seen)
  | IterE (body, ((List | Opt), bindings)) ->
      fresh_iteration seen body
      && List.for_all (fun (_, (e : exp)) -> match e.it with VarE x -> not (List.mem x.it seen) | _ -> false) bindings
  | _ -> false

(* The alternatives of a head pattern; seen holds the variables of the row
   so far (a repeated variable constrains the value). *)
let rec pattern source seen (exp : exp) : pat list =
  let product exps = List.fold_right (fun e acc ->
      List.concat_map (fun p -> List.map (fun rest -> p :: rest) acc) (pattern source seen e)) exps [[]]
  in
  let rec list = function
    | [] -> [Con ("nil", [])]
    | e :: es ->
        List.concat_map (fun h -> List.map (fun t -> Con ("cons", [h; t])) (list es)) (pattern source seen e)
  in
  match exp.it with
  | (VarE _ | IterE _) when fresh_iteration !seen exp ->
      seen := Names.elements Il.Free.(free_exp exp).varid @ !seen; [Any]
  | IterE ({it = VarE _; _}, (ListN ({it = VarE n; _}, None), [(_, {it = VarE xs; _})]))
    when not (List.mem n.it !seen || List.mem xs.it !seen) ->
      seen := n.it :: xs.it :: !seen; [Any]
  | SubE (inner, sub, super) when same_cases source sub super ->
      begin match pattern source seen inner, signature source sub with
      | [Any], Some cs -> List.map (fun (key, args) -> Con (key, List.map (fun _ -> Any) args)) cs
      | pats, _ -> pats
      end
  | CaseE (m, payload, _) ->
      let key = case_key m in
      let args =
        match payload.it, arity source exp.note key with
        | TupE es, Some n when List.length es = n -> es
        | _, Some 1 -> [payload]
        | TupE es, _ -> es
        | _ -> [payload]
      in
      List.map (fun ps -> Con (key, ps)) (product args)
  | BoolE b -> [Con (string_of_bool b, [])]
  | TupE es -> List.map (fun ps -> Con ("tuple", ps)) (product es)
  | ListE es -> list es
  | OptE None -> [Con ("none", [])]
  | OptE (Some e) -> List.map (fun p -> Con ("some", [p])) (pattern source seen e)
  | CatE ({it = ListE es; _}, rest) ->
      let rec prefix = function
        | [] -> pattern source seen rest
        | e :: es ->
            List.concat_map (fun h -> List.map (fun t -> Con ("cons", [h; t])) (prefix es)) (pattern source seen e)
      in
      prefix es
  | _ -> [Opaque]

(* Whether the rows match every input described by the columns: a column is
   a pattern that the inputs match (Any: every value) and the constructors of
   its type. *)
let rec covers source rows (columns : (pat * constructors) list) =
  match columns with
  | [] -> rows <> []
  | (query, cons) :: rest ->
      let specialize key n =
        List.filter_map
          (function
            | Con (key', ps) :: row when key' = key && List.length ps = n -> Some (ps @ row)
            | Any :: row -> Some (List.init n (fun _ -> Any) @ row)
            | _ -> None)
          rows
      in
      let arguments key n =
        match cons with
        | Some cs ->
            begin match List.assoc_opt key cs with
            | Some ts when List.length ts = n -> List.map (signature source) ts
            | _ -> List.init n (fun _ -> None)
            end
        | None -> List.init n (fun _ -> None)
      in
      match query, cons with
      | Con (key, qs), _ ->
          let n = List.length qs in
          covers source (specialize key n) (List.combine qs (arguments key n) @ rest)
      | Opaque, _ -> false
      | Any, Some [] -> true
      | Any, Some cs
        when List.for_all (fun (key, _) ->
                 List.exists (function Con (key', _) :: _ -> key' = key | _ -> false) rows) cs ->
          List.for_all
            (fun (key, ts) ->
              covers source (specialize key (List.length ts))
                (List.map (fun t -> Any, signature source t) ts @ rest))
            cs
      | Any, _ ->
          covers source (List.filter_map (function Any :: row -> Some row | _ -> None) rows) rest

(* The inputs of a definition, as columns: one list of columns per instance
   of the first parameter whose type is a family applied to earlier
   parameters ($testop_(numtype, testop_(numtype), ...): no inputs for Fnn),
   since the values of that type depend on them. *)

let inputs source (params : param list) =
  let params = List.filter_map (fun p -> match p.it with ExpP (x, t) -> Some (x.it, t) | _ -> None) params in
  let index x = List.find_index (fun (y, _) -> y = x) params in
  let dependent (t : typ) =
    match t.it with
    | VarT (family, args) ->
        let names = List.map (fun a -> match a.it with ExpA {it = VarE x; _} -> index x.it | _ -> None) args in
        let insts =
          List.concat_map
            (fun def -> match def.it with TypD (id, _, insts) when id.it = family.it -> insts | _ -> [])
            source.defs
        in
        if args = [] || List.mem None names || insts = [] then None
        else Some (List.filter_map Fun.id names, insts)
    | _ -> None
  in
  (* A parameter whose type depends on earlier ones has no constructors of
     its own: only the first such parameter is split into the instances of
     its family below; the others must be matched by a wildcard. *)
  let plain =
    List.map (fun (_, t) -> if dependent t = None then Any, signature source t else Any, None) params
  in
  let instance k columns (inst : inst) =
    let InstD (quants, args, deftyp) = inst.it in
    let values =
      match deftyp.it with
      | VariantT cases -> variant cases
      | AliasT t -> signature source t
      | StructT _ -> None
    in
    match () with
    | () when List.length args = List.length columns ->
        let quant x = List.find_map (fun q -> match q.it with ExpP (y, t) when y.it = x -> Some t | _ -> None) quants in
        let column (arg : arg) =
          match arg.it with
          | ExpA {it = VarE x; _} -> Option.map (fun t -> [Any, signature source t]) (quant x.it)
          | ExpA e -> Some (List.map (fun p -> p, None) (pattern source (ref []) e))
          | _ -> None
        in
        let fixed = List.map column args in
        if List.mem None fixed then None
        else
          let product =
            List.fold_right
              (fun alternatives acc -> List.concat_map (fun c -> List.map (fun rest -> c :: rest) acc) alternatives)
              (List.filter_map Fun.id fixed) [[]]
          in
          Some
            (List.map
               (fun fixed ->
                 let fixed = List.combine columns fixed in
                 List.mapi
                   (fun i c ->
                     if i = k then (Any, values)
                     else match List.assoc_opt i fixed with
                       | Some (p, None) -> (p, snd c)
                       | Some column -> column
                       | None -> c)
                   plain)
               product)
    | _ -> None
  in
  let queries =
    match List.find_mapi (fun k (_, t) -> Option.map (fun d -> k, d) (dependent t)) params with
    | Some (k, (columns, insts)) ->
        let queries = List.map (instance k columns) insts in
        if List.mem None queries then [plain] else List.concat (List.filter_map Fun.id queries)
    | None -> [plain]
  in
  (* A parameter typed by a family applied to a call of an earlier one
     (lit_($cunpack(storagetype))) has values only where the call has a
     clause, so the earlier one ranges over the heads of those clauses. *)
  let rec strip (e : exp) = match e.it with SubE (e, _, _) -> strip e | _ -> e in
  List.fold_left
    (fun queries (j, (_, (t : typ))) ->
      match t.it with
      | VarT (_, [{it = ExpA e; _}]) ->
          begin match (strip e).it with
          | CallE (f, [{it = ExpA {it = VarE x; _}; _}]) ->
              begin match index x.it with
              | Some i when i < j ->
                  let heads =
                    List.concat_map
                      (fun def ->
                        match def.it with
                        | DecD (id, _, _, clauses) when id.it = f.it ->
                            List.concat_map
                              (fun (c : clause) ->
                                let DefD (_, args, _, _) = c.it in
                                match List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args with
                                | [e] -> pattern source (ref []) e
                                | _ -> [Any])
                              clauses
                        | _ -> [])
                      source.defs
                  in
                  if heads = [] then queries
                  else
                    List.concat_map
                      (fun q ->
                        match List.nth q i with
                        | Any, cons -> List.map (fun p -> List.mapi (fun k c -> if k = i then (p, cons) else c) q) heads
                        | _ -> [q])
                      queries
              | _ -> queries
              end
          | _ -> queries
          end
      | _ -> queries)
    queries (List.mapi (fun j p -> j, p) params)


let expressions args = List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args

let head_rows source args =
  let seen = ref [] in
  List.fold_right
    (fun e acc -> List.concat_map (fun p -> List.map (fun rest -> p :: rest) acc) (pattern source seen e))
    (expressions args) [[]]

(* Failure points *)

let rank = function `NatT -> 0 | `IntT -> 1 | `RatT -> 2 | `RealT -> 3

let several_cases source (exp : exp) =
  match Il.Eval.reduce_typdef source.env exp.note with
  | Ok {it = VariantT [_]; _} -> false
  | _ -> true

(* A construction of a case with premises (iN: i < 2^N). *)
let checked_case source (exp : exp) =
  match exp.it with
  | CaseE (m, _, Unchecked) ->
      begin match Il.Eval.reduce_typdef source.env (reduce source exp.note) with
      | Ok {it = VariantT cases; _} ->
          List.exists (fun (m', (_, _, prems), _) -> Xl.Mixop.eq m m' && prems <> []) cases
      | _ | exception _ -> false
      end
  | _ -> false

let option source (exp : exp) = match (reduce source exp.note).it with IterT (_, Opt) -> true | _ -> false

let option_field source (exp : exp) =
  match Il.Eval.reduce_typdef source.env (reduce source exp.note) with
  | Ok {it = StructT fields; _} ->
      List.exists (fun (_, (t, _, _), _) -> match (reduce source t).it with IterT (_, Opt) -> true | _ -> false) fields
  | _ | exception _ -> false

let field_premises source (exp : exp) =
  match Il.Eval.reduce_typdef source.env (reduce source exp.note) with
  | Ok {it = StructT fields; _} -> List.exists (fun (_, (_, _, prems), _) -> prems <> []) fields
  | _ | exception _ -> false

(* A divisor that is not 0: a nonzero literal or a power 2^e. *)
let nonzero (exp : exp) =
  match exp.it with
  | NumE (`Nat n | `Int n) -> not (Z.equal n Z.zero)
  | BinE (`PowOp, _, {it = NumE (`Nat two); _}, _) -> Z.equal two (Z.of_int 2)
  | _ -> false

(* The first subexpression of exp that may have no value, with why;
   defined: the expressions known to be numbers. *)
let rec fails source partial defined (exp : exp) =
  let here why = if List.mem (Il.Print.string_of_exp exp) defined then None else Some (why, exp) in
  let sub = fails source partial defined in
  let first exps = List.find_map sub exps in
  let rec path (p : path) =
    match p.it with
    | RootP -> None
    | IdxP (p, e) -> (match path p with None -> (match sub e with None -> Some ("an update path index", e) | r -> r) | r -> r)
    | SliceP (p, e1, e2) -> (match path p with None -> (match first [e1; e2] with None -> Some ("an update path slice", e1) | r -> r) | r -> r)
    | DotP (p, _) -> path p
  in
  let then_ r why = match r with None -> here why | r -> r in
  match exp.it with
  | CallE (id, args) ->
      begin match first (expressions args) with
      | Some r -> Some r
      | None -> if partial id.it then here ("a call of $" ^ id.it) else None
      end
  | IdxE (e1, e2) -> then_ (first [e1; e2]) "an index"
  | SliceE (e1, e2, e3) -> then_ (first [e1; e2; e3]) "a slice"
  | UpdE (e1, p, e2) | ExtE (e1, p, e2) -> (match first [e1; e2] with None -> path p | r -> r)
  | TheE e -> then_ (sub e) "e!"
  | UncaseE (e, _) -> (match sub e with None when several_cases source e -> here "an uncase" | r -> r)
  | CvtE (e, from, into) -> (match sub e with None when rank into < rank from -> here "a narrowing conversion" | r -> r)
  | BinE (op, optyp, e1, e2) ->
      begin match first [e1; e2] with
      | Some r -> Some r
      | None ->
          match op, optyp with
          | (`DivOp | `ModOp), _ when not (nonzero e2) -> here "a division"
          | `SubOp, `NatT -> here "a subtraction on nat"
          | `PowOp, (`IntT | `RatT | `RealT) -> here "a power on int, rat or real"
          | _ -> None
      end
  | CaseE (_, payload, _) when checked_case source exp -> then_ (sub payload) "a construction of a case with premises"
  | CaseE (_, payload, _) -> sub payload
  | IterE (body, (iter, bindings)) ->
      let length = match iter with ListN (n, _) -> [n] | _ -> [] in
      begin match first (length @ List.map snd bindings) with
      | Some r -> Some r
      | None ->
          (* the body is evaluated per element: nothing is known of it *)
          match fails source partial [] body with
          | Some r -> Some r
          | None ->
              match iter, bindings with
              | ListN _, _ :: _ -> here "an iteration of a given length"
              | _, _ :: _ :: _ -> here "an iteration over several lists"
              | _ -> None
      end
  | CatE (e1, e2) ->
      begin match first [e1; e2] with
      | None when option source exp && not (e1.it = OptE None || e2.it = OptE None) -> here "a concatenation of options"
      | r -> r
      end
  | CompE (e1, e2) -> (match first [e1; e2] with None when option_field source exp -> here "a composition with an option field" | r -> r)
  | UnE (_, _, e) | ProjE (e, _) | DotE (e, _) | LiftE e | LenE e | SubE (e, _, _) -> sub e
  | OptE (Some e) -> sub e
  | CmpE (_, _, e1, e2) | MemE (e1, e2) -> first [e1; e2]
  | TupE es | ListE es -> first es
  | StrE (fields, _) ->
      begin match first (List.map snd fields) with
      | None when field_premises source exp -> here "a record with field premises"
      | r -> r
      end
  | VarE _ | BoolE _ | NumE _ | TextE _ | OptE None -> None

(* Safe premises *)

(* A pattern that matches every value: distinct fresh variables, tuples and
   identity iterations; an injection matches only the smaller type. *)
let irrefutable ?source bound (exp : exp) =
  let single (e : exp) m =
    match source with
    | None -> false
    | Some source ->
        match Il.Eval.reduce_typdef source.env (reduce source e.note) with
        | Ok {it = VariantT [(m', (_, _, []), _)]; _} -> Xl.Mixop.eq m m'
        | _ | exception _ -> false
  in
  let seen = ref [] in
  let fresh x = not (Names.mem x bound || List.mem x !seen) && (seen := x :: !seen; true) in
  let rec go (e : exp) =
    match e.it with
    | VarE x -> fresh x.it
    | TupE es -> List.for_all go es
    | IterE ({it = VarE x; _}, ((List | Opt), [(x', {it = VarE xs; _})])) when x.it = x'.it -> fresh xs.it
    (* the only case of its type, without premises (FUNC x local* expr) *)
    | CaseE (m, payload, _) when single e m -> go payload
    | _ -> false
  in
  go exp

let rec safe source partial defined bound (prem : prem) =
  let defined_exp e = fails source partial defined e = None in
  match prem.it with
  | ElsePr -> true
  | IfPr {it = CmpE (`EqOp, _, lhs, rhs); _} when irrefutable ~source bound lhs -> defined_exp rhs
  | IfPr {it = CmpE (`EqOp, _, lhs, rhs); _} when irrefutable ~source bound rhs -> defined_exp lhs
  | LetPr (_, lhs, rhs) when irrefutable ~source bound lhs -> defined_exp rhs
  | IterPr (inner, ((List | Opt), [(x, generator)])) ->
      (* the element x comes from the generator, which must be defined *)
      defined_exp generator && safe source partial [] (Names.add x.it bound) inner
  | IfPr _ | LetPr _ | RulePr _ | IterPr _ -> false

(* The operands of the order comparisons of a condition that held. *)
let rec numbers (exp : exp) =
  match exp.it with
  | CmpE ((`LtOp | `LeOp | `GtOp | `GeOp), _, a, b) -> [Il.Print.string_of_exp a; Il.Print.string_of_exp b]
  | BinE (`AndOp, _, a, b) -> numbers a @ numbers b
  | _ -> []

(* A clause, premise by premise: whether every premise is safe, and the
   expressions known to be numbers after them. *)
let clause_walk source partial (clause : clause) =
  let DefD (_, args, _, prems) = clause.it in
  List.fold_left
    (fun (all_safe, defined, bound) (prem : prem) ->
      let ok = safe source partial defined bound prem in
      let defined = match prem.it with IfPr c -> numbers c @ defined | _ -> defined in
      all_safe && ok, defined, Names.union bound Il.Free.(free_prem prem).varid)
    (true, [], Il.Free.(free_args args).varid) prems

(* The judgement *)

type verdict =
  | Total
  | Result of string  (* a result may have no value *)
  | Uncovered of string  (* the clause heads with safe premises leave inputs uncovered *)

(* The clauses grouped by head, in order. *)
let groups (clauses : clause list) =
  let head (c : clause) = let DefD (_, args, _, _) = c.it in Il.Print.string_of_args args in
  List.fold_left
    (fun acc c ->
      match List.assoc_opt (head c) acc with
      | Some cs -> (head c, cs @ [c]) :: List.remove_assoc (head c) acc
      | None -> (head c, [c]) :: acc)
    [] clauses
  |> List.rev

let judge source partial (params : param list) (clauses : clause list) =
  if clauses = [] then Result "it has no clause, and no builtin file gives it equations"
  else
    let walks = List.map (fun c -> c, clause_walk source partial c) clauses in
    let result =
      List.find_map
        (fun ((clause : clause), (_, defined, _)) ->
          let DefD (_, _, rhs, _) = clause.it in
          fails source partial defined rhs)
        walks
    in
    match result with
    | Some (why, (e : exp)) -> Result ("its result may have no value: " ^ why ^ " at " ^ region_string e.at)
    | None ->
        let covering (_, group) =
          List.exists (fun c -> let all_safe, _, _ = List.assq c walks in all_safe) group
        in
        let rows =
          List.concat_map
            (fun ((_, group) as g) ->
              if covering g then let DefD (_, args, _, _) = (List.hd group).it in head_rows source args else [])
            (groups clauses)
        in
        if List.for_all (covers source rows) (inputs source params) then Total
        else Uncovered "its clauses with premises that cannot fail do not cover every input"

(* The operator of a builtin (Prescan.builtin_name in the translator). *)
let operator name =
  String.map (function ('a'..'z' | 'A'..'Z' | '0'..'9' | '-') as c -> c | _ -> '-') name
  |> String.lowercase_ascii

(* Whether the builtin files give a definition's operator equations
   (implemented: the operators they give equations). *)
let implemented implemented name =
  List.mem (operator name) implemented || List.mem ("spectec-" ^ operator name) implemented

(* builtins: the operators of the builtin files, with whether each is
   partial (~>). *)
let analyze ~builtins ~implemented:equations source =
  let defs = definitions source in
  let hinted name hint = has hint (definition_hints source name) in
  let request name =
    hinted name "maude_rule"
    || List.exists (fun (id, _, clauses) -> id.it = name && List.exists Rewrites.choice clauses) defs
  in
  let params_of name =
    List.find_map
      (fun def -> match def.it with DecD (id, params, _, _) when id.it = name -> Some params | _ -> None)
      source.defs
    |> Option.value ~default:[]
  in
  let clauses_of name =
    List.find_map (fun (id, _, clauses) -> if id.it = name then Some clauses else None) defs
    |> Option.value ~default:[]
  in
  let known name = List.exists (fun (id, _, _) -> id.it = name) defs in
  let hand name = hinted name "builtin" || (clauses_of name = [] && implemented equations name) in
  let table = Hashtbl.create 64 in
  let base name =
    not (known name)  (* a def parameter *)
    || request name
    || (hinted name "builtin"
        && (match List.assoc_opt (operator name) builtins with Some partial -> partial | None -> true))
    || (hand name && not (hinted name "builtin") && hinted name "maude_kind")
  in
  let partial name = base name || Hashtbl.mem table name in
  let judged = List.filter (fun (id, _, _) -> not (hand id.it || request id.it)) defs in
  let rec fix () =
    let changed = ref false in
    List.iter
      (fun (id, _, clauses) ->
        if not (Hashtbl.mem table id.it) then
          match judge source partial (params_of id.it) clauses with
          | Total -> ()
          | verdict -> Hashtbl.replace table id.it verdict; changed := true)
      judged;
    if !changed then fix ()
  in
  fix ();
  (* The translation takes no maude_kind on a definition with def
     parameters; such a definition is reported instead. *)
  let higher name = List.exists (fun p -> match p.it with DefP _ -> true | _ -> false) (params_of name) in
  let results, notes =
  List.fold_right
    (fun (id, _, _) (results, notes) ->
      match Hashtbl.find_opt table id.it with
      | Some (Result why | Uncovered why) when higher id.it ->
          results, ("$" ^ id.it ^ " may have no result (" ^ why ^ "), but takes def parameters, so it stays ->") :: notes
      | Some (Result why | Uncovered why) ->
          {target = Definition id.it; hint = "maude_kind"; status = Proven;
           reason = "the analysis does not show that every input has a result: " ^ why} :: results, notes
      | Some Total | None -> results, notes)
    judged ([], [])
  in
  results, notes, partial
