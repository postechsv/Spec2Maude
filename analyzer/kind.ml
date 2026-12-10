(* maude_kind.

   A definition is declared with ~> when some input of its declared types
   may have no result (Maude manual §3.5, §4.7: with ->, a call with no
   equation, or one whose equation gives an error term, has a sort but no
   value of it). The analysis is a may analysis, solved to a fixpoint: a
   definition may have no result when

   - the heads of its clauses whose premises cannot fail do not cover every
     input of the parameter types ($signif: 32 and 64 only; $free_instr: no
     clause for FRAME_). An otherwise clause covers its head;
   - a clause's result may have no value: an index, slice or update path
     out of range, e!, an uncase of a type with several cases, a narrowing
     conversion, a division by a value that may be 0, a subtraction on nat,
     an iteration of a given length or over several lists, or a call of a
     definition that may have no result.

   A value built by a case with premises (iN: i < 2^N) is not counted: the
   translator checks those premises itself and then declares the definition
   with ~> (Def case_checks).

   A premise can fail unless it binds fresh variables to an expression that
   has a value. Builtins (hint(builtin)) and definitions without clauses
   that the builtin Maude files give equations ($utf8) are implemented by
   hand there, with the user's maude_kind. A definition without clauses
   and without equations ($s33_to_u32) has no result at all. Definitions
   evaluated by rewriting (maude_rule, membership choices) are requests and
   get none. *)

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

let rec signature source depth (typ : typ) : constructors =
  if depth > 8 then None
  else
    match (reduce source typ).it with
    | BoolT -> Some [("true", []); ("false", [])]
    | IterT (t, List) -> Some [("nil", []); ("cons", [t; IterT (t, List) $ typ.at])]
    | IterT (t, List1) -> Some [("cons", [t; IterT (t, List) $ typ.at])]
    | IterT (t, Opt) -> Some [("none", []); ("some", [t])]
    | TupT fields -> Some [("tuple", List.map snd fields)]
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
  | SubE (inner, sub, _) ->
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
  let plain = List.map (fun (_, t) -> Any, signature source t) params in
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

(* Failure of expressions and premises, under the facts known where the
   expression is evaluated (Arith): a conversion to nat of a value that is
   at least 0, a nat subtraction of no more than the minuend, a division by
   a value that is not 0, an index below a known length, and a
   subexpression of a condition that held, all have values. *)

let rank = function `NatT -> 0 | `IntT -> 1 | `RatT -> 2 | `RealT -> 3

let several_cases source (exp : exp) =
  match Il.Eval.reduce_typdef source.env exp.note with
  | Ok {it = VariantT [_]; _} -> false
  | _ -> true

(* A call of a definition evaluates when its arguments are numbers
   ($sizenn(I32) = 32), so its range is known. *)
let evaluated source _facts (exp : exp) =
  match Il.Eval.reduce_exp source.env exp with
  | Ok {it = NumE (`Nat n | `Int n); _} -> Some (Arith.exact (Arith.num n))
  | _ -> None
  | exception _ -> None

(* What a call has: whether it may have no result, and the range of its
   values when it has one. *)
type calls =
  { partial : Arith.facts -> string -> arg list -> bool
  ; range : Arith.facts -> exp -> Arith.range option }

let nonzero call facts (exp : exp) =
  let zero = Arith.num Z.zero in
  let r = Arith.range facts call exp in
  List.exists (Arith.lt_lin zero) r.los || List.exists (fun h -> Arith.lt_lin h zero) r.his
  || Arith.holds facts call `NeOp exp (NumE (`Nat Z.zero) $$ exp.at % exp.note)

(* The first subexpression of exp that may have no value, with why. *)
let rec fails source calls facts (exp : exp) =
  let here why = if Arith.defined facts exp then None else Some (why, exp) in
  let first exps = List.find_map (fails source calls facts) exps in
  let call = calls.range in
  let rec path (p : path) =
    match p.it with
    | RootP -> None
    | IdxP _ | SliceP _ -> here "an update path index"
    | DotP (p, _) -> path p
  in
  match exp.it with
  | CallE (id, args) ->
      begin match first (List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args) with
      | Some r -> Some r
      | None -> if calls.partial facts id.it args then here ("a call of $" ^ id.it) else None
      end
  | IdxE (e1, e2) ->
      begin match first [e1; e2] with
      | Some r -> Some r
      | None ->
          let length = LenE e1 $$ e1.at % (NumT `NatT $ e1.at) in
          if Arith.holds facts call `GeOp e2 (NumE (`Nat Z.zero) $$ e2.at % e2.note)
             && Arith.holds facts call `LtOp e2 length
          then None
          else here "an index"
      end
  | SliceE (e1, e2, e3) -> (match first [e1; e2; e3] with None -> here "a slice" | r -> r)
  | UpdE (e1, p, e2) | ExtE (e1, p, e2) ->
      (match first [e1; e2] with None -> path p | r -> r)
  | TheE e -> (match fails source calls facts e with None -> here "e!" | r -> r)
  | UncaseE (e, _) ->
      (match fails source calls facts e with None when several_cases source e -> here "an uncase" | r -> r)
  | CvtE (e, from, into) ->
      begin match fails source calls facts e with
      | Some r -> Some r
      | None when rank into >= rank from -> None
      | None when into = `NatT && from = `IntT
                  && Arith.holds facts call `GeOp e (NumE (`Int Z.zero) $$ e.at % e.note) -> None
      | None -> here "a narrowing conversion"
      end
  | BinE (op, optyp, e1, e2) ->
      begin match first [e1; e2] with
      | Some r -> Some r
      | None ->
          match op, optyp with
          | (`DivOp | `ModOp), _ when not (nonzero call facts e2) -> here "a division"
          | `SubOp, `NatT when not (Arith.holds facts call `LeOp e2 e1) -> here "a subtraction on nat"
          (* Maude's _^_ takes a Nat exponent *)
          | `PowOp, (`IntT | `RatT | `RealT)
            when not (Arith.holds facts call `GeOp e2 (NumE (`Int Z.zero) $$ e2.at % e2.note)) ->
              here "a power with an exponent that may be negative"
          | _ -> None
      end
  | CaseE (_, payload, _) -> fails source calls facts payload
  | IterE (body, (iter, bindings)) ->
      begin match first (List.map snd bindings) with
      | Some r -> Some r
      | None ->
          (* the body is evaluated per element: facts of the names it binds go *)
          match fails source calls (Arith.forget facts (List.map (fun (x, _) -> x.it) bindings)) body with
          | Some r -> Some r
          | None ->
              match iter, bindings with
              | ListN _, _ :: _ -> here "an iteration of a given length"
              | _, _ :: _ :: _ -> here "an iteration over several lists"
              | _ -> None
      end
  | UnE (_, _, e) | ProjE (e, _) | DotE (e, _) | LiftE e | LenE e | SubE (e, _, _) -> fails source calls facts e
  | OptE (Some e) -> fails source calls facts e
  | CmpE (_, _, e1, e2) | CompE (e1, e2) | MemE (e1, e2) | CatE (e1, e2) -> first [e1; e2]
  | TupE es | ListE es -> first es
  | StrE (fields, _) -> first (List.map snd fields)
  | VarE _ | BoolE _ | NumE _ | TextE _ | OptE None -> None

(* A pattern that binds only fresh variables matches every value. *)
let rec irrefutable bound (exp : exp) =
  match exp.it with
  | VarE x -> not (Names.mem x.it bound)
  | TupE es -> List.for_all (irrefutable bound) es
  | IterE ({it = VarE _; _}, ((List | Opt), [(_, {it = VarE xs; _})])) -> not (Names.mem xs.it bound)
  | SubE (e, _, _) -> irrefutable bound e
  | _ -> false

(* Why a premise may fail, unless it binds fresh variables to an expression
   that has a value. *)
let rec premise_fails source calls facts bound (prem : prem) =
  match prem.it with
  | IfPr {it = CmpE (`EqOp, _, lhs, rhs); _} when irrefutable bound lhs ->
      Option.map fst (fails source calls facts rhs)
  | IfPr {it = CmpE (`EqOp, _, lhs, rhs); _} when irrefutable bound rhs ->
      Option.map fst (fails source calls facts lhs)
  | LetPr (_, lhs, rhs) when irrefutable bound lhs -> Option.map fst (fails source calls facts rhs)
  | IfPr _ | LetPr _ -> Some "a condition"
  | RulePr (id, _, _, _) -> Some ("a premise on " ^ id.it)
  | IterPr (_, ((ListN _ | List1), _)) -> Some "an iteration of a given length"
  | IterPr (_, (_, _ :: _ :: _)) -> Some "an iteration over several lists"
  | IterPr (inner, _) -> premise_fails source calls facts bound inner
  | ElsePr -> None

let expressions args = List.filter_map (fun a -> match a.it with ExpA e -> Some e | _ -> None) args

let head_rows source args =
  let seen = ref [] in
  List.fold_right
    (fun e acc -> List.concat_map (fun p -> List.map (fun rest -> p :: rest) acc) (pattern source seen e))
    (expressions args) [[]]

(* Facts of values. *)

(* The facts that a value of typ gives: a one-field case with premises
   (uN(N): i <= 2^N - 1) bounds the field of exp. *)
let rec type_facts source facts (exp : exp) (typ : typ) depth =
  if depth > 4 then facts
  else
    match Il.Eval.reduce_typdef source.env (reduce source typ) with
    | Ok {it = VariantT [(m, ({it = TupT [(field, ftyp)]; _} as t, _, prems), _)]; _} ->
        let proj = ProjE (UncaseE (exp, m) $$ exp.at % t, 0) $$ exp.at % ftyp in
        let s = Il.Subst.add_varid Il.Subst.empty field proj in
        let facts =
          List.fold_left
            (fun facts (p : prem) ->
              match p.it with
              | IfPr c -> Arith.assume facts (evaluated source) (Il.Subst.subst_exp s c)
              | _ -> facts)
            facts prems
        in
        type_facts source facts proj ftyp (depth + 1)
    | Ok {it = AliasT t; _} -> type_facts source facts exp t (depth + 1)
    | _ | exception _ -> facts

(* The variables of a head, with their types. *)
let rec head_vars (exp : exp) =
  match exp.it with
  | VarE _ -> [exp]
  | SubE (e, _, _) | CaseE (_, e, _) | OptE (Some e) -> head_vars e
  | TupE es | ListE es -> List.concat_map head_vars es
  | CatE (a, b) -> head_vars a @ head_vars b
  | _ -> []

(* The premises of a case pattern hold of its fields ($sz: 8, 16, 32 or 64;
   EXTEND sz of unop_(Inn): sz < $sizenn(Inn)). *)
let case_facts source facts (exp : exp) =
  match exp.it with
  | CaseE (m, payload, _) ->
      begin match Il.Eval.reduce_typdef source.env (reduce source exp.note) with
      | Ok {it = VariantT cases; _} ->
          begin match
            List.find_opt (fun (m', _, _) -> Il.Print.string_of_mixop m' = Il.Print.string_of_mixop m) cases
          with
          | Some (_, ({it = TupT fields; _}, _, prems), _) ->
              let parts = match payload.it with TupE es -> es | _ -> [payload] in
              if List.length parts <> List.length fields then facts
              else
                let s =
                  List.fold_left2 (fun s (x, _) part -> Il.Subst.add_varid s x part) Il.Subst.empty fields parts
                in
                List.fold_left
                  (fun facts (p : prem) ->
                    match p.it with
                    | IfPr c ->
                        let c = Il.Subst.subst_exp s c in
                        let c = match Il.Eval.reduce_exp source.env c with Ok c | Error c -> c | exception _ -> c in
                        Arith.assume facts (evaluated source) c
                    | _ -> facts)
                  facts prems
          | _ -> facts
          end
      | _ | exception _ -> facts
      end
  | _ -> facts

let rec head_patterns (exp : exp) =
  exp
  :: (match exp.it with
     | SubE (e, _, _) | CaseE (_, e, _) | OptE (Some e) -> head_patterns e
     | TupE es | ListE es -> List.concat_map head_patterns es
     | CatE (a, b) -> head_patterns a @ head_patterns b
     | _ -> [])

let head_facts source args =
  List.fold_left
    (fun facts (p : exp) ->
      match p.it with
      | VarE _ -> type_facts source facts p p.note 0
      | CaseE _ -> case_facts source facts p
      | _ -> facts)
    Arith.none (List.concat_map head_patterns (expressions args))

(* A literal of a head: n, or a one-field case of n (`%`_iN(0)). *)
let literal (exp : exp) =
  match exp.it with
  | NumE (`Nat n) -> Some (fun (e : exp) -> e, n)
  | CaseE (m, {it = TupE [{it = NumE (`Nat n); _}]; _}, _) | CaseE (m, {it = NumE (`Nat n); _}, _) ->
      Some (fun (e : exp) ->
          ProjE (UncaseE (e, m) $$ e.at % (TupT [] $ e.at), 0) $$ e.at % (NumT `NatT $ e.at), n)
  | _ -> None

(* An earlier clause without premises whose head differs from args only by
   a literal where args has a variable takes the inputs with that literal
   ($idiv_(N, U, i_1, 0) before $idiv_(N, U, i_1, i_2): i_2 is not 0). *)
let literal_facts facts earlier args =
  let es = expressions args in
  List.fold_left
    (fun facts (other : clause) ->
      let DefD (_, args', _, prems') = other.it in
      let es' = expressions args' in
      if prems' <> [] || List.length es' <> List.length es then facts
      else
        let diffs =
          List.filter_map
            (fun (e', (e : exp)) ->
              if Il.Print.string_of_exp e' = Il.Print.string_of_exp e then None
              else Some (literal e', e))
            (List.combine es' es)
        in
        match diffs with
        | [(Some lit, ({it = VarE _; _} as x))] ->
            let e, n = lit x in
            begin match Arith.key e with
            | Some k -> { facts with Arith.differs = (k, n) :: facts.Arith.differs }
            | None -> facts
            end
        | _ -> facts)
    facts earlier

(* The walk over clauses: which inputs reach each clause and under which
   facts its result is evaluated. An otherwise clause, like Maude [owise],
   takes every input that no earlier clause takes, also one whose earlier
   condition has no value. *)

type reach =
  | Holds of Arith.facts  (* every input reaching the clause *)
  | Split of Arith.facts * Arith.facts  (* a condition with a value: inputs where it holds, the rest *)
  | Partial of Arith.facts  (* some inputs *)
  | Never

let premises source calls facts bound (prems : prem list) =
  let call = calls.range in
  let step (state, bound) (prem : prem) =
    let inside = match state with Holds f | Split (f, _) | Partial f -> f | Never -> facts in
    let continue f = match state with
      | Holds _ -> Holds f | Split (_, rest) -> Split (f, rest) | Partial _ -> Partial f | Never -> Never
    in
    let bound' = Names.union bound Il.Free.(free_prem prem).varid in
    let next =
      match state, prem.it with
      | Never, _ -> Never
      | _, ElsePr -> state
      | _, IfPr ({it = CmpE (_, _, _, _) | BinE ((`AndOp | `OrOp), _, _, _) | BoolE _; _} as c)
        when not (match c.it with
                  | CmpE (`EqOp, _, l, r) -> irrefutable bound l || irrefutable bound r
                  | _ -> false) ->
          if fails source calls inside c <> None then
            (match state with Holds f | Split (f, _) | Partial f -> Partial (Arith.assume f call c) | Never -> Never)
          else
            let rec sure f (c : exp) =
              match c.it with
              | BoolE b -> b
              | CmpE (op, _, a, b) -> Arith.holds f call op a b
              | BinE (`AndOp, _, a, b) -> sure f a && sure f b
              | BinE (`OrOp, _, a, b) -> sure f a || sure f b
              | _ -> false
            in
            let rec never f (c : exp) =
              match c.it with
              | BoolE b -> not b
              | CmpE (op, _, a, b) -> Arith.holds f call (Arith.negate op) a b
              | BinE (`AndOp, _, a, b) -> never f a || never f b
              | BinE (`OrOp, _, a, b) -> never f a && never f b
              | _ -> false
            in
            (* conjuncts that surely hold are dropped *)
            let rec simplify (c : exp) =
              match c.it with
              | BinE (`AndOp, _, a, b) when sure inside a -> simplify b
              | BinE (`AndOp, _, a, b) when sure inside b -> simplify a
              | _ -> c
            in
            if sure inside c then continue (Arith.assume inside call c)
            else if never inside c then Never
            else begin
              match state, (simplify c).it with
              | Holds f, CmpE _ -> Split (Arith.assume f call c, Arith.assume_not f call (simplify c))
              | (Holds f | Split (f, _) | Partial f), _ -> Partial (Arith.assume f call c)
              | Never, _ -> Never
            end
      | _, (LetPr (_, ({it = VarE _; _} as x), e) | IfPr {it = CmpE (`EqOp, _, ({it = VarE _; _} as x), e); _})
        when irrefutable bound x && fails source calls inside e = None ->
          let f = Arith.assume inside call (CmpE (`EqOp, `NatT, x, e) $$ prem.at % (BoolT $ prem.at)) in
          continue f
      | _ ->
          if premise_fails source calls inside bound prem = None then state
          else (match state with Holds f | Split (f, _) | Partial f -> Partial f | Never -> Never)
    in
    next, bound'
  in
  fst (List.fold_left step (Holds facts, bound) prems)

(* The variables of a clause that its head does not bind. *)
let locals (clause : clause) =
  let DefD (quants, args, rhs, prems) = clause.it in
  let rec lets (prem : prem) =
    match prem.it with
    | LetPr (qs, _, _) -> Il.Free.(bound_quants qs).varid
    | IterPr (p, _) -> lets p
    | _ -> Names.empty
  in
  List.fold_left (fun ns p -> Names.union ns (lets p))
    (Names.union Il.Free.(bound_quants quants).varid Il.Free.(free_exp rhs ++ free_prems prems).varid)
    prems
  |> fun ns -> Names.elements (Names.diff ns Il.Free.(free_args args).varid)

type outcome =
  { covered : bool
  ; failure : (string * exp) option
  ; values : (Arith.facts * exp) list  (* the results of the clauses reached, with their facts *) }

(* Each entry is a clause with the condition its head adds (a literal of
   the call), already instantiated. *)
let walk source calls facts (entries : ((exp * Z.t) option * clause) list) =
  let call = calls.range in
  let values = ref [] in
  let rec go facts failure = function
    | _ when Arith.contradictory facts -> { covered = true; failure; values = !values }
    | [] -> { covered = false; failure; values = !values }
    | (head, (clause : clause)) :: rest ->
        let DefD (_, args, rhs, prems) = clause.it in
        let inside, outside =
          match head with
          | None -> facts, None
          | Some (e, n) ->
              let lit = NumE (`Nat n) $$ e.at % e.note in
              Arith.bound facts call `EqOp e lit, Some (Arith.bound facts call `NeOp e lit)
        in
        let bound = Il.Free.(free_args args).varid in
        let check f failure =
          values := (f, rhs) :: !values;
          match failure with
          | Some _ -> failure
          | None -> fails source calls f rhs
        in
        match premises source calls inside bound prems with
        | Never -> go facts failure rest
        | Holds f ->
            let failure = check f failure in
            (match outside with
             | None -> { covered = true; failure; values = !values }
             | Some out -> go out failure rest)
        | Split (f, rest_facts) ->
            let failure = check f failure in
            (* the facts left say nothing of the clause's own variables *)
            let rest_facts = Arith.forget rest_facts (locals clause) in
            go (match outside with None -> rest_facts | Some _ -> facts) failure rest
        | Partial f -> go facts (check f failure) rest
  in
  go facts None entries

(* Instances of the finite-valued variables of a clause (Inn: I32, I64),
   at most 64. *)
let instances source (clause : clause) =
  let DefD (_, args, _, _) = clause.it in
  let vars =
    List.sort_uniq compare
      (List.filter_map
         (fun (x : exp) ->
           match x.it, signature source x.note with
           | VarE id, Some cs when cs <> [] && List.length cs <= 8 && List.for_all (fun (_, ts) -> ts = []) cs ->
               Some (id.it, x.note)
           | _ -> None)
         (List.concat_map head_vars (expressions args)))
  in
  let values (typ : typ) =
    match Il.Eval.reduce_typdef source.env (reduce source typ) with
    | Ok {it = VariantT cases; _} ->
        List.map (fun (m, (t, _, _), _) -> CaseE (m, TupE [] $$ typ.at % t, Checked) $$ typ.at % typ) cases
    | _ -> []
  in
  let substs =
    List.fold_left
      (fun acc (x, typ) ->
        List.concat_map (fun s -> List.map (fun v -> Il.Subst.add_varid s (x $ no_region) v) (values typ)) acc)
      [Il.Subst.empty] vars
  in
  if vars = [] || List.length substs > 64 then None
  else
    Some
      (List.map
         (fun s ->
           let DefD (quants, args, rhs, prems) = clause.it in
           { clause with it = DefD (quants, Il.Subst.subst_args s args, Il.Subst.subst_exp s rhs, Il.Subst.subst_prems s prems) })
         substs)

type verdict =
  | Total
  | Result of string  (* a result may have no value *)
  | Uncovered of string  (* the clause heads with results leave inputs uncovered *)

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
  |> List.sort_uniq (fun (h, _) (h', _) -> compare h h')
  |> List.sort
       (fun (_, c) (_, c') ->
         compare (List.find_index (( == ) (List.hd c)) clauses) (List.find_index (( == ) (List.hd c')) clauses))

(* A group of clauses: its outcome, retried on instances of its finite-valued
   variables when it fails as it is. *)
let judge_group source calls earlier (group : clause list) =
  let once group =
    let first = List.hd group in
    let DefD (_, args, _, _) = first.it in
    let facts = literal_facts (head_facts source args) earlier args in
    walk source calls facts (List.map (fun c -> None, c) group)
  in
  let plain = once group in
  if plain.covered && plain.failure = None then plain
  else
    match instances source (List.hd group) with
    | None -> plain
    | Some _ ->
        let insts = List.map (fun c -> Option.get (instances source c)) group in
        let per = List.init (List.length (List.hd insts)) (fun i -> List.map (fun is -> List.nth is i) insts) in
        let outcomes = List.map once per in
        if List.for_all (fun o -> o.covered && o.failure = None) outcomes then { plain with covered = true; failure = None }
        else
          { plain with
            covered = plain.covered || List.for_all (fun o -> o.covered) outcomes
          ; failure = (if plain.failure = None || List.for_all (fun o -> o.failure = None) outcomes then None else plain.failure) }

let judge source calls (params : param list) (clauses : clause list) =
  if clauses = [] then Result "it has no clause, and no builtin file gives it equations"
  else
    let gs = groups clauses in
    let earlier group = List.filter (fun c -> List.find_index (( == ) c) clauses < List.find_index (( == ) (List.hd group)) clauses) clauses in
    let outcomes = List.map (fun (_, g) -> g, judge_group source calls (earlier g) g) gs in
    match List.find_map (fun (_, o) -> o.failure) outcomes with
    | Some (why, (e : exp)) -> Result ("its result may have no value: " ^ why ^ " at " ^ region_string e.at)
    | None ->
        let rows =
          List.concat_map
            (fun (g, o) -> if o.covered then let DefD (_, args, _, _) = (List.hd g).it in head_rows source args else [])
            outcomes
        in
        if List.for_all (covers source rows) (inputs source params) then Total
        else
          let failing =
            List.find_map
              (fun (clause : clause) ->
                let DefD (_, args, _, prems) = clause.it in
                let bound = ref Il.Free.(free_args args).varid in
                List.find_map
                  (fun prem ->
                    let r = premise_fails source calls Arith.none !bound prem in
                    bound := Names.union !bound Il.Free.(free_prem prem).varid;
                    Option.map (fun why -> why ^ " at " ^ region_string prem.at) r)
                  prems)
              clauses
          in
          Uncovered ("its clauses without failing premises do not cover every input"
                     ^ match failing with Some why -> " (" ^ why ^ " may fail)" | None -> "")

let rec closed = function Opaque -> false | Any -> true | Con (_, ps) -> List.for_all closed ps

(* The columns of a call: a constructor argument takes only its value, an
   argument injected from a subtype only values of that subtype ($size(Inn)
   for $size(valtype)). *)
let call_columns source (params : param list) args =
  let params = List.filter (fun p -> match p.it with ExpP _ -> true | _ -> false) params in
  let args = expressions args in
  if List.length params <> List.length args then None
  else
    Some
      (List.map
         (fun (arg : exp) ->
           match arg.it, pattern source (ref []) arg with
           | SubE (_, sub, _), _ -> Some (Any, signature source sub)
           | _, [p] when closed p -> Some (p, None)
           | _ -> None)
         args)

(* Call-site instances: the clauses of a definition matched against the
   arguments of a call. A head variable takes its argument; a constructor
   must be the argument's; a literal against a variable argument is a
   condition on it ($idiv_(N, U, i_1, 0)). *)
exception Unknown

let rec strip_sub (exp : exp) = match exp.it with SubE (e, _, _) -> strip_sub e | _ -> exp

let fresh = ref 0

let instantiate (clause : clause) (args : arg list) =
  let DefD (quants, pats, rhs, prems) = clause.it in
  let lit = ref None in
  let rec bind s (p : exp) (a : exp) =
    match p.it, a.it with
    (* a subtype pattern takes only an argument known to be of the subtype *)
    | SubE (p', t, _), SubE (a', t', _) when Il.Print.string_of_typ t = Il.Print.string_of_typ t' -> bind s p' a'
    | SubE _, _ -> raise Unknown
    | _ -> bind_plain s p (strip_sub a)
  and bind_plain s (p : exp) (a : exp) =
    match p.it, a.it with
    | VarE x, _ when not (Il.Subst.mem_varid s x) -> Il.Subst.add_varid s x a
    | VarE x, _ ->
        if Il.Print.string_of_exp (Il.Subst.subst_exp s (VarE x $$ p.at % p.note)) = Il.Print.string_of_exp a then s
        else raise Unknown
    | CaseE (m, pp, _), CaseE (m', ap, _) ->
        if Il.Print.string_of_mixop m <> Il.Print.string_of_mixop m' then raise Not_found
        else bind s pp ap
    | TupE ps, TupE as_ when List.length ps = List.length as_ -> List.fold_left2 bind s ps as_
    | NumE n, NumE n' -> if n = n' then s else raise Not_found
    | BoolE b, BoolE b' -> if b = b' then s else raise Not_found
    | _, _ ->
        match literal p, Arith.key a with
        | Some l, Some _ when !lit = None -> lit := Some (l a); s
        | _ -> if Il.Print.string_of_exp p = Il.Print.string_of_exp a then s else raise Unknown
  in
  let bind_arg s (p : arg) (a : arg) =
    match p.it, a.it with
    | ExpA p, ExpA a -> bind s p a
    | TypA {it = VarT (x, []); _}, TypA t -> Il.Subst.add_typid s x t
    | _ -> s
  in
  match List.fold_left2 bind_arg Il.Subst.empty pats args with
  | exception Not_found -> None
  | exception Invalid_argument _ -> raise Unknown
  | s ->
      (* the variables of the clause that the head does not bind get fresh
         names (x#n cannot be a source name), let binders included *)
      let s =
        List.fold_left
          (fun s x ->
            incr fresh;
            Il.Subst.add_varid s (x $ no_region)
              (VarE ((x ^ "#" ^ string_of_int !fresh) $ no_region) $$ no_region % (BoolT $ no_region)))
          s (locals clause)
      in
      let rec unlet (prem : prem) =
        match prem.it with
        | LetPr (_, e1, e2) -> { prem with it = LetPr ([], e1, e2) }
        | IterPr (p, ie) -> { prem with it = IterPr (unlet p, ie) }
        | _ -> prem
      in
      let prems = Il.Subst.subst_prems s (List.map unlet prems) in
      Some (!lit, { clause with it = DefD (quants, Il.Subst.subst_args s pats, Il.Subst.subst_exp s rhs, prems) })

(* The operator of a builtin (Prescan.builtin_name in the translator). *)
let operator name =
  String.map (function ('a'..'z' | 'A'..'Z' | '0'..'9' | '-') as c -> c | _ -> '-') name
  |> String.lowercase_ascii

(* Whether the builtin files give a definition's operator equations
   (implemented: the operators they give equations). *)
let implemented implemented name =
  List.mem (operator name) implemented || List.mem ("spectec-" ^ operator name) implemented

(* builtins: the operators of the builtin files, with whether each is
   partial (~>); memberships: where the partial ones have results. *)
let analyze ~builtins ~memberships ~implemented:equations source =
  let defs = definitions source in
  let hinted name hint = has hint (definition_hints source name) in
  let request name =
    hinted name "maude_rule"
    || List.exists
         (fun (id, _, clauses) -> id.it = name && List.exists Rewrites.choice clauses)
         defs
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
  let hand name = hinted name "builtin" || (clauses_of name = [] && implemented equations name) in
  let table = Hashtbl.create 64 in
  let visiting = ref [] in
  let depth = ref 0 in
  let reduce_arg (a : arg) = match Il.Eval.reduce_arg source.env a with Ok a | Error a -> a | exception _ -> a in
  (* A call may have no result if the callee may have none at its
     arguments: a builtin when no membership applies, a definition when
     its clauses instantiated at the call do not give one. *)
  let rec calls = { partial = (fun facts name args -> partial facts name args); range = (fun facts e -> range facts e) }
  and partial facts name args =
    request name
    || (hinted name "builtin"
        && (match List.assoc_opt (operator name) builtins with
            | Some true ->
                not (Membership.applies source facts calls.range memberships (operator name)
                       (List.map reduce_arg args) no_region)
            | Some false -> false
            | None -> true))  (* no builtin file declares it *)
    || (hand name && not (hinted name "builtin") && hinted name "maude_kind")
    ||
    match Hashtbl.find_opt table name with
    | None -> false
    | Some Total -> false
    | Some verdict ->
        let columns () =
          match verdict with
          | Uncovered _ when not (List.mem name !visiting) ->
              begin match call_columns source (params_of name) args with
              | None -> false
              | Some call ->
                  visiting := name :: !visiting;
                  let rows = safe_rows facts (clauses_of name) in
                  visiting := List.tl !visiting;
                  List.for_all
                    (fun query -> covers source rows (List.map2 (fun c q -> Option.value c ~default:q) call query))
                    (inputs source (params_of name))
              end
          | _ -> false
        in
        not (columns () || specialized facts name args)
  (* The range of a call: a number when it evaluates, else the bounds that
     the results of its clauses instantiated at the call share. *)
  and range facts (exp : exp) =
    match evaluated source facts exp, exp.it with
    | Some r, _ -> Some r
    | None, CallE (id, args) when not (hand id.it) ->
        let key = "range " ^ Il.Print.string_of_exp exp in
        if !depth > 6 || List.mem key !visiting then None
        else begin
          incr depth; visiting := key :: !visiting;
          let args = List.map reduce_arg args in
          let result =
            match List.filter_map (fun c -> instantiate c args) (clauses_of id.it) with
            | entries ->
                let o = walk source calls facts entries in
                Some (Arith.union (List.map (fun (f, e) -> Arith.range f calls.range e) o.values))
            | exception Unknown -> None
          in
          decr depth; visiting := List.tl !visiting;
          result
        end
    | None, _ -> None
  and safe_rows facts (clauses : clause list) =
    List.concat_map
      (fun (clause : clause) ->
        let DefD (_, args, _, prems) = clause.it in
        let bound = ref Il.Free.(free_args args).varid in
        let safe =
          List.for_all
            (fun prem ->
              let ok = premise_fails source calls facts !bound prem = None in
              bound := Names.union !bound Il.Free.(free_prem prem).varid;
              ok)
            prems
        in
        if safe then head_rows source args else [])
      clauses
  and specialized facts name args =
    let key = name ^ Il.Print.string_of_args args in
    if !depth > 6 || List.mem key !visiting then false
    else begin
      incr depth; visiting := key :: !visiting;
      let args = List.map reduce_arg args in
      let result =
        match List.filter_map (fun c -> instantiate c args) (clauses_of name) with
        | entries ->
            let o = walk source calls facts entries in
            o.covered && o.failure = None
        | exception Unknown -> false
      in
      decr depth; visiting := List.tl !visiting;
      result
    end
  in
  let judged = List.filter (fun (id, _, _) -> not (hand id.it || request id.it)) defs in
  let rec fix () =
    let changed = ref false in
    List.iter
      (fun (id, _, clauses) ->
        if not (Hashtbl.mem table id.it) then
          match judge source calls (params_of id.it) clauses with
          | Total -> ()
          | verdict -> Hashtbl.replace table id.it verdict; changed := true)
      judged;
    if !changed then fix ()
  in
  fix ();
  (* The translation takes no maude_kind on a definition with def
     parameters; such a definition is reported instead. *)
  let higher name = List.exists (fun p -> match p.it with DefP _ -> true | _ -> false) (params_of name) in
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
