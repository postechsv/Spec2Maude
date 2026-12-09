(* Inference of hint(maude_kind) (static_analysis/docs/STATIC_ANALYSIS_P2.md
   §2, decision (A)).

   A definition gets hint(maude_kind) when some input of its declared types
   may have no result (Mercury's "can fail"). Clauses are tried in order; a
   clause is selected when its head matches and its premises hold, and then
   its result is the result. So f may fail when

     (a) the heads of its safe clauses do not cover the inputs, where a
         clause is safe when none of its premises can fail, or
     (c) the result expression of some clause may have no value.

   Premises (b) and expressions (c) fail by the rules of prem_fails and
   exp_fails; an expression calling a may-fail definition may fail. This is
   a may analysis over Bool^n, solved from bottom by the work-list algorithm
   as for maude_rule. Builtin definitions, and definitions without clauses
   (implemented in the translator's builtin Maude files, e.g. $utf8), are
   not judged (the user's hint(maude_kind), if any, is taken), and rewrite definitions (maude_rule,
   membership choice) are declared into their request sort, where a stuck
   call is not a value, so they get no hint; a call to them may fail. *)

open Il.Ast
open Util.Source


(* Types: the constructors of a type, for the coverage of heads *)

type shape =
  | Variant of (string * typ) list * bool
      (* case names and argument types, of all instances; one instance *)
  | Record of typ list
  | Alias of typ
  | Opaque

let case_name mixop = Xl.Mixop.to_string mixop

let case_arity (typ : typ) = match typ.it with TupT fields -> List.length fields | _ -> 1

let shapes defs =
  let table = Hashtbl.create 64 in
  List.iter
    (fun def ->
      match def.it with
      | TypD (id, _, insts) ->
          let deftyps = List.map (fun inst -> match inst.it with InstD (_, _, dt) -> dt) insts in
          let shape =
            match deftyps with
            | [{it = AliasT typ; _}] -> Alias typ
            | [{it = StructT fields; _}] -> Record (List.map (fun (_, (typ, _, _), _) -> typ) fields)
            | _ ->
                let cases =
                  List.map
                    (fun (dt : deftyp) ->
                      match dt.it with
                      | VariantT cases -> Some cases
                      | AliasT _ | StructT _ -> None)
                    deftyps
                in
                if List.for_all Option.is_some cases && cases <> [] then
                  Variant
                    ( List.concat_map Option.get cases
                      |> List.map (fun (mixop, (typ, _, _), _) -> case_name mixop, typ)
                    , List.length cases = 1 )
                else Opaque
          in
          Hashtbl.replace table id.it shape
      | RelD _ | DecD _ | GramD _ | HintD _ | RecD _ -> ())
    defs;
  table

(* The instances of each parameterized type: argument patterns and the
   defined type. *)
let families defs =
  let table = Hashtbl.create 64 in
  List.iter
    (fun def ->
      match def.it with
      | TypD (id, _ :: _, insts) ->
          let insts = List.map (fun inst -> match inst.it with InstD (_, args, dt) -> args, dt) insts in
          let known = Option.value (Hashtbl.find_opt table id.it) ~default:[] in
          Hashtbl.replace table id.it (known @ insts)
      | TypD _ | RelD _ | DecD _ | GramD _ | HintD _ | RecD _ -> ())
    defs;
  table

(* The shape of a named type, through aliases. *)
let rec resolve shapes depth (typ : typ) =
  match typ.it with
  | VarT (id, _) when depth <= 32 ->
      begin match Hashtbl.find_opt shapes id.it with
      | Some (Alias typ) -> resolve shapes (depth + 1) typ
      | Some shape -> `Named shape
      | None -> `Named Opaque
      end
  | _ -> `Structural typ

let resolve shapes typ = resolve shapes 0 typ

(* The constructors of a type and their arities; None for numbers, text,
   and types whose constructors are not known. A type family has the
   constructors of all its instances. *)
let signature shapes (typ : typ) =
  match resolve shapes typ with
  | `Named (Variant (cases, _)) ->
      Some (List.sort_uniq compare (List.map (fun (name, typ) -> name, case_arity typ) cases))
  | `Named (Record fields) -> Some [("struct", List.length fields)]
  | `Named (Alias _ | Opaque) -> None
  | `Structural typ ->
    match typ.it with
    | VarT _ -> None
    | BoolT -> Some [("true", 0); ("false", 0)]
    | TupT fields -> Some [("tuple", List.length fields)]
    | IterT (_, Opt) -> Some [("none", 0); ("some", 1)]
    | IterT (_, (List | List1)) -> Some [("nil", 0); ("cons", 2)]
    | IterT (_, ListN _) | NumT _ | TextT -> None

(* The cases of a variant type with one instance, with argument types. *)
let own_cases shapes typ =
  match resolve shapes typ with
  | `Named (Variant (cases, true)) -> Some cases
  | `Named _ | `Structural _ -> None

(* Record composition and list concatenation have a value; options, and
   other values, may not (Il.Eval: ?(a) ++ ?(b) is an error). *)
let rec composable shapes (typ : typ) =
  match resolve shapes typ with
  | `Named (Record fields) -> List.for_all (composable shapes) fields
  | `Named _ -> false
  | `Structural {it = IterT (_, (List | List1)); _} -> true
  | `Structural _ -> false


(* Coverage of heads (Maranget's exhaustiveness check over a pattern
   matrix). A source pattern becomes the alternatives it may match; a
   pattern that cannot be read as constructors gives none, so its clause is
   assumed to cover nothing. A variable matches anything only when it occurs
   once in the head; a repeated variable is an equality test. *)

type pat =
  | Wild
  | Con of string * (string * int) list option * pat list  (* name, siblings, arguments *)

let rec product = function
  | [] -> [[]]
  | alts :: rest ->
      let tails = product rest in
      List.concat_map (fun p -> List.map (fun tail -> p :: tail) tails) alts

let list_sig = Some [("nil", 0); ("cons", 2)]
let opt_sig = Some [("none", 0); ("some", 1)]

(* The variables of a head, with repetitions. *)
let head_variables args =
  let names = ref [] in
  let module Visitor = Il.Iter.Make (struct
    include Il.Iter.Skip

    let visit_exp (exp : exp) =
      match exp.it with VarE x -> names := x.it :: !names | _ -> ()
  end) in
  List.iter Visitor.arg args;
  !names

let rec patterns shapes once (exp : exp) =
  let con name siblings args = List.map (fun args -> Con (name, siblings, args)) (product args) in
  let pats = patterns shapes once in
  let fresh (exp : exp) = match exp.it with VarE x -> once x.it | _ -> false in
  (* x* binds the list of its source variable, and n in x^n its length. *)
  let wild_iteration body sources =
    pats body = [Wild] && List.for_all (fun (_, source) -> fresh source) sources
  in
  match exp.it with
  | VarE x -> if once x.it then [Wild] else []
  | IterE (body, ((List | Opt), sources)) when wild_iteration body sources -> [Wild]
  | IterE (body, (ListN (length, None), sources)) when fresh length && wild_iteration body sources ->
      [Wild]
  | IterE (body, (List1, sources)) when wild_iteration body sources ->
      [Con ("cons", list_sig, [Wild; Wild])]
  | BoolE b -> [Con (string_of_bool b, Some [("true", 0); ("false", 0)], [])]
  | NumE n -> [Con (Xl.Num.to_string n, None, [])]
  | TextE t -> [Con ("\"" ^ t ^ "\"", None, [])]
  | TupE exps -> con "tuple" (Some [("tuple", List.length exps)]) (List.map pats exps)
  | CaseE (mixop, arg, _) ->
      let args = match arg.it with TupE exps -> exps | _ -> [arg] in
      con (case_name mixop) (signature shapes exp.note) (List.map pats args)
  | OptE None -> [Con ("none", opt_sig, [])]
  | OptE (Some exp) -> con "some" opt_sig [pats exp]
  | ListE [] -> [Con ("nil", list_sig, [])]
  | ListE (first :: rest) ->
      con "cons" list_sig [pats first; pats {exp with it = ListE rest}]
  | CatE ({it = ListE []; _}, rest) -> pats rest
  | CatE ({it = ListE (first :: more); _} as front, rest) ->
      con "cons" list_sig [pats first; pats {exp with it = CatE ({front with it = ListE more}, rest)}]
  | CatE (front, back) ->
      begin match pats front, back.it with
      | [Wild], _ when pats back = [Wild] -> [Wild]
      | [Wild], ListE [last] when pats last = [Wild] -> [Con ("cons", list_sig, [Wild; Wild])]
      | _ -> []
      end
  | StrE (fields, _) ->
      con "struct" (Some [("struct", List.length fields)]) (List.map (fun (_, e) -> pats e) fields)
  | SubE (inner, sub, super) ->
      (* A value of the subtype, seen in the supertype: the subtype's
         constructors among the supertype's. *)
      let siblings = signature shapes super in
      (* A case keeps its arguments' patterns only when its argument type
         is the same in both (case arguments may be subtypes). *)
      let same_arguments name =
        match own_cases shapes sub, own_cases shapes super with
        | Some subs, Some supers ->
            begin match List.assoc_opt name subs, List.assoc_opt name supers with
            | Some t1, Some t2 -> Il.Eq.eq_typ t1 t2
            | _ -> false
            end
        | _ -> false
      in
      List.concat_map
        (function
          | Wild when Il.Eq.eq_typ sub super -> [Wild]
          | Wild ->
              begin match own_cases shapes sub with
              | Some cases ->
                  List.filter_map
                    (fun (name, typ) ->
                      let arity = case_arity typ in
                      if arity = 0 || same_arguments name then
                        Some (Con (name, siblings, List.init arity (fun _ -> Wild)))
                      else None)
                    cases
              | None -> []
              end
          | Con (name, _, args) when args = [] || same_arguments name -> [Con (name, siblings, args)]
          | Con _ -> [])
        (pats inner)
  | _ -> []

let specialize name arity rows =
  List.filter_map
    (function
      | Wild :: rest -> Some (List.init arity (fun _ -> Wild) @ rest)
      | Con (name', _, args) :: rest when name' = name && List.length args = arity -> Some (args @ rest)
      | _ -> None)
    rows

let default rows = List.filter_map (function Wild :: rest -> Some rest | _ -> None) rows

let rec split n xs = if n = 0 then [], xs else match xs with
  | x :: rest -> let front, back = split (n - 1) rest in x :: front, back
  | [] -> [], []

(* Maranget's usefulness: an input matching the vector [q] that no row
   matches, if any. *)
let rec useful rows q =
  match q with
  | [] -> if rows = [] then Some [] else None
  | Con (name, _, args) :: rest ->
      let arity = List.length args in
      Option.map
        (fun witness -> let args, rest = split arity witness in Con (name, None, args) :: rest)
        (useful (specialize name arity rows) (args @ rest))
  | Wild :: rest ->
      let constructors =
        List.filter_map (function Con (name, siblings, _) :: _ -> Some (name, siblings) | _ -> None) rows
      in
      match constructors with
      | (_, Some cases) :: _ when List.for_all (fun (name, _) -> List.mem_assoc name constructors) cases ->
          List.find_map
            (fun (name, arity) -> useful rows (Con (name, None, List.init arity (fun _ -> Wild)) :: rest))
            cases
      | _ ->
          let absent =
            match constructors with
            | (_, Some cases) :: _ ->
                List.find_map
                  (fun (name, arity) ->
                    if List.mem_assoc name constructors then None
                    else Some (Con (name, None, List.init arity (fun _ -> Wild))))
                  cases
            | _ -> None
          in
          Option.map
            (fun witness -> Option.value absent ~default:Wild :: witness)
            (useful (default rows) rest)

(* Valid inputs (static_analysis/docs/STATIC_ANALYSIS_P2.md §2). A value of
   a parameter typed by a type family applied to other parameters belongs
   to the instance that those parameters match: its constructor is one of
   that instance's cases, and the other parameters match the instance's
   argument patterns. So every valid input matches one of the vectors
   below. The patterns here may match more than the source (unknown is a
   wildcard); an instance with no case has no value. *)
let rec region_patterns shapes (exp : exp) =
  let pats = region_patterns shapes in
  match exp.it with
  | SubE ({it = VarE _; _}, sub, super) ->
      begin match own_cases shapes sub with
      | Some cases ->
          List.map
            (fun (name, typ) -> Con (name, signature shapes super, List.init (case_arity typ) (fun _ -> Wild)))
            cases
      | None -> [Wild]
      end
  | SubE (inner, _, _) -> pats inner
  | CaseE (mixop, arg, _) ->
      let args = match arg.it with TupE exps -> exps | _ -> [arg] in
      List.map (fun args -> Con (case_name mixop, None, args)) (product (List.map pats args))
  | BoolE b -> [Con (string_of_bool b, None, [])]
  | _ -> [Wild]

let rec meet p1 p2 =
  match p1, p2 with
  | Wild, p | p, Wild -> Some p
  | Con (a, siblings, args1), Con (b, _, args2) ->
      if a <> b then None
      else if List.length args1 <> List.length args2 then Some p1
      else Option.map (fun args -> Con (a, siblings, args)) (meet_all args1 args2)

and meet_all ps1 ps2 =
  List.fold_right2
    (fun p1 p2 acc -> Option.bind acc (fun ps -> Option.map (fun p -> p :: ps) (meet p1 p2)))
    ps1 ps2 (Some [])

let region shapes families (params : param list) =
  let names = List.map (fun (p : param) -> match p.it with ExpP (x, _) -> Some x.it | _ -> None) params in
  let column (exp : exp) =
    let exp = match exp.it with SubE (inner, _, _) -> inner | _ -> exp in
    match exp.it with
    | VarE x -> List.find_index (( = ) (Some x.it)) names
    | _ -> None
  in
  let width = List.length params in
  (* A constructor outside the parameter's own type gives no value. *)
  let own_type c (p : pat) =
    match p, (List.nth params c).it with
    | Con (name, _, _), ExpP (_, typ) ->
        begin match signature shapes typ with
        | Some cases -> List.mem_assoc name cases
        | None -> true
        end
    | _ -> true
  in
  let restrict vectors i (param : param) =
    match param.it with
    | ExpP (_, {it = VarT (fam, args); _}) when Hashtbl.mem families fam.it ->
        let columns =
          List.map (fun (arg : arg) -> match arg.it with ExpA exp -> column exp | _ -> None) args
        in
        if List.mem None columns || List.mem (Some i) columns then vectors
        else
          let instance (inst_args, (dt : deftyp)) =
            let own = match dt.it with
              | VariantT [] -> []
              | VariantT cases ->
                  List.map
                    (fun (mixop, (typ, _, _), _) -> Con (case_name mixop, None, List.init (case_arity typ) (fun _ -> Wild)))
                    cases
              | AliasT _ | StructT _ -> [Wild]
            in
            if List.length inst_args <> List.length args then [List.init width (fun _ -> Wild)]
            else
              let alts =
                List.map (fun (arg : arg) -> match arg.it with ExpA exp -> region_patterns shapes exp | _ -> [Wild]) inst_args
              in
              (* The argument patterns, placed at the columns of the
                 parameters they constrain. *)
              let place pats =
                List.fold_left2
                  (fun vector col q ->
                    Option.bind vector (fun v ->
                      let c = Option.get col in
                      Option.bind (meet (List.nth v c) q) (fun p ->
                        if own_type c p then Some (List.mapi (fun k old -> if k = c then p else old) v) else None)))
                  (Some (List.init width (fun _ -> Wild))) columns pats
              in
              List.concat_map
                (fun (own : pat) ->
                  List.filter_map
                    (fun pats -> Option.map (List.mapi (fun c p -> if c = i then own else p)) (place pats))
                    (product alts))
                own
          in
          let insts = Hashtbl.find families fam.it in
          List.concat_map
            (fun v -> List.filter_map (fun w -> meet_all v w) (List.concat_map instance insts))
            vectors
    | _ -> vectors
  in
  let rec go i vectors = function
    | [] -> vectors
    | p :: ps -> go (i + 1) (restrict vectors i p) ps
  in
  go 0 [List.init width (fun _ -> Wild)] params

let rec string_of_pat = function
  | Wild -> "_"
  | Con (name, _, []) -> name
  | Con (name, _, args) -> name ^ "(" ^ String.concat ", " (List.map string_of_pat args) ^ ")"


type reason =
  | Uncovered of pat list * int * (string * region) option
      (* an input no safe clause matches, the number of safe clauses, and
         the first failing premise of the others *)
  | Result of string * region        (* a result expression that may fail *)


(* Failure of expressions and premises *)

type context =
  { shapes : (string, shape) Hashtbl.t
  ; families : (string, (arg list * deftyp) list) Hashtbl.t
  ; may_fail : string -> string option  (* why a call to this definition may fail *)
  }

let first f xs = List.find_map f xs
let short exp =
  let text = Il.Print.string_of_exp exp in
  if String.length text > 60 then String.sub text 0 57 ^ "..." else text
let fail what exp = Some (what ^ " " ^ short exp, exp.at)

let single_case ctx (typ : typ) =
  match signature ctx.shapes typ with Some [_] -> true | _ -> false

let rec path_fails (path : path) =
  match path.it with
  | RootP -> None
  | IdxP _ | SliceP _ -> Some ("update at an index", path.at)
  | DotP (path, _) -> path_fails path

(* A number that is not zero: a literal, a power of one, or a sum. *)
let rec nonzero (exp : exp) =
  match exp.it with
  | NumE n -> not (Xl.Num.is_zero n)
  | BinE (`PowOp, `NatT, base, _) -> nonzero base
  | BinE (`MulOp, _, e1, e2) -> nonzero e1 && nonzero e2
  | BinE (`AddOp, `NatT, e1, e2) -> nonzero e1 || nonzero e2
  | CvtE (e, _, _) -> nonzero e
  | _ -> false

(* An expression may have no value: a partial operation (Xl.Num.bin), a
   projection that may not match, an index, a composition of options, a
   call of a may-fail definition, or an iteration over several lists of
   possibly different lengths. *)
let rec exp_fails ctx (exp : exp) =
  let sub = exp_fails ctx in
  match exp.it with
  | VarE _ | BoolE _ | NumE _ | TextE _ | OptE None -> None
  | BinE (`SubOp, `NatT, _, _) -> fail "nat subtraction" exp
  | BinE (`ModOp, (`NatT | `IntT), e1, e2) when nonzero e2 -> first sub [e1; e2]
  | BinE ((`DivOp | `ModOp), _, _, _) -> fail "division" exp
  | BinE (`PowOp, (`IntT | `RatT), _, _) -> fail "power" exp
  | CvtE (_, from, into) when not (Xl.Num.sub from into) -> fail "narrowing conversion" exp
  | TheE _ -> fail "option projection" exp
  | UncaseE (inner, _) when not (single_case ctx inner.note) -> fail "case projection" exp
  | IdxE _ -> fail "index" exp
  | SliceE _ -> fail "slice" exp
  | IterE (_, (ListN _, _ :: _)) -> fail "iteration of given length" exp
  | IterE (_, (_, _ :: _ :: _)) -> fail "iteration over several lists" exp
  | CallE (id, args) ->
      begin match ctx.may_fail id.it with
      | Some why -> Some ("calls $" ^ id.it ^ " (" ^ why ^ ")", exp.at)
      | None -> first (fun arg -> match arg.it with ExpA e -> sub e | TypA _ | DefA _ | GramA _ -> None) args
      end
  | CatE _ | CompE _ when not (composable ctx.shapes exp.note) -> fail "composition" exp
  | ExtE (_, path, _) when path_fails path = None && not (composable ctx.shapes path.note) ->
      fail "composition" exp
  | UpdE (e1, path, e2) | ExtE (e1, path, e2) ->
      begin match path_fails path with
      | Some reason -> Some reason
      | None -> first sub [e1; e2]
      end
  | UnE (_, _, e) | CvtE (e, _, _) | ProjE (e, _) | CaseE (_, e, _) | UncaseE (e, _)
  | OptE (Some e) | DotE (e, _) | LiftE e | LenE e | SubE (e, _, _) -> sub e
  | BinE (_, _, e1, e2) | CmpE (_, _, e1, e2) | CatE (e1, e2) | CompE (e1, e2)
  | MemE (e1, e2) -> first sub [e1; e2]
  | TupE exps | ListE exps -> first sub exps
  | StrE (fields, _) -> first (fun (_, e) -> sub e) fields
  | IterE (body, (iter, sources)) ->
      let length = match iter with ListN (e, _) -> [e] | Opt | List | List1 -> [] in
      first sub ((body :: length) @ List.map snd sources)

module Set = Il.Free.Set

let known bound exp = Set.subset Il.Free.(free_exp exp).varid bound

(* An irrefutable pattern of fresh variables: matching it only binds. *)
let rec binder ctx bound (exp : exp) =
  let names = ref [] in
  let rec go bound (exp : exp) =
    match exp.it with
    | VarE x -> names := x.it :: !names; not (Set.mem x.it bound)
    | TupE exps -> List.for_all (go bound) exps
    | StrE (fields, _) -> List.for_all (fun (_, e) -> go bound e) fields
    | CaseE (_, arg, _) -> single_case ctx exp.note && go bound arg
    | SubE (inner, sub, super) -> Il.Eq.eq_typ sub super && go bound inner
    | IterE (body, ((List | Opt), sources)) ->
        List.for_all
          (fun (_, (e : exp)) ->
            match e.it with
            | VarE y -> names := y.it :: !names; not (Set.mem y.it bound)
            | _ -> false)
          sources
        && binder ctx (List.fold_left (fun b (x, _) -> Set.remove x.it b) bound sources) body
    | _ -> false
  in
  go bound exp && List.length !names = List.length (List.sort_uniq String.compare !names)

(* A condition may be false, or have no value. An equation that binds fresh
   variables to a known expression fails only when the expression does. *)
let rec cond_fails ctx bound (exp : exp) =
  match exp.it with
  | BinE (`AndOp, _, e1, e2) ->
      begin match cond_fails ctx bound e1 with
      | Some reason -> Some reason
      | None -> cond_fails ctx (Set.union bound Il.Free.(free_exp e1).varid) e2
      end
  | CmpE (`EqOp, _, lhs, rhs) when binder ctx bound lhs && known bound rhs -> exp_fails ctx rhs
  | CmpE (`EqOp, _, lhs, rhs) when binder ctx bound rhs && known bound lhs -> exp_fails ctx lhs
  | BoolE true -> None
  | _ -> fail "condition" exp

let rec prem_fails ctx bound (prem : prem) =
  match prem.it with
  | ElsePr -> None
  | RulePr (id, _, _, _) -> Some ("premise on relation " ^ id.it, prem.at)
  | IfPr exp -> cond_fails ctx bound exp
  | LetPr (_, lhs, rhs) ->
      if binder ctx bound lhs && known bound rhs then exp_fails ctx rhs
      else Some ("binding", prem.at)
  | IterPr (_, ((List1 | ListN _), _)) -> Some ("iterated premise", prem.at)
  | IterPr (body, ((List | Opt), sources)) ->
      let inputs = List.filter (fun (_, e) -> known bound e) sources in
      if List.length inputs >= 2 then Some ("iteration over several lists", prem.at)
      else
        (* Only the iterated outputs are bound by the body: a variable bound
           in the first iteration is tested in the next ones. *)
        let outputs = List.filter (fun source -> not (List.memq source inputs)) sources in
        let bound =
          List.fold_left (fun b ((x : id), _) -> Set.remove x.it b) Il.Free.(free_prem body).varid outputs
        in
        prem_fails ctx bound body

(* The first premise of a clause that may fail, given the head binds. *)
let clause_prem_fails ctx args prems =
  let bound = Frontend.Det.(det_list det_arg args).varid in
  let step (bound, found) prem =
    match found with
    | Some _ -> bound, found
    | None -> Set.union bound Il.Free.(free_prem prem).varid, prem_fails ctx bound prem
  in
  snd (List.fold_left step (bound, None) prems)


(* One definition *)

type fact =
  { id : string
  ; at : region
  ; params : param list
  ; clauses : clause list
  ; calls : string list
  ; builtin : bool
  ; rewrite : string option          (* maude_rule or membership choice *)
  ; higher_order : bool              (* has def parameters *)
  ; hinted : bool                    (* carries hint(maude_kind) *)
  }

let head_rows shapes quants params args =
  let type_params = List.filter_map (fun (q : quant) -> match q.it with TypP x -> Some x.it | _ -> None) quants in
  let variables = head_variables args in
  let once x = List.length (List.filter (( = ) x) variables) = 1 in
  let arg_pats (param, (arg : arg)) =
    match param, arg.it with
    | _, ExpA exp -> patterns shapes once exp
    | _, TypA {it = VarT (x, []); _} when List.mem x.it type_params -> [Wild]
    | _, (TypA _ | DefA _ | GramA _) -> []
  in
  if List.length params <> List.length args then []
  else product (List.map arg_pats (List.combine params args))

(* Why f may fail with the current table, or None. *)
let eval ctx f =
  let result =
    first
      (fun (clause : clause) ->
        match clause.it with DefD (_, _, rhs, _) -> exp_fails ctx rhs)
      f.clauses
  in
  match result with
  | Some (what, at) -> Some (Result (what, at))
  | None ->
      let failing (clause : clause) =
        match clause.it with DefD (_, args, _, prems) -> clause_prem_fails ctx args prems
      in
      let safe = List.filter (fun clause -> failing clause = None) f.clauses in
      let rows =
        List.concat_map
          (fun (clause : clause) ->
            match clause.it with DefD (quants, args, _, _) -> head_rows ctx.shapes quants f.params args)
          safe
      in
      match List.find_map (useful rows) (region ctx.shapes ctx.families f.params) with
      | None -> None
      | Some witness -> Some (Uncovered (witness, List.length safe, first failing f.clauses))

let facts script =
  let defs = List.concat_map Maude_rule.flatten script in
  let rules = Maude_rule.solve (Maude_rule.facts script) in
  let choice clauses = List.exists Maude_rule.choice_clause clauses in
  List.filter_map
    (fun def ->
      match def.it with
      | DecD (id, params, _, clauses) ->
          let hints = Maude_rule.dec_hints script id.it in
          Some
            { id = id.it
            ; at = def.at
            ; params
            ; clauses
            ; calls = List.sort_uniq String.compare (List.concat_map Maude_rule.calls_clause clauses)
            ; builtin = List.mem "builtin" hints
            ; rewrite =
                (if choice clauses then Some "membership choice"
                 else if Hashtbl.mem rules id.it || List.mem "maude_rule" hints then Some "maude_rule"
                 else None)
            ; higher_order = List.exists (fun (p : param) -> match p.it with DefP _ -> true | _ -> false) params
            ; hinted = List.mem "maude_kind" hints
            }
      | TypD _ | RelD _ | GramD _ | HintD _ | RecD _ -> None)
    defs,
  (shapes defs, families defs)

let solve (facts, (shapes, families)) =
  let table = Hashtbl.create 16 in
  let fact id = List.find_opt (fun f -> f.id = id) facts in
  let may_fail id =
    match fact id with
    | None -> Some "a def parameter"
    | Some g when g.builtin || g.clauses = [] -> if g.hinted then Some "builtin, maude_kind" else None
    | Some {rewrite = Some why; _} -> Some why
    | Some _ -> if Hashtbl.mem table id then Some "maude_kind" else None
  in
  let ctx = {shapes; families; may_fail} in
  let callers id = List.filter (fun f -> List.mem id f.calls) facts in
  let work = Queue.of_seq (List.to_seq facts) in
  while not (Queue.is_empty work) do
    let f = Queue.pop work in
    if not (Hashtbl.mem table f.id || f.builtin || f.clauses = [] || f.rewrite <> None) then
      match eval ctx f with
      | Some reason ->
          Hashtbl.replace table f.id reason;
          List.iter (fun caller -> Queue.push caller work) (callers f.id)
      | None -> ()
  done;
  table

let string_of_reason = function
  | Uncovered (witness, safe, failing) ->
      Printf.sprintf "heads of the %d safe clauses do not match (%s)" safe
        (String.concat ", " (List.map string_of_pat witness))
      ^ Option.fold ~none:""
          ~some:(fun (what, at) -> "; premise may fail: " ^ what ^ " (" ^ string_of_region at ^ ")")
          failing
  | Result (what, at) -> "result: " ^ what ^ " (" ^ string_of_region at ^ ")"

(* A definition with def parameters is translated as specialized copies,
   and the translator takes no hint(maude_kind) on it (translator/def.ml,
   check_hints): such a definition is reported instead. *)
let infer script =
  let facts, types = facts script in
  let table = solve (facts, types) in
  let hints =
    List.filter_map
      (fun f ->
        if f.higher_order then None
        else
        Option.map
          (fun reason ->
            let hint = {hintid = "maude_kind" $ f.at; hintexp = El.Ast.SeqE [] $ f.at} in
            ({place = Dec f.id; hint} : Hint_table.entry), string_of_reason reason)
          (Hashtbl.find_opt table f.id))
      facts
  in
  let diagnostics =
    List.filter_map
      (fun f ->
        match Hashtbl.find_opt table f.id with
        | Some reason when f.higher_order ->
            Some ("$" ^ f.id ^ ": may have no result (" ^ string_of_reason reason
                  ^ "), but has def parameters, where the translator takes no hint(maude_kind)")
        | None when f.hinted && not f.builtin ->
            Some ("$" ^ f.id ^ ": carries hint(maude_kind), but the analysis finds a result for every input")
        | Some _ | None -> None)
      facts
  in
  hints, diagnostics
