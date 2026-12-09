(* Inference of hint(maude_disjoint) (static_analysis/docs/STATIC_ANALYSIS_P2.md
   §4).

   A definition gets hint(maude_disjoint) when it has no otherwise clause,
   some two of its clause heads overlap, and every overlapping pair is proven
   exclusive: no input selects both. A pair is compared on the inputs both
   heads match, given by the most general unifier of the two heads (variables
   renamed apart). It is exclusive when, on those inputs,

     (switch)  both clauses compare the same deterministic expression e with
               patterns that do not unify (e = ?() and e = ?(half)), or one
               requires e = p and the other e =/= p, or
     (summary) one requires g(a) = p and the other h(a) = q, and no pair of
               clauses of g and h whose heads match a can give results that
               match p and q. A clause's result is over-approximated by its
               right-hand side, ignoring clause order and premises.

   Unification is syntactic over constructors (cases, tuples, options, fixed
   lists, records, literals). Any other expression may equal anything, so
   "does not unify" means the values differ: the proof is sound but
   incomplete. An unproven definition gets no hint. *)

open Il.Ast
open Util.Source

(* Terms: expressions with clause-local variable names. *)
type term =
  | Var of string
  | Con of string * term list     (* a constructor: equal iff same name and arguments *)
  | Op of string * term list      (* a deterministic operation: equal arguments, equal values *)
  | Opaque                        (* not modelled: equal to nothing known *)

let rec term ~tag ~det (exp : exp) =
  let t = term ~tag ~det in
  match exp.it with
  | VarE x -> Var (tag ^ x.it)
  | BoolE b -> Con (string_of_bool b, [])
  | NumE n -> Con (Xl.Num.to_string n, [])
  | TextE text -> Con ("\"" ^ text ^ "\"", [])
  | CaseE (mixop, arg, _) ->
      let args = match arg.it with TupE exps -> exps | _ -> [arg] in
      Con ("case " ^ Xl.Mixop.to_string mixop, List.map t args)
  | TupE exps -> Con ("tuple", List.map t exps)
  | OptE None -> Con ("none", [])
  | OptE (Some exp) -> Con ("some", [t exp])
  | ListE exps -> Con ("list " ^ string_of_int (List.length exps), List.map t exps)
  | StrE (fields, _) ->
      Con ("struct " ^ String.concat " " (List.map (fun (atom, _) -> Xl.Atom.to_string atom) fields),
           List.map (fun (_, e) -> t e) fields)
  (* An injection keeps the constructor of its value. *)
  | SubE (exp, _, _) -> t exp
  (* x*{x <- xs} is xs. *)
  | IterE ({it = VarE x; _}, (_, [(x', source)])) when x.it = x'.it -> t source
  | CallE (id, args) when det id.it ->
      Op ("call " ^ id.it, List.map (fun (arg : arg) -> match arg.it with ExpA e -> t e | _ -> Opaque) args)
  | UnE (op, _, e) -> Op (Il.Print.string_of_unop op, [t e])
  | BinE (op, _, e1, e2) -> Op (Il.Print.string_of_binop op, [t e1; t e2])
  | CatE (e1, e2) -> Op ("++", [t e1; t e2])
  | DotE (e, atom) -> Op ("." ^ Xl.Atom.to_string atom, [t e])
  | ProjE (e, i) -> Op ("." ^ string_of_int i, [t e])
  | UncaseE (e, mixop) -> Op ("!" ^ Xl.Mixop.to_string mixop, [t e])
  | TheE e -> Op ("!", [t e])
  | LenE e -> Op ("||", [t e])
  | IdxE (e1, e2) -> Op ("[]", [t e1; t e2])
  | CvtE (e, from, into) ->
      Op (Xl.Num.string_of_typ from ^ "<:>" ^ Xl.Num.string_of_typ into, [t e])
  | _ -> Opaque

let terms ~tag ~det args =
  List.map (fun (arg : arg) -> match arg.it with ExpA e -> term ~tag ~det e | _ -> Opaque) args


(* Unification. A substitution binds variables (triangular). A binding that
   would be cyclic is dropped: dropping a constraint only adds solutions. *)

let rec resolve subst = function
  | Var x as var -> (match List.assoc_opt x subst with Some t -> resolve subst t | None -> var)
  | t -> t

let rec occurs subst x t =
  match resolve subst t with
  | Var y -> x = y
  | Con (_, args) | Op (_, args) -> List.exists (occurs subst x) args
  | Opaque -> false

let rec unify subst t1 t2 =
  match resolve subst t1, resolve subst t2 with
  | Var x, Var y when x = y -> Some subst
  | Var x, t | t, Var x -> if occurs subst x t then Some subst else Some ((x, t) :: subst)
  (* The same case may show different arities: a one-argument case is
     unboxed (Frontend.Elab), so FOO p and FOO (1, 2) are the same value
     when p = (1, 2). Only different names clash. *)
  | Con (c1, args1), Con (c2, args2) ->
      if c1 <> c2 then None
      else if List.length args1 = List.length args2 then unify_all subst args1 args2
      else Some subst
  | (Op _ | Opaque), _ | _, (Op _ | Opaque) -> Some subst

and unify_all subst ts1 ts2 =
  if List.length ts1 <> List.length ts2 then Some subst
  else
    List.fold_left2
      (fun subst t1 t2 -> Option.bind subst (fun subst -> unify subst t1 t2))
      (Some subst) ts1 ts2

(* Equal values on every solution of subst. *)
let rec same subst t1 t2 =
  match resolve subst t1, resolve subst t2 with
  | Var x, Var y -> x = y
  | Con (c1, args1), Con (c2, args2) | Op (c1, args1), Op (c2, args2) ->
      c1 = c2 && List.length args1 = List.length args2 && List.for_all2 (same subst) args1 args2
  | _ -> false


(* The conditions of a clause: its equations and inequations, as written in
   if premises (conjunctions split). *)

type cond = Eq of exp * exp | Ne of exp * exp

let rec conds_of_exp (exp : exp) =
  match exp.it with
  | BinE (`AndOp, _, e1, e2) -> conds_of_exp e1 @ conds_of_exp e2
  | CmpE (`EqOp, _, e1, e2) -> [Eq (e1, e2)]
  | CmpE (`NeOp, _, e1, e2) -> [Ne (e1, e2)]
  | _ -> []

let conds prems =
  List.concat_map (fun (prem : prem) -> match prem.it with IfPr e -> conds_of_exp e | _ -> []) prems

type side = {tag : string; args : arg list; conds : cond list}

let side tag (clause : clause) =
  match clause.it with DefD (_, args, _, prems) -> {tag; args; conds = conds prems}

(* Both orientations of an equation: (expression, pattern). *)
let oriented = function
  | Eq (e1, e2) -> [(e1, e2); (e2, e1)]
  | Ne _ -> []


type env =
  { det : string -> bool                       (* deterministic definition *)
  ; clauses : string -> clause list option     (* the clauses of a summarizable definition *)
  }

(* Switch: the same expression against patterns that cannot both match. *)
let switch env subst c1 c2 =
  let t tag = term ~tag ~det:env.det in
  let clash (e1, p1) (e2, p2) =
    same subst (t c1.tag e1) (t c2.tag e2) && unify subst (t c1.tag p1) (t c2.tag p2) = None
  in
  let negated (a : side) (b : side) =
    List.exists
      (function
        | Ne (x1, y1) ->
            List.exists
              (function
                | Eq (x2, y2) ->
                    let tx1 = t a.tag x1 and ty1 = t a.tag y1 and tx2 = t b.tag x2 and ty2 = t b.tag y2 in
                    (same subst tx1 tx2 && same subst ty1 ty2) || (same subst tx1 ty2 && same subst ty1 tx2)
                | Ne _ -> false)
              b.conds
        | Eq _ -> false)
      a.conds
  in
  List.exists
    (fun cond1 -> List.exists (fun cond2 ->
         List.exists (fun o1 -> List.exists (clash o1) (oriented cond2)) (oriented cond1))
       c2.conds)
    c1.conds
  || negated c1 c2 || negated c2 c1

(* Summary: g(a) = p and h(a) = q, where no clause of g and clause of h
   match a together and give results matching p and q. *)
let summary env subst c1 c2 =
  let t tag = term ~tag ~det:env.det in
  let excludes (e1, p1) (e2, p2) =
    match e1.it, e2.it with
    | CallE (g, a1), CallE (h, a2) when g.it <> h.it && env.det g.it && env.det h.it ->
        begin match env.clauses g.it, env.clauses h.it with
        | Some gs, Some hs ->
            let a1 = terms ~tag:c1.tag ~det:env.det a1 and a2 = terms ~tag:c2.tag ~det:env.det a2 in
            List.length a1 = List.length a2
            && List.for_all2 (same subst) a1 a2
            && List.for_all
                 (fun (k, (gk : clause)) ->
                   List.for_all
                     (fun (l, (hl : clause)) ->
                       match gk.it, hl.it with
                       | DefD (_, gargs, grhs, _), DefD (_, hargs, hrhs, _) ->
                           let gtag = Printf.sprintf "g%d:" k and htag = Printf.sprintf "h%d:" l in
                           let possible =
                             let ( let* ) = Option.bind in
                             let* subst = unify_all subst (terms ~tag:gtag ~det:env.det gargs) a1 in
                             let* subst = unify_all subst (terms ~tag:htag ~det:env.det hargs) a2 in
                             let* subst = unify subst (t gtag grhs) (t c1.tag p1) in
                             unify subst (t htag hrhs) (t c2.tag p2)
                           in
                           possible = None)
                     (List.mapi (fun l c -> l, c) hs))
                 (List.mapi (fun k c -> k, c) gs)
        | _ -> false
        end
    | _ -> false
  in
  List.exists
    (fun cond1 -> List.exists (fun cond2 ->
         List.exists (fun o1 -> List.exists (excludes o1) (oriented cond2)) (oriented cond1))
       c2.conds)
    c1.conds

type verdict =
  | Apart                    (* the heads do not overlap *)
  | Exclusive of string      (* overlap, proven exclusive by this method *)
  | Unproven

let pair env (clause1 : clause) (clause2 : clause) =
  let c1 = side "1:" clause1 and c2 = side "2:" clause2 in
  match unify_all [] (terms ~tag:c1.tag ~det:env.det c1.args) (terms ~tag:c2.tag ~det:env.det c2.args) with
  | None -> Apart
  | Some subst ->
      if switch env subst c1 c2 then Exclusive "switch"
      else if summary env subst c1 c2 then Exclusive "summary"
      else Unproven

let has_else (clause : clause) =
  match clause.it with DefD (_, _, _, prems) -> List.exists (fun (p : prem) -> p.it = ElsePr) prems

let rec pairs = function
  | [] -> []
  | x :: rest -> List.map (fun y -> x, y) rest @ pairs rest

(* The verdict on a definition: Some reason when the hint is inferred. *)
let judge env clauses =
  if List.exists has_else clauses then None
  else
    let numbered = List.mapi (fun i c -> i + 1, c) clauses in
    let verdicts =
      List.map (fun ((i, c1), (j, c2)) -> (i, j), pair env c1 c2) (pairs numbered)
    in
    let overlapping = List.filter (fun (_, v) -> v <> Apart) verdicts in
    if overlapping <> [] && List.for_all (fun (_, v) -> v <> Unproven) overlapping then
      Some
        (String.concat ", "
           (List.map
              (fun ((i, j), v) ->
                Printf.sprintf "%d-%d %s" i j (match v with Exclusive m -> m | _ -> ""))
              overlapping))
    else None

let infer script =
  let facts, _ = Maude_kind.facts script in
  let fact id = List.find_opt (fun (f : Maude_kind.fact) -> f.id = id) facts in
  let det id = match fact id with Some f -> f.rewrite = None | None -> false in
  let clauses id =
    match fact id with
    | Some f when not f.builtin && f.rewrite = None && f.clauses <> [] -> Some f.clauses
    | _ -> None
  in
  let env = {det; clauses} in
  let hints =
    List.filter_map
      (fun (f : Maude_kind.fact) ->
        if f.builtin then None
        else
          Option.map
            (fun reason ->
              let hint = {hintid = "maude_disjoint" $ f.at; hintexp = El.Ast.SeqE [] $ f.at} in
              ({place = Dec f.id; hint} : Hint_table.entry), "exclusive pairs: " ^ reason)
            (judge env f.clauses))
      facts
  in
  let diagnostics =
    List.filter_map
      (fun (f : Maude_kind.fact) ->
        let hinted = List.mem "maude_disjoint" (Maude_rule.dec_hints script f.id) in
        if hinted && judge env f.clauses = None then
          Some ("$" ^ f.id ^ ": carries hint(maude_disjoint), but the analysis does not prove it")
        else None)
      facts
  in
  hints, diagnostics
