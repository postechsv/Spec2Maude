(* maude_disjoint.

   Without the hint, a clause whose head may match an input of an earlier
   clause is translated with the complement of that clause: it applies only
   where the earlier one does not. The hint drops these complements; it
   states that at most one clause applies to any input. A definition gets it
   when some later clause overlaps an earlier one and every such pair is
   proven exclusive:

   - unify the two heads (variables renamed apart); heads that clash do not
     overlap;
   - under the unifier, a condition of one clause contradicts a condition of
     the other: x < y against y <= x, x = y against x =/= y, x = c against
     x = c' with clashing c and c' ($signed_: i < 2^(N-1) against
     2^(N-1) <= i);
   - or $f(a) = r against $g(a) = r' with the same arguments: every pair of
     clauses of $f and $g whose heads unify with a gives a result that clashes
     with r or r' ($vcvtop__: $halfop(..) = half against $zeroop(..) = ZERO,
     where no vcvtop has both a half and a ZERO).

   A pair that cannot be proven exclusive keeps its complement: no hint.
   Definitions with an otherwise clause are not given it, and a condition
   that calls a function translated by rules contradicts nothing. Both
   clauses are renamed apart. *)

open Util.Source
open Il.Ast
open Source

exception Clash
exception Unknown

(* Substitutions are association lists from variable names to expressions. *)
let rec resolve s (exp : exp) =
  match exp.it with
  | VarE x -> (match List.assoc_opt x.it s with Some e -> resolve s e | None -> exp)
  | _ -> exp

(* Subtype injections, and identity iterations x*{x <- xs} (also with x
   injected, (x : val <: instr)^n), which equal xs (a length x^n only narrows
   xs, so dropping it only adds unifiers). *)
let rec strip (exp : exp) =
  match exp.it with
  | SubE (inner, _, _) -> strip inner
  | IterE (body, (_, [(x', source)]))
    when (match (strip body).it with VarE x -> x.it = x'.it | _ -> false) -> strip source
  | _ -> exp

(* Whether variable x occurs in e under s (bounded, as apply below). *)
let rec occurs s fuel x (e : exp) =
  fuel > 0
  && Names.exists
       (fun y -> y = x || (match List.assoc_opt y s with Some e' -> occurs s (fuel - 1) x e' | None -> false))
       Il.Free.(free_exp e).varid

let rec unify s (a : exp) (b : exp) =
  let a = strip (resolve s a) and b = strip (resolve s b) in
  match a.it, b.it with
  | VarE x, VarE y when x.it = y.it -> s
  (* a cyclic binding has no finite instance; Unknown keeps it unproven *)
  | VarE x, _ when occurs s 16 x.it b -> raise Unknown
  | _, VarE y when occurs s 16 y.it a -> raise Unknown
  | VarE x, _ -> (x.it, b) :: s
  | _, VarE y -> (y.it, a) :: s
  | CaseE (m1, a1, _), CaseE (m2, a2, _) ->
      if Xl.Mixop.eq m1 m2 then unify s a1 a2 else raise Clash
  | TupE l1, TupE l2 | ListE l1, ListE l2 ->
      if List.length l1 <> List.length l2 then raise Clash
      else List.fold_left2 unify s l1 l2
  | OptE None, OptE None -> s
  | OptE (Some a), OptE (Some b) -> unify s a b
  | OptE None, OptE (Some _) | OptE (Some _), OptE None -> raise Clash
  | NumE n1, NumE n2 -> if n1 = n2 then s else raise Clash
  | BoolE b1, BoolE b2 -> if b1 = b2 then s else raise Clash
  | TextE t1, TextE t2 -> if t1 = t2 then s else raise Clash
  | _ when Il.Eq.eq_exp a b -> s
  | _ -> raise Unknown

let unify_args s args1 args2 =
  List.fold_left2
    (fun s a1 a2 ->
      match a1.it, a2.it with
      | ExpA e1, ExpA e2 -> unify s e1 e2
      | _ when Il.Eq.eq_arg a1 a2 -> s
      | _ -> raise Unknown)
    s args1 args2

(* Values that no single value equals: different constructors or literals. *)
let clash s a b = match unify s a b with _ -> false | exception Clash -> true | exception Unknown -> false

(* Apply a substitution until no bound variable is left (bounded, in case a
   binding refers to itself). *)
let apply s exp =
  let subst =
    List.fold_left (fun subst (x, e) -> Il.Subst.add_varid subst (x $ no_region) e) Il.Subst.empty s
  in
  let rec go fuel exp =
    let exp' = Il.Subst.subst_exp subst exp in
    if fuel = 0 || Il.Eq.eq_exp exp exp' then exp' else go (fuel - 1) exp'
  in
  go 16 exp

(* Rename the variables of a clause apart, with a suffix after @, which no
   SpecTec or IL identifier contains (IL fresh names use #): a renamed
   variable never equals a variable of the source or of a clause renamed
   with another suffix. *)
let rename suffix (args, exp, prems) =
  let free = Il.Free.(free_args args ++ free_exp exp ++ free_prems prems).varid in
  (* the type of each variable, so that a renamed variable keeps it *)
  let types = ref [] in
  let module V =
    Il.Iter.Make (struct
      include Il.Iter.Skip
      let visit_exp (e : exp) =
        match e.it with
        | VarE x when not (List.mem_assoc x.it !types) -> types := (x.it, e.note) :: !types
        | _ -> ()
    end)
  in
  V.args args; V.exp exp; V.prems prems;
  let typ x = Option.value (List.assoc_opt x !types) ~default:(TupT [] $ no_region) in
  let subst =
    Names.fold
      (fun x subst ->
        Il.Subst.add_varid subst (x $ no_region)
          (VarE ((x ^ "@" ^ suffix) $ no_region) $$ no_region % typ x))
      free Il.Subst.empty
  in
  Il.Subst.subst_args subst args, Il.Subst.subst_exp subst exp, Il.Subst.subst_prems subst prems

(* The conditions of a clause, split at /\. *)
let rec conjuncts (exp : exp) =
  match exp.it with
  | BinE (`AndOp, _, left, right) -> conjuncts left @ conjuncts right
  | _ -> [exp]

let conditions prems =
  List.concat_map (fun prem -> match prem.it with IfPr exp -> conjuncts exp | _ -> []) prems

type relation = Lt | Le | Eq | Ne

let relation (exp : exp) =
  match exp.it with
  | CmpE (op, _, left, right) ->
      begin match op with
      | `LtOp -> Some (Lt, left, right)
      | `LeOp -> Some (Le, left, right)
      | `GtOp -> Some (Lt, right, left)
      | `GeOp -> Some (Le, right, left)
      | `EqOp -> Some (Eq, left, right)
      | `NeOp -> Some (Ne, left, right)
      end
  | _ -> None

let same a b = Il.Eq.eq_exp a b

(* One level of unfolding of f(args) = r1 and g(args) = r2: every pair of
   clauses of f and g whose heads unify with args gives a result that clashes
   with r1 or r2 (clause premises are not used, which only adds pairs). *)
let unfolded source (f, args, r1) (g, args', r2) =
  let clauses name =
    List.find_map (fun (id, _, clauses) -> if id.it = name then Some clauses else None)
      (definitions source)
  in
  Il.Eq.eq_list Il.Eq.eq_arg args args'
  &&
  match clauses f, clauses g with
  | Some (_ :: _ as cf), Some (_ :: _ as cg) ->
      List.for_all
        (fun c1 ->
          let DefD (_, a1, e1, _) = c1.it in
          let a1, e1, _ = rename "f" (a1, e1, []) in
          List.for_all
            (fun c2 ->
              let DefD (_, a2, e2, _) = c2.it in
              let a2, e2, _ = rename "g" (a2, e2, []) in
              match unify_args (unify_args [] a1 args) a2 args with
              | s -> clash s e1 r1 || clash s e2 r2
              | exception Clash -> true
              | exception Unknown -> false)
            cg)
        cf
  | _ -> false

(* A function translated by rules (maude_rule, or a membership choice): a
   condition on its call can hold for several of its results, so it
   contradicts nothing. *)
let rewriting source name =
  has "maude_rule" (definition_hints source name)
  || List.exists (fun (id, _, clauses) -> id.it = name && List.exists Rewrites.choice clauses)
       (definitions source)

let calls_rewriting source (exp : exp) =
  let found = ref false in
  let module V =
    Il.Iter.Make (struct
      include Il.Iter.Skip
      let visit_exp (e : exp) =
        match e.it with
        | CallE (f, _) when rewriting source f.it -> found := true
        | _ -> ()
    end)
  in
  V.exp exp; !found

let contradicts source s a b =
  not (calls_rewriting source a || calls_rewriting source b)
  &&
  let a = apply s a and b = apply s b in
  match relation a, relation b with
  | Some (r1, x1, y1), Some (r2, x2, y2) ->
      let direct = same x1 x2 && same y1 y2 and reverse = same x1 y2 && same y1 x2 in
      (direct && List.mem (r1, r2) [Eq, Ne; Ne, Eq; Eq, Lt; Lt, Eq])
      || (reverse && List.mem (r1, r2) [Lt, Lt; Lt, Le; Le, Lt; Eq, Ne; Ne, Eq; Eq, Lt; Lt, Eq])
      || (r1 = Eq && r2 = Eq && same x1 x2 && clash [] y1 y2)
      || (r1 = Eq && r2 = Eq
          && match x1.it, x2.it with
             | CallE (f, args), CallE (g, args') when f.it <> g.it ->
                 unfolded source (f.it, args, y1) (g.it, args', y2)
             | _ -> false)
  | _ -> false

(* Whether clauses c1 (earlier) and c2 may both apply: None if their heads
   clash, Some true if they are proven exclusive, Some false otherwise. *)
let exclusive source c1 c2 =
  let DefD (_, a1, e1, p1) = c1.it and DefD (_, a2, e2, p2) = c2.it in
  let a1, _, p1 = rename "1" (a1, e1, p1) in
  let a2, _, p2 = rename "2" (a2, e2, p2) in
  match unify_args [] a1 a2 with
  | exception Clash -> None
  | exception Unknown -> Some false
  | s ->
      let c1 = conditions p1 and c2 = conditions p2 in
      Some (List.exists (fun a -> List.exists (fun b -> contradicts source s a b) c2) c1)

let analyze source =
  definitions source
  |> List.filter_map (fun (id, _, clauses) ->
       let hints = definition_hints source id.it in
       let otherwise =
         List.exists
           (fun clause ->
             let DefD (_, _, _, prems) = clause.it in
             List.exists (fun prem -> prem.it = ElsePr) prems)
           clauses
       in
       if has "builtin" hints || otherwise || List.length clauses < 2 then None
       else
         let rec pairs = function
           | [] -> []
           | c :: rest -> List.map (fun c' -> c, c') rest @ pairs rest
         in
         let verdicts = List.filter_map (fun (c1, c2) -> exclusive source c1 c2) (pairs clauses) in
         if verdicts <> [] && List.for_all Fun.id verdicts then
           Some {target = Definition id.it; hint = "maude_disjoint"; status = Proven;
                 reason = Printf.sprintf "%d overlapping clause pair(s), each with contradicting conditions"
                     (List.length verdicts)}
         else None)
