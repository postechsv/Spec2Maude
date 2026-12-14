(* Transitivity of a relation on its last two arguments, for maude_subsume.

   Goal: S(p, a, m) and S(p, m, c) give S(p, a, c), for every a, m, c, where
   the middle m satisfies some known facts (judgements on m). Facts grow by
   inversion: a fact F(..) of a relation F with one rule gives that rule's
   premises (3.0: Reftype_ok({}, REF NULL? ht) gives Heaptype_ok({}, ht)).

   - A transitivity rule S(p, x, z) :- S(p, x, y), S(p, y, z), Q(y) .. proves
     the goal when every other premise Q holds of the middle by the facts
     (3.0 Heaptype_sub/trans with Heaptype_ok of the middle).
   - Otherwise every pair of rules r1, r2 of S is composed: unify the
     conclusion of r1 with S(p, a, m) and that of r2 with S(p, m, c); a clash
     means the pair cannot occur. Else some rule r3 concludes S(p, a, c), and
     each of its premises is a premise of r1 or r2, or T(q, u, w) from T(q, u, v)
     of r1 and T(q, v, w) of r2 with T transitive by the same argument
     (3.0 Reftype_sub: nonnull, null and Heaptype_sub).

   The search goes two relations deep (Reftype_sub, then Heaptype_sub).
   Rule premises are not otherwise used, so the argument is sound for the
   source rules as written; a failure means only "not proven". *)

open Util.Source
open Il.Ast
open Source
module D = Disjoint

type judgement = string * exp list

let rules_of source name =
  List.find_map
    (fun (id, mixop, _, rules) -> if id.it = name then Some (mixop, rules) else None)
    (relations source)

let judgement prem =
  match prem.it with
  | RulePr (id, _, mixop, exp) -> Some (id.it, components mixop exp)
  | IfPr _ | LetPr _ | ElsePr | IterPr _ -> None

let same s ((r1, xs1) : judgement) ((r2, xs2) : judgement) =
  r1 = r2
  && List.length xs1 = List.length xs2
  && List.for_all2 (fun a b -> Il.Eq.eq_exp (D.apply s a) (D.apply s b)) xs1 xs2

let same_condition s prem prem' =
  match prem.it, prem'.it with
  | IfPr e, IfPr e' -> Il.Eq.eq_exp (D.apply s e) (D.apply s e')
  | _ -> false

let fresh = ref 0

let rec product = function
  | [] -> [[]]
  | xs :: rest -> List.concat_map (fun x -> List.map (fun r -> x :: r) (product rest)) xs

(* A closed optional e? in a conclusion (REF NULL? ht) stands for ?() and ?(e). *)
let rec options (exp : exp) =
  let at it = {exp with it} in
  match exp.it with
  | IterE (e, (Opt, [])) when Names.is_empty Il.Free.(free_exp e).varid ->
      [at (OptE None); at (OptE (Some e))]
  | CaseE (mixop, e, check) -> List.map (fun e -> at (CaseE (mixop, e, check))) (options e)
  | TupE es -> List.map (fun es -> at (TupE es)) (product (List.map options es))
  | SubE (e, t1, t2) -> List.map (fun e -> at (SubE (e, t1, t2))) (options e)
  | _ -> [exp]

(* A rule renamed apart, one instance per choice of its closed optionals:
   conclusion arguments as written (with their types), renamed, and the
   renamed premises. *)
type instance = {original : exp list; args : exp list; prems : prem list}

let instances source name rule =
  incr fresh;
  let mixop = fst (Option.get (rules_of source name)) in
  let RuleD (_, _, _, exp, prems) = rule.it in
  let original = product (List.map options (components mixop exp)) in
  let _, exp, prems = D.rename (string_of_int !fresh) ([], exp, prems) in
  List.map2 (fun original args -> {original; args; prems})
    original (product (List.map options (components mixop exp)))

(* Whether a conclusion pattern, as written, matches every value of the goal
   at its position. Unification erases injections, variable types and
   iteration lengths (Disjoint.strip); a rule used to conclude a goal must
   not depend on them. Only the shapes below are accepted: a variable whose
   type includes the goal's (the goal's note is the type of its position,
   which includes the values it stands for), a case, tuple, list or option
   compared part by part, an identity iteration x* against an iteration, a
   literal. Anything else, an injection or an iteration of a given length
   (x^n, x+) among them, fails. *)
let rec admits source (pattern : exp) (goal : exp) =
  match pattern.it, goal.it with
  | VarE _, _ -> Il.Eval.sub_typ source.env goal.note pattern.note
  | CaseE (m1, a1, _), CaseE (m2, a2, _) -> Xl.Mixop.eq m1 m2 && admits source a1 a2
  | TupE p1, TupE g1 | ListE p1, ListE g1 ->
      List.length p1 = List.length g1 && List.for_all2 (admits source) p1 g1
  | OptE None, OptE None -> true
  | OptE (Some p1), OptE (Some g1) -> admits source p1 g1
  | IterE ({it = VarE x; _}, ((List | Opt), [(x', {it = VarE _; _})])), IterE _ when x.it = x'.it ->
      Il.Eval.sub_typ source.env goal.note pattern.note
  | (NumE _ | BoolE _ | TextE _), _ -> Il.Eq.eq_exp pattern goal
  | _ -> false

let admits source pattern goal = try admits source pattern goal with _ -> false

let admits_all source patterns goals =
  List.length patterns = List.length goals && List.for_all2 (admits source) patterns goals

(* s' only binds new variables: the terms xs are not specialized. *)
let keeps s s' xs = List.for_all (fun x -> Il.Eq.eq_exp (D.apply s x) (D.apply s' x)) xs

let unify_all s xs ys =
  if List.length xs <> List.length ys then raise D.Clash else List.fold_left2 D.unify s xs ys

(* The facts and what inverting single-rule relations adds, to a depth. *)
let rec invert source depth s facts =
  if depth = 0 then facts
  else
    let more =
      List.concat_map
        (fun (name, args) ->
          match rules_of source name with
          | Some (_, [rule]) ->
              let matching =
                List.filter_map
                  (fun {args = conclusion; prems; _} ->
                    match unify_all s conclusion args with
                    | s' -> Some (Some (s', prems))
                    | exception D.Clash -> None
                    | exception D.Unknown -> Some None)
                  (instances source name rule)
              in
              begin match matching with
              | [Some (s', prems)] when keeps s s' args ->
                  List.filter_map judgement prems
                  |> List.map (fun (r, xs) -> r, List.map (D.apply s') xs)
              | _ -> []
              end
          | _ -> [])
        facts
    in
    if more = [] then facts else facts @ invert source (depth - 1) s more

let split xs =
  match List.rev xs with
  | right :: left :: prefix -> Some (List.rev prefix, left, right)
  | _ -> None

let var name (like : exp) = VarE (name $ no_region) $$ no_region % like.note

(* S(p, a, m), S(p, m, c), facts on m |- S(p, a, c). *)
let rec transitive source depth s name prefix a m c facts =
  depth > 0
  &&
  match rules_of source name with
  | None -> false
  | Some (_, rules) ->
      List.exists (by_rule source s name prefix a m c facts) (List.concat_map (instances source name) rules)
      || compose source depth s name prefix a m c facts rules

(* A transitivity rule whose other premises hold of the middle. *)
and by_rule source s name prefix a m c facts {original; args = conclusion; prems} =
  match split conclusion with
  | Some (p, ({it = VarE x; _}), ({it = VarE z; _}))
    when x.it <> z.it && admits_all source original (List.map (D.apply s) prefix @ [a; c]) ->
      (* both S premises have the conclusion's first arguments p *)
      let same_prefix q = Il.Eq.eq_list Il.Eq.eq_exp q p in
      let middles =
        List.filter_map
          (fun prem ->
            match judgement prem with
            | Some (r, xs) when r = name ->
                begin match split xs with
                | Some (q, {it = VarE x'; _}, {it = VarE y; _}) when x'.it = x.it && same_prefix q -> Some y.it
                | _ -> None
                end
            | _ -> None)
          prems
      in
      List.exists
        (fun y ->
          y <> x.it && y <> z.it
          &&
          let closes =
            List.exists
              (fun prem ->
                match judgement prem with
                | Some (r, xs) when r = name ->
                    begin match split xs with
                    | Some (q, {it = VarE y'; _}, {it = VarE z'; _}) -> y'.it = y && z'.it = z.it && same_prefix q
                    | _ -> false
                    end
                | _ -> false)
              prems
          in
          closes
          &&
          match unify_all s p prefix with
          | exception (D.Clash | D.Unknown) -> false
          | s ->
              let s = (y, m) :: s in
              let facts = invert source 3 s facts in
              List.for_all
                (fun prem ->
                  match judgement prem with
                  | Some (r, xs) when r = name
                      && (match split xs with
                          | Some (q, {it = VarE u; _}, {it = VarE w; _}) ->
                              same_prefix q
                              && ((u.it = x.it && w.it = y) || (u.it = y && w.it = z.it))
                          | _ -> false) -> true
                  | Some j -> List.exists (same s j) facts
                  | None -> false)
                prems)
        middles
  | _ -> false

(* Every pair of rules composes to a rule. Each use of a rule is renamed
   apart (a rule composed with itself has two sets of variables). *)
and compose source depth s name prefix a m c facts rules =
  let fresh () = List.concat_map (instances source name) rules in
  List.for_all
    (fun {args = c1; prems = p1; _} ->
      List.for_all
        (fun {args = c2; prems = p2; _} ->
          match unify_all (unify_all s c1 (prefix @ [a; m])) c2 (prefix @ [m; c]) with
          | exception D.Clash -> true
          | exception D.Unknown -> false
          | s ->
              let facts = invert source 3 s facts in
              List.exists
                (fun {original = o3; args = c3; prems = p3} ->
                  match unify_all s c3 (prefix @ [a; c]) with
                  | exception (D.Clash | D.Unknown) -> false
                  | s3 when not (keeps s s3 (prefix @ [a; c])) -> false
                  | _ when not (admits_all source o3 (List.map (D.apply s) (prefix @ [a; c]))) -> false
                  | s ->
                      List.for_all
                        (fun prem ->
                          match judgement prem with
                          | None -> List.exists (same_condition s prem) (p1 @ p2)
                          | Some j ->
                              List.exists (fun prem' -> Option.fold ~none:false ~some:(same s j) (judgement prem')) (p1 @ p2)
                              || chained source depth s j p1 p2 facts)
                        p3)
                (fresh ()))
        (fresh ()))
    (fresh ())

(* T(q, u, w) from T(q, u, v) in p1 and T(q, v, w) in p2, T transitive. *)
and chained source depth s (t, xs) p1 p2 facts =
  match split xs with
  | None -> false
  | Some (q, u, w) ->
      List.exists
        (fun prem1 ->
          match judgement prem1 with
          | Some (t1, xs1) when t1 = t ->
              begin match split xs1 with
              | Some (q1, u1, v) when same s (t, q @ [u]) (t, q1 @ [u1]) ->
                  List.exists
                    (fun prem2 ->
                      match judgement prem2 with
                      | Some (t2, xs2) when t2 = t ->
                          begin match split xs2 with
                          | Some (q2, v2, w2) when same s (t, q @ [v; w]) (t, q2 @ [v2; w2]) ->
                              let q = List.map (D.apply s) q in
                              transitive source (depth - 1) s t q
                                (D.apply s u) (D.apply s v) (D.apply s w) facts
                          | _ -> false
                          end
                      | _ -> false)
                    p2
              | _ -> false
              end
          | _ -> false)
        p1

(* S(p, a, m) and S(p, m, c) give S(p, a, c), where the facts, stated of
   the term middle, hold of m. *)
let prove source name prefix (middle : exp) facts =
  let a = var "a#" middle and m = var "m#" middle and c = var "c#" middle in
  let facts = List.map (fun (r, xs) -> r, List.map (fun x -> if Il.Eq.eq_exp x middle then m else x) xs) facts in
  transitive source 2 [] name prefix a m c facts

(* S(p, o, o) for the pattern o (S3): a rule of S concludes it without
   instantiating it, and each of its premises is a fact or T(q, u, u) with T
   reflexive at u by the same argument, one level deeper. *)
let rec reflexive source depth name prefix (o : exp) facts =
  depth > 0
  &&
  match rules_of source name with
  | None -> false
  | Some (_, rules) ->
      let goal = prefix @ [o; o] in
      List.exists
        (fun {original; args; prems} ->
          match unify_all [] args goal with
          | exception (D.Clash | D.Unknown) -> false
          | s when not (keeps [] s goal) -> false
          | _ when not (admits_all source original goal) -> false
          | s ->
              let facts = invert source 3 s facts in
              List.for_all
                (fun prem ->
                  match judgement prem with
                  | Some j when List.exists (same s j) facts -> true
                  | Some (t, xs) ->
                      begin match split xs with
                      | Some (q, u, w) when Il.Eq.eq_exp (D.apply s u) (D.apply s w) ->
                          reflexive source (depth - 1) t (List.map (D.apply s) q) (D.apply s u) facts
                      | _ -> false
                      end
                  | None -> false)
                prems)
        (List.concat_map (instances source name) rules)
