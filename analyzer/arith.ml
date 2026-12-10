(* Bounds of IL numbers, for maude_kind (Kind).

   A bound is linear over atoms: a variable or projection, or a power of 2,
   each with a known lower bound (a nat is >= 0, 2^e >= 1). A range is a
   set of lower and a set of upper bounds, each sound alone: a key is its
   own bound (i_1 <= i_1), so a condition between two keys is kept
   (i_1 > i_2), next to constant bounds (2^(N-1) <= 2^30 for N < 32). Facts
   give bounds to keys (a variable or a projection of one), numbers a key
   differs from, and the expressions a premise that held has evaluated
   (they have values).

   Everything here proves a claim or gives up: a range is only ever
   widened by an unknown operation, never guessed. *)

open Util.Source
open Il.Ast

(* Linear forms: constant plus coefficient * atom. *)

type lin = { const : Z.t; terms : (string * (Z.t * Z.t option)) list }  (* atom -> coefficient, atom's lower bound *)

let num n = { const = n; terms = [] }
let atom key low = { const = Z.zero; terms = [ (key, (Z.one, low)) ] }

let add a b =
  let terms =
    List.fold_left
      (fun acc (k, (c, low)) ->
        match List.assoc_opt k acc with
        | Some (c', _) -> (k, (Z.add c c', low)) :: List.remove_assoc k acc
        | None -> (k, (c, low)) :: acc)
      a.terms b.terms
  in
  { const = Z.add a.const b.const; terms = List.filter (fun (_, (c, _)) -> not (Z.equal c Z.zero)) terms }

let scale k a =
  if Z.equal k Z.zero then num Z.zero
  else { const = Z.mul k a.const; terms = List.map (fun (key, (c, low)) -> key, (Z.mul k c, low)) a.terms }

let sub a b = add a (scale Z.minus_one b)
let constant a = if a.terms = [] then Some a.const else None

(* The least value of a form: every atom at its lower bound; unknown when
   an atom with a negative coefficient (or no lower bound) occurs. *)
let least a =
  List.fold_left
    (fun acc (_, (c, low)) ->
      match acc, low with
      | Some v, Some low when Z.geq c Z.zero -> Some (Z.add v (Z.mul c low))
      | _ -> None)
    (Some a.const) a.terms

let nonneg a = match least a with Some v -> Z.geq v Z.zero | None -> false

let show a =
  String.concat " + "
    (Z.to_string a.const
     :: List.map (fun (k, (c, _)) -> Z.to_string c ^ "*" ^ k) (List.sort compare a.terms))

(* Ranges. *)

type range = { los : lin list; his : lin list }

let unknown = { los = []; his = [] }
let exact a = { los = [a]; his = [a] }

(* At most 8 bounds are kept, so that sums of sums stay small. *)
let cap bounds = List.filteri (fun i _ -> i < 8) (List.sort_uniq compare bounds)
let pairs f xs ys = cap (List.concat_map (fun x -> List.map (f x) ys) xs)

let le_lin a b = nonneg (sub b a)
let lt_lin a b = nonneg (sub (sub b a) (num Z.one))

(* The constant a range is, if it is one. *)
let value r =
  List.find_map
    (fun l -> match constant l with
       | Some c when List.exists (fun h -> constant h = Some c) r.his -> Some c
       | _ -> None)
    r.los

(* Facts. *)

type facts =
  { ranges : (string * range) list
  ; differs : (string * Z.t) list
  ; defined : string list  (* printed expressions known to have values *)
  }

let none = { ranges = []; differs = []; defined = [] }

(* The key of a variable or of a projection of one, through conversions;
   a length is its own key (|xs|). *)
let rec key (exp : exp) =
  match exp.it with
  | ProjE ({it = UncaseE ({it = CaseE (_, {it = TupE es; _}, _); _}, _); _}, i) when i < List.length es ->
      key (List.nth es i)
  | VarE x -> Some x.it
  | ProjE (e, i) -> Option.map (fun k -> k ^ "." ^ string_of_int i) (key e)
  | UncaseE (e, _) -> key e
  | CvtE (e, _, _) | SubE (e, _, _) -> key e
  | LenE _ -> Some (Il.Print.string_of_exp exp)
  | _ -> None

let rec strip (exp : exp) = match exp.it with CvtE (e, _, _) | SubE (e, _, _) -> strip e | _ -> exp

(* The key that facts about exp are kept under: its key, or its text for
   another expression that is not a number ($signed_(K, i), i \ 2^K). *)
let fact_key (exp : exp) =
  match key exp with
  | Some k -> Some k
  | None -> (match (strip exp).it with NumE _ -> None | _ -> Some (Il.Print.string_of_exp (strip exp)))

let is_nat (exp : exp) = match (strip exp).note.it with NumT `NatT -> true | _ -> false

let key_range facts k nat =
  let given = Option.value (List.assoc_opt k facts.ranges) ~default:unknown in
  let self = atom k (if nat then Some Z.zero else None) in
  let bump l =
    match constant l with
    | Some d when List.mem (k, d) facts.differs -> add l (num Z.one)
    | _ -> l
  in
  { los = cap (self :: List.map bump given.los); his = cap (self :: given.his) }

let power (a : lin) =
  match constant a with
  | Some k when Z.geq k Z.zero && Z.leq k (Z.of_int 4096) -> Some (num (Z.pow (Z.of_int 2) (Z.to_int k)))
  | Some _ -> None
  | None -> Some (atom ("2^(" ^ show a ^ ")") (Some Z.one))

(* The range of exp; call gives the range of a call, when it knows one. *)
let rec range facts call (exp : exp) : range =
  let base = computed facts call exp in
  match key exp, fact_key exp with
  | None, Some k when List.mem_assoc k facts.ranges ->
      let given = List.assoc k facts.ranges in
      { los = cap (base.los @ given.los); his = cap (base.his @ given.his) }
  | _ -> base

and computed facts call (exp : exp) : range =
  let r = range facts call in
  let scaled k (a : range) =
    if Z.geq k Z.zero then { los = List.map (scale k) a.los; his = List.map (scale k) a.his }
    else { los = List.map (scale k) a.his; his = List.map (scale k) a.los }
  in
  match exp.it with
  | NumE (`Nat n | `Int n) -> exact (num n)
  | CvtE (e, _, _) | SubE (e, _, _) -> r e
  | ProjE ({it = UncaseE ({it = CaseE (_, {it = TupE es; _}, _); _}, _); _}, i) when i < List.length es ->
      r (List.nth es i)
  | UnE (`MinusOp, _, e) -> scaled Z.minus_one (r e)
  | UnE (`PlusOp, _, e) -> r e
  | BinE (`AddOp, _, e1, e2) ->
      let a = r e1 and b = r e2 in { los = pairs add a.los b.los; his = pairs add a.his b.his }
  | BinE (`SubOp, _, e1, e2) ->
      let a = r e1 and b = r e2 in { los = pairs sub a.los b.his; his = pairs sub a.his b.los }
  | BinE (`MulOp, _, e1, e2) ->
      let a = r e1 and b = r e2 in
      begin match value a, value b with
      | Some k, _ -> scaled k b
      | _, Some k -> scaled k a
      | None, None -> unknown
      end
  | BinE (`PowOp, `NatT, {it = NumE (`Nat two); _}, e) when Z.equal two (Z.of_int 2) ->
      let a = r e in
      { los = cap (num Z.one :: List.filter_map power a.los); his = cap (List.filter_map power a.his) }
  | BinE (`ModOp, _, e1, e2) ->
      let a = r e1 and b = r e2 in
      if List.exists nonneg a.los && List.exists (le_lin (num Z.one)) b.los then
        { los = [num Z.zero]; his = List.map (fun h -> sub h (num Z.one)) b.his }
      else unknown
  | BinE (`DivOp, `NatT, e1, e2) ->
      let a = r e1 and b = r e2 in
      if List.exists nonneg a.los && List.exists (le_lin (num Z.one)) b.los then
        { los = [num Z.zero]; his = a.his }
      else unknown
  | CallE _ -> Option.value (call facts exp) ~default:unknown
  | LenE {it = ListE es; _} -> exact (num (Z.of_int (List.length es)))
  | _ ->
      match key exp with
      | Some k -> key_range facts k (is_nat exp)
      | None -> unknown

let exists2 f xs ys = List.exists (fun x -> List.exists (f x) ys) xs

(* Whether a comparison surely holds. *)
let holds facts call op e1 e2 =
  let a = range facts call e1 and b = range facts call e2 in
  match op with
  | `LtOp -> exists2 lt_lin a.his b.los
  | `LeOp -> exists2 le_lin a.his b.los
  | `GtOp -> exists2 lt_lin b.his a.los
  | `GeOp -> exists2 le_lin b.his a.los
  | `EqOp -> (match value a, value b with Some x, Some y -> Z.equal x y | _ -> false)
  | `NeOp ->
      let differs e1 b =
        match key e1, value b with
        | Some k, Some d -> List.mem (k, d) facts.differs
        | _ -> false
      in
      differs e1 b || differs e2 a || exists2 lt_lin a.his b.los || exists2 lt_lin b.his a.los

let compare_holds op x y =
  match op with
  | `LtOp -> Z.lt x y | `LeOp -> Z.leq x y | `GtOp -> Z.gt x y | `GeOp -> Z.geq x y
  | `EqOp -> Z.equal x y | `NeOp -> not (Z.equal x y)

(* Facts that no input satisfies. *)
let impossible facts = { facts with ranges = ("false", { los = [num Z.one]; his = [num Z.zero] }) :: facts.ranges }

let rec subexpressions (exp : exp) =
  let here = Il.Print.string_of_exp exp in
  here
  :: (match exp.it with
     | UnE (_, _, e) | CvtE (e, _, _) | SubE (e, _, _) | ProjE (e, _) | UncaseE (e, _) | TheE e | LenE e | DotE (e, _) | LiftE e ->
         subexpressions e
     | BinE (_, _, a, b) | CmpE (_, _, a, b) | IdxE (a, b) | CatE (a, b) | CompE (a, b) | MemE (a, b) ->
         subexpressions a @ subexpressions b
     | CallE (_, args) -> List.concat_map (fun a -> match a.it with ExpA e -> subexpressions e | _ -> []) args
     | TupE es | ListE es -> List.concat_map subexpressions es
     | CaseE (_, e, _) | OptE (Some e) -> subexpressions e
     | _ -> [])

let negate = function
  | `LtOp -> `GeOp | `GeOp -> `LtOp | `GtOp -> `LeOp | `LeOp -> `GtOp | `EqOp -> `NeOp | `NeOp -> `EqOp

(* The facts after a condition held: a comparison of a key bounds it, and
   the operands of an ordering that held have values (in Maude, _<_ holds
   only of numbers, while == or or may hold of a term without a value). *)
let rec assume facts call (cond : exp) =
  let facts =
    match cond.it with
    | CmpE ((`LtOp | `LeOp | `GtOp | `GeOp), _, _, _) -> { facts with defined = subexpressions cond @ facts.defined }
    | _ -> facts
  in
  match cond.it with
  | BinE (`AndOp, _, a, b) -> assume (assume facts call a) call b
  | BinE (`OrOp, _, a, b) -> join facts (assume facts call a) (assume facts call b)
  | CmpE (op, _, e1, e2) ->
      begin match value (range facts call e1), value (range facts call e2) with
      | Some x, Some y when not (compare_holds op x y) -> impossible facts
      | _ -> bound facts call op e1 e2
      end
  | BoolE false -> impossible facts
  | _ -> facts

(* Either of two extensions of facts: a key keeps the hull of its constant
   bounds ((i = 0) \/ (i = 1): 0 <= i <= 1). *)
and join facts a b =
  let best pick bounds = List.fold_left (fun acc l -> match acc, constant l with
      | None, c -> c | Some x, Some c -> Some (pick x c) | acc, None -> acc) None bounds in
  let hull (k, (r : range)) =
    match List.assoc_opt k b.ranges with
    | Some r' ->
        let side pick worse x y = match best pick x, best pick y with
          | Some x, Some y -> [num (worse x y)] | _ -> [] in
        Some (k, { los = side Z.max Z.min r.los r'.los; his = side Z.min Z.max r.his r'.his })
    | None -> None
  in
  { facts with ranges = List.filter_map hull a.ranges @ facts.ranges }

and bound facts call op e1 e2 =
  let set k (f : range -> range) =
    let old = Option.value (List.assoc_opt k facts.ranges) ~default:unknown in
    { facts with ranges = (k, f old) :: List.remove_assoc k facts.ranges }
  in
  let constrain k op other =
    let b = range facts call other in
    let less d = List.map (fun h -> sub h (num d)) in
    let more d = List.map (fun l -> add l (num d)) in
    match op with
    | `LtOp -> set k (fun r -> { r with his = cap (r.his @ less Z.one b.his) })
    | `LeOp -> set k (fun r -> { r with his = cap (r.his @ b.his) })
    | `GtOp -> set k (fun r -> { r with los = cap (r.los @ more Z.one b.los) })
    | `GeOp -> set k (fun r -> { r with los = cap (r.los @ b.los) })
    | `EqOp -> set k (fun r -> { los = cap (r.los @ b.los); his = cap (r.his @ b.his) })
    | `NeOp ->
        begin match value b with
        | Some d -> { facts with differs = (k, d) :: facts.differs }
        | None -> facts
        end
  in
  let mirror = function `LtOp -> `GtOp | `GtOp -> `LtOp | `LeOp -> `GeOp | `GeOp -> `LeOp | op -> op in
  match fact_key e1, fact_key e2 with
  | Some k, _ -> constrain k op e2
  | None, Some k -> constrain k (mirror op) e1
  | None, None -> facts

(* The facts that a negated comparison gives. *)
let assume_not facts call (cond : exp) =
  match cond.it with
  | CmpE (op, _, e1, e2) -> bound facts call (negate op) e1 e2
  | _ -> facts

(* The facts without those about names that an iteration binds anew. *)
let forget facts names =
  let root k = List.hd (String.split_on_char '.' k) in
  let keep k = not (List.mem (root k) names) in
  { ranges = List.filter (fun (k, _) -> keep k) facts.ranges
  ; differs = List.filter (fun (k, _) -> keep k) facts.differs
  ; defined = [] }

let defined facts (exp : exp) = List.mem (Il.Print.string_of_exp exp) facts.defined

(* Facts no input satisfies: a key with an upper bound below a lower one. *)
let contradictory facts =
  List.exists
    (fun (k, _) -> let r = key_range facts k false in exists2 lt_lin r.his r.los)
    facts.ranges

(* The bounds that hold of every range of a list (the values of the clauses
   of a call): a bound of one that is below (above) a bound of each. *)
let union = function
  | [] -> unknown
  | ranges ->
      let all side better =
        List.filter
          (fun b -> List.for_all (fun r -> List.exists (better b) (side r)) ranges)
          (List.concat_map side ranges)
      in
      { los = cap (all (fun r -> r.los) le_lin); his = cap (all (fun r -> r.his) (fun b h -> le_lin h b)) }
