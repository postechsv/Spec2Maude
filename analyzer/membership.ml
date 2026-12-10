(* The memberships of the builtin Maude files, for maude_kind (Kind).

   A partial builtin (declared with ~>) states where it has a result with
   mb/cmb (translator/builtins): `cmb extend--(MB_M, MB_N, U, MB_I) : Nat
   if MB_I < 2 ^ MB_N .` A call of the builtin has a result when one of its
   memberships provably applies to the call's arguments: each pattern
   matches the argument and each condition holds by the facts known at the
   call (Arith). Arguments not named by a pattern range over their IL types,
   as the memberships say.

   Only the forms the builtin files use are read: variables named MB_x, numbers,
   s _, constructors, mixfix constructors (MB_X X MB_N), and conditions
   over + * ^ rem, size(_), comparisons, == and =/=. A condition in any
   other form is never proved. *)

open Util.Source
open Il.Ast

type term = Var of string | Num of Z.t | Succ of term | App of string * term list

type t = { op : string; args : term list; conds : term list }

(* Lexing: parentheses and commas are tokens; comments are dropped. *)
let tokens text =
  text
  |> String.split_on_char '\n'
  |> List.map (fun line ->
         let cut marker line =
           match Str.search_forward (Str.regexp_string marker) line 0 with
           | i -> String.sub line 0 i
           | exception Not_found -> line
         in
         line |> cut "---" |> cut "***")
  |> String.concat " "
  |> Str.global_replace (Str.regexp "\\([(),]\\)") " \\1 "
  |> Str.split (Str.regexp "[ \t\r]+")

let binary =
  [ "^", 29; "*", 31; "rem", 31; "quo", 31; "+", 33; "<", 37; "<=", 37; ">", 37; ">=", 37;
    "==", 51; "=/=", 51; "and", 55; "or", 59 ]

let is_var name = String.length name > 3 && String.sub name 0 3 = "MB_"

(* A Pratt parser; a constructor name between two terms is mixfix. *)
let rec expr prec toks =
  let lhs, toks = primary toks in
  let rec loop lhs toks =
    match toks with
    | op :: rest when List.mem_assoc op binary && List.assoc op binary <= prec ->
        let p = List.assoc op binary in
        let rhs, rest = expr (if op = "^" then p else p - 1) rest in
        loop (App (op, [lhs; rhs])) rest
    | c :: rest
      when prec >= 40 && c <> "," && c <> ")" && c <> ":" && c <> "if" && c <> "." && c <> "/\\"
           && not (List.mem_assoc c binary || is_var c) ->
        let rhs, rest = expr 39 rest in
        loop (App ("_" ^ c ^ "_", [lhs; rhs])) rest
    | _ -> lhs, toks
  in
  loop lhs toks

and primary = function
  | "(" :: rest ->
      let e, rest = expr 100 rest in
      (match rest with ")" :: rest -> e, rest | _ -> failwith "membership: )")
  | "s" :: rest -> let e, rest = primary rest in Succ e, rest
  | name :: "(" :: rest ->
      let rec args acc toks =
        let e, toks = expr 100 toks in
        match toks with
        | "," :: toks -> args (e :: acc) toks
        | ")" :: toks -> List.rev (e :: acc), toks
        | _ -> failwith "membership: argument list"
      in
      let args, rest = args [] rest in
      App (name, args), rest
  | name :: rest ->
      (match Z.of_string name with
       | n -> Num n, rest
       | exception _ -> if is_var name then Var name, rest else App (name, []), rest)
  | [] -> failwith "membership: end"

let rec statements = function
  | ("mb" | "cmb") :: rest ->
      let lhs, rest = expr 100 rest in
      let rest = match rest with ":" :: _sort :: rest -> rest | _ -> failwith "membership: sort" in
      let rec conds acc toks =
        let c, toks = expr 100 toks in
        match toks with
        | "/\\" :: toks -> conds (c :: acc) toks
        | "." :: toks -> List.rev (c :: acc), toks
        | _ -> failwith "membership: condition"
      in
      let conds, rest =
        match rest with
        | "if" :: rest -> conds [] rest
        | "." :: rest -> [], rest
        | _ -> failwith "membership: end of statement"
      in
      (match lhs with
       | App (op, args) -> { op; args; conds } :: statements rest
       | _ -> statements rest)
  | _ :: rest -> statements rest
  | [] -> []

let parse text = statements (tokens text)

(* Matching a call. *)

let nat at = NumT `NatT $ at
let number at n = NumE (`Nat n) $$ at % nat at

(* The number an argument denotes in Maude: the payload of a one-field
   numeric case (iN: `%`(i)), else the argument itself. *)
let numeric source (exp : exp) =
  let rec wrapper (typ : typ) depth =
    match Il.Eval.reduce_typdef source.Source.env (Source.reduce source typ) with
    | Ok {it = VariantT [(m, ({it = TupT [(_, {it = NumT _; _})]; _}, _, _), _)]; _} -> Some m
    | Ok {it = AliasT t; _} when depth < 4 -> wrapper t (depth + 1)
    | _ | exception _ -> None
  in
  match wrapper exp.note 0 with
  | Some m -> ProjE (UncaseE (exp, m) $$ exp.at % (TupT [] $ exp.at), 0) $$ exp.at % nat exp.at
  | None -> exp

let reduce source exp = match Il.Eval.reduce_exp source.Source.env exp with Ok e | Error e -> e
let rec strip (exp : exp) = match exp.it with SubE (e, _, _) -> strip e | _ -> exp

let atoms mixop =
  let names = ref [] in
  Xl.Mixop.iter_atoms (fun a -> names := Xl.Atom.to_string a :: !names) mixop;
  List.rev !names

let rec bind source facts call env term (arg : arg) =
  match term, arg.it with
  | Var v, _ ->
      begin match List.assoc_opt v env with
      | None -> Some ((v, arg) :: env)
      | Some a -> if Il.Print.string_of_arg a = Il.Print.string_of_arg arg then Some env else None
      end
  | Num n, ExpA e ->
      begin match (reduce source (numeric source e)).it with
      | NumE (`Nat m | `Int m) when Z.equal m n -> Some env
      | _ -> None
      end
  | Succ (Var v), ExpA e when not (List.mem_assoc v env) ->
      let e = numeric source e in
      begin match List.exists (Arith.le_lin (Arith.num Z.one)) (Arith.range facts call e).los with
      | true ->
          let pred = BinE (`SubOp, `NatT, e, number e.at Z.one) $$ e.at % nat e.at in
          Some ((v, ExpA pred $ arg.at) :: env)
      | _ -> None
      end
  | App (c, ts), ExpA e ->
      begin match (strip (reduce source e)).it with
      | CaseE (m, payload, _)
        when atoms m = List.filter (( <> ) "") (String.split_on_char '_' c) ->
          let es = match payload.it with TupE es -> es | _ -> [payload] in
          if List.length es <> List.length ts then None
          else
            List.fold_left2
              (fun env t e -> Option.bind env (fun env -> bind source facts call env t (ExpA e $ e.at)))
              (Some env) ts es
      | _ -> None
      end
  | _ -> None

(* A condition as an IL expression over the bound arguments. *)
let rec condition source env at term : exp option =
  let ( let* ) = Option.bind in
  let bin op a b =
    let* a = condition source env at a in
    let* b = condition source env at b in
    Some (BinE (op, `NatT, a, b) $$ at % nat at)
  in
  let cmp op a b =
    let* a = condition source env at a in
    let* b = condition source env at b in
    Some (CmpE (op, `NatT, a, b) $$ at % (BoolT $ at))
  in
  match term with
  | Var v ->
      begin match List.assoc_opt v env with
      | Some {it = ExpA e; _} -> Some (numeric source e)
      | _ -> None
      end
  | Num n -> Some (number at n)
  | Succ t -> bin `AddOp t (Num Z.one)
  | App ("+", [a; b]) -> bin `AddOp a b
  | App ("*", [a; b]) -> bin `MulOp a b
  | App ("^", [a; b]) -> bin `PowOp a b
  | App ("rem", [a; b]) -> bin `ModOp a b
  | App ("size", [Var v]) ->
      begin match List.assoc_opt v env with
      | Some {it = ExpA e; _} -> Some (LenE e $$ at % nat at)
      | _ -> None
      end
  | App ("<", [a; b]) -> cmp `LtOp a b
  | App ("<=", [a; b]) -> cmp `LeOp a b
  | App (">", [a; b]) -> cmp `GtOp a b
  | App (">=", [a; b]) -> cmp `GeOp a b
  | App ("==", [a; b]) -> cmp `EqOp a b
  | App ("=/=", [a; b]) -> cmp `NeOp a b
  | _ -> None

let proves source facts call env at term =
  match condition source env at term with
  | None -> false
  | Some c ->
      match (reduce source c).it with
      | BoolE b -> b
      | CmpE (op, _, a, b) -> Arith.holds facts call op a b
      | _ -> false

(* Whether a membership of op applies to the call's arguments. *)
let applies source facts call memberships op (args : arg list) at =
  List.exists
    (fun m ->
      m.op = op
      && List.length m.args = List.length args
      && match
           List.fold_left2
             (fun env t a -> Option.bind env (fun env -> bind source facts call env t a))
             (Some []) m.args args
         with
         | None -> false
         | Some env -> List.for_all (proves source facts call env at) m.conds)
    memberships
