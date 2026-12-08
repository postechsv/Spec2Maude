(* Dump the elaborated SpecTec IL script as JSON for the Lean importer
   (lean/Spec2MaudeLean/IL/Json.lean). The script is loaded exactly as
   spec2maude.ml loads it: parse every file, then elaborate.

   Format: a constructor is an array whose first element is its OCaml name,
   followed by its arguments in ast.ml order; a list is an array; an option
   is null or its value; an id is a string. Big numbers are decimal strings.
   Kept from the phrase records: the note type of every exp and path, and
   the source region of every def, inst, rule, clause, prod, and prem.
   Dropped: other regions and the atom info record. A hint expression (an
   EL expression) is kept as its printed text. *)

open Il.Ast
open Util.Source

let buf = Buffer.create (1 lsl 20)
let add = Buffer.add_string buf

let str s =
  add "\"";
  String.iter
    (fun c ->
      match c with
      | '"' -> add "\\\""
      | '\\' -> add "\\\\"
      | '\n' -> add "\\n"
      | '\r' -> add "\\r"
      | '\t' -> add "\\t"
      | c when Char.code c < 0x20 -> add (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char buf c)
    s;
  add "\""

let int n = add (string_of_int n)

let list f xs =
  add "[";
  List.iteri (fun i x -> if i > 0 then add ","; f x) xs;
  add "]"

let option f = function None -> add "null" | Some x -> f x

(* A constructor with its arguments, each written by a thunk. *)
let node tag args =
  add "[";
  str tag;
  List.iter (fun f -> add ","; f ()) args;
  add "]"

let id (x : id) = str x.it

let region (r : region) =
  node "Region"
    [ (fun () -> str r.left.file); (fun () -> int r.left.line); (fun () -> int r.left.column)
    ; (fun () -> int r.right.line); (fun () -> int r.right.column) ]

let atom (a : atom) =
  match a.it with
  | Xl.Atom.Atom s -> node "Atom" [(fun () -> str s)]
  | _ -> node "Sym" [(fun () -> str (Xl.Atom.to_string a))]

let rec mixop (m : mixop) =
  match m with
  | Xl.Mixop.Arg () -> node "Arg" []
  | Atom a -> node "Atom" [(fun () -> atom a)]
  | Brack (a1, m, a2) -> node "Brack" [(fun () -> atom a1); (fun () -> mixop m); (fun () -> atom a2)]
  | Infix (m1, a, m2) -> node "Infix" [(fun () -> mixop m1); (fun () -> atom a); (fun () -> mixop m2)]
  | Seq ms -> node "Seq" [(fun () -> list mixop ms)]

let numtyp (t : numtyp) =
  str (match t with `NatT -> "NatT" | `IntT -> "IntT" | `RatT -> "RatT" | `RealT -> "RealT")

let optyp (t : optyp) =
  match t with `BoolT -> str "BoolT" | #Xl.Num.typ as t -> numtyp t

let num (n : num) =
  match n with
  | `Nat n -> node "Nat" [(fun () -> str (Z.to_string n))]
  | `Int i -> node "Int" [(fun () -> str (Z.to_string i))]
  | `Rat q -> node "Rat" [(fun () -> str (Z.to_string (Q.num q))); (fun () -> str (Z.to_string (Q.den q)))]
  | `Real r -> node "Real" [(fun () -> str (Printf.sprintf "%.17g" r))]

let unop (op : unop) =
  str (match op with `NotOp -> "NotOp" | `PlusOp -> "PlusOp" | `MinusOp -> "MinusOp")

let binop (op : binop) =
  str
    (match op with
     | `AndOp -> "AndOp" | `OrOp -> "OrOp" | `ImplOp -> "ImplOp" | `EquivOp -> "EquivOp"
     | `AddOp -> "AddOp" | `SubOp -> "SubOp" | `MulOp -> "MulOp" | `DivOp -> "DivOp"
     | `ModOp -> "ModOp" | `PowOp -> "PowOp")

let cmpop (op : cmpop) =
  str
    (match op with
     | `EqOp -> "EqOp" | `NeOp -> "NeOp" | `LtOp -> "LtOp" | `GtOp -> "GtOp"
     | `LeOp -> "LeOp" | `GeOp -> "GeOp")

let check c = str (match c with Unchecked -> "Unchecked" | Checked -> "Checked")

let hint (h : hint) =
  node "Hint" [(fun () -> id h.hintid); (fun () -> str (El.Print.string_of_exp h.hintexp))]

let rec iter (it : iter) =
  match it with
  | Opt -> node "Opt" []
  | List -> node "List" []
  | List1 -> node "List1" []
  | ListN (e, x) -> node "ListN" [(fun () -> exp e); (fun () -> option id x)]

and typ (t : typ) =
  match t.it with
  | VarT (x, args) -> node "VarT" [(fun () -> id x); (fun () -> list arg args)]
  | BoolT -> node "BoolT" []
  | NumT nt -> node "NumT" [(fun () -> numtyp nt)]
  | TextT -> node "TextT" []
  | TupT xts -> node "TupT" [(fun () -> list (fun (x, t) -> add "["; id x; add ","; typ t; add "]") xts)]
  | IterT (t, it) -> node "IterT" [(fun () -> typ t); (fun () -> iter it)]

and deftyp (dt : deftyp) =
  match dt.it with
  | AliasT t -> node "AliasT" [(fun () -> typ t)]
  | StructT fs -> node "StructT" [(fun () -> list typfield fs)]
  | VariantT cs -> node "VariantT" [(fun () -> list typcase cs)]

and typfield (a, (t, qs, ps), hs) =
  node "TypField"
    [ (fun () -> atom a); (fun () -> typ t); (fun () -> list param qs)
    ; (fun () -> list prem ps); (fun () -> list hint hs) ]

and typcase (m, (t, qs, ps), hs) =
  node "TypCase"
    [ (fun () -> mixop m); (fun () -> typ t); (fun () -> list param qs)
    ; (fun () -> list prem ps); (fun () -> list hint hs) ]

(* An exp is the pair [exp', note type]. *)
and exp (e : exp) =
  add "[";
  exp' e.it;
  add ",";
  typ e.note;
  add "]"

and exp' (e : exp') =
  match e with
  | VarE x -> node "VarE" [(fun () -> id x)]
  | BoolE b -> node "BoolE" [(fun () -> add (string_of_bool b))]
  | NumE n -> node "NumE" [(fun () -> num n)]
  | TextE s -> node "TextE" [(fun () -> str s)]
  | UnE (op, t, e1) -> node "UnE" [(fun () -> unop op); (fun () -> optyp t); (fun () -> exp e1)]
  | BinE (op, t, e1, e2) ->
      node "BinE" [(fun () -> binop op); (fun () -> optyp t); (fun () -> exp e1); (fun () -> exp e2)]
  | CmpE (op, t, e1, e2) ->
      node "CmpE" [(fun () -> cmpop op); (fun () -> optyp t); (fun () -> exp e1); (fun () -> exp e2)]
  | TupE es -> node "TupE" [(fun () -> list exp es)]
  | ProjE (e1, i) -> node "ProjE" [(fun () -> exp e1); (fun () -> int i)]
  | CaseE (m, e1, c) -> node "CaseE" [(fun () -> mixop m); (fun () -> exp e1); (fun () -> check c)]
  | UncaseE (e1, m) -> node "UncaseE" [(fun () -> exp e1); (fun () -> mixop m)]
  | OptE eo -> node "OptE" [(fun () -> option exp eo)]
  | TheE e1 -> node "TheE" [(fun () -> exp e1)]
  | StrE (fs, c) -> node "StrE" [(fun () -> list expfield fs); (fun () -> check c)]
  | DotE (e1, a) -> node "DotE" [(fun () -> exp e1); (fun () -> atom a)]
  | CompE (e1, e2) -> node "CompE" [(fun () -> exp e1); (fun () -> exp e2)]
  | ListE es -> node "ListE" [(fun () -> list exp es)]
  | LiftE e1 -> node "LiftE" [(fun () -> exp e1)]
  | MemE (e1, e2) -> node "MemE" [(fun () -> exp e1); (fun () -> exp e2)]
  | LenE e1 -> node "LenE" [(fun () -> exp e1)]
  | CatE (e1, e2) -> node "CatE" [(fun () -> exp e1); (fun () -> exp e2)]
  | IdxE (e1, e2) -> node "IdxE" [(fun () -> exp e1); (fun () -> exp e2)]
  | SliceE (e1, e2, e3) -> node "SliceE" [(fun () -> exp e1); (fun () -> exp e2); (fun () -> exp e3)]
  | UpdE (e1, p, e2) -> node "UpdE" [(fun () -> exp e1); (fun () -> path p); (fun () -> exp e2)]
  | ExtE (e1, p, e2) -> node "ExtE" [(fun () -> exp e1); (fun () -> path p); (fun () -> exp e2)]
  | CallE (x, args) -> node "CallE" [(fun () -> id x); (fun () -> list arg args)]
  | IterE (e1, ie) -> node "IterE" [(fun () -> exp e1); (fun () -> iterexp ie)]
  | CvtE (e1, t1, t2) -> node "CvtE" [(fun () -> exp e1); (fun () -> numtyp t1); (fun () -> numtyp t2)]
  | SubE (e1, t1, t2) -> node "SubE" [(fun () -> exp e1); (fun () -> typ t1); (fun () -> typ t2)]

and expfield (a, e) = add "["; atom a; add ","; exp e; add "]"

(* A path is the pair [path', note type]. *)
and path (p : path) =
  add "[";
  (match p.it with
   | RootP -> node "RootP" []
   | IdxP (p1, e) -> node "IdxP" [(fun () -> path p1); (fun () -> exp e)]
   | SliceP (p1, e1, e2) -> node "SliceP" [(fun () -> path p1); (fun () -> exp e1); (fun () -> exp e2)]
   | DotP (p1, a) -> node "DotP" [(fun () -> path p1); (fun () -> atom a)]);
  add ",";
  typ p.note;
  add "]"

and iterexp ((it, xes) : iterexp) =
  add "[";
  iter it;
  add ",";
  list (fun (x, e) -> add "["; id x; add ","; exp e; add "]") xes;
  add "]"

and sym (g : sym) =
  match g.it with
  | VarG (x, args) -> node "VarG" [(fun () -> id x); (fun () -> list arg args)]
  | NumG n -> node "NumG" [(fun () -> int n)]
  | TextG s -> node "TextG" [(fun () -> str s)]
  | EpsG -> node "EpsG" []
  | SeqG gs -> node "SeqG" [(fun () -> list sym gs)]
  | AltG gs -> node "AltG" [(fun () -> list sym gs)]
  | RangeG (g1, g2) -> node "RangeG" [(fun () -> sym g1); (fun () -> sym g2)]
  | IterG (g1, ie) -> node "IterG" [(fun () -> sym g1); (fun () -> iterexp ie)]
  | AttrG (e, g1) -> node "AttrG" [(fun () -> exp e); (fun () -> sym g1)]

and arg (a : arg) =
  match a.it with
  | ExpA e -> node "ExpA" [(fun () -> exp e)]
  | TypA t -> node "TypA" [(fun () -> typ t)]
  | DefA x -> node "DefA" [(fun () -> id x)]
  | GramA g -> node "GramA" [(fun () -> sym g)]

and param (p : param) =
  match p.it with
  | ExpP (x, t) -> node "ExpP" [(fun () -> id x); (fun () -> typ t)]
  | TypP x -> node "TypP" [(fun () -> id x)]
  | DefP (x, ps, t) -> node "DefP" [(fun () -> id x); (fun () -> list param ps); (fun () -> typ t)]
  | GramP (x, ps, t) -> node "GramP" [(fun () -> id x); (fun () -> list param ps); (fun () -> typ t)]

and prem (p : prem) =
  let at () = region p.at in
  match p.it with
  | RulePr (x, args, m, e) ->
      node "RulePr" [(fun () -> id x); (fun () -> list arg args); (fun () -> mixop m); (fun () -> exp e); at]
  | IfPr e -> node "IfPr" [(fun () -> exp e); at]
  | LetPr (qs, e1, e2) -> node "LetPr" [(fun () -> list param qs); (fun () -> exp e1); (fun () -> exp e2); at]
  | ElsePr -> node "ElsePr" [at]
  | IterPr (p1, ie) -> node "IterPr" [(fun () -> prem p1); (fun () -> iterexp ie); at]

let inst (i : inst) =
  let InstD (qs, args, dt) = i.it in
  node "InstD"
    [(fun () -> list param qs); (fun () -> list arg args); (fun () -> deftyp dt); (fun () -> region i.at)]

let rule (r : rule) =
  let RuleD (x, qs, m, e, ps) = r.it in
  node "RuleD"
    [ (fun () -> id x); (fun () -> list param qs); (fun () -> mixop m); (fun () -> exp e)
    ; (fun () -> list prem ps); (fun () -> region r.at) ]

let clause (c : clause) =
  let DefD (qs, args, e, ps) = c.it in
  node "DefD"
    [ (fun () -> list param qs); (fun () -> list arg args); (fun () -> exp e)
    ; (fun () -> list prem ps); (fun () -> region c.at) ]

let prod (p : prod) =
  let ProdD (qs, g, e, ps) = p.it in
  node "ProdD"
    [ (fun () -> list param qs); (fun () -> sym g); (fun () -> exp e)
    ; (fun () -> list prem ps); (fun () -> region p.at) ]

let hintdef (h : hintdef) =
  let hints hs () = list hint hs in
  match h.it with
  | TypH (x, hs) -> node "TypH" [(fun () -> id x); hints hs]
  | RelH (x, hs) -> node "RelH" [(fun () -> id x); hints hs]
  | DecH (x, hs) -> node "DecH" [(fun () -> id x); hints hs]
  | GramH (x, hs) -> node "GramH" [(fun () -> id x); hints hs]
  | RuleH (x, y, hs) -> node "RuleH" [(fun () -> id x); (fun () -> id y); hints hs]

let rec def (d : def) =
  let at () = region d.at in
  match d.it with
  | TypD (x, ps, insts) -> node "TypD" [(fun () -> id x); (fun () -> list param ps); (fun () -> list inst insts); at]
  | RelD (x, ps, m, t, rules) ->
      node "RelD"
        [ (fun () -> id x); (fun () -> list param ps); (fun () -> mixop m); (fun () -> typ t)
        ; (fun () -> list rule rules); at ]
  | DecD (x, ps, t, clauses) ->
      node "DecD" [(fun () -> id x); (fun () -> list param ps); (fun () -> typ t); (fun () -> list clause clauses); at]
  | GramD (x, ps, t, prods) ->
      node "GramD" [(fun () -> id x); (fun () -> list param ps); (fun () -> typ t); (fun () -> list prod prods); at]
  | RecD ds -> node "RecD" [(fun () -> list def ds); at]
  | HintD h -> node "HintD" [(fun () -> hintdef h); at]

let () =
  let output = ref None in
  let files = ref [] in
  Arg.parse
    [("-o", Arg.String (fun f -> output := Some f), "FILE write JSON to FILE (default stdout)")]
    (fun f -> files := f :: !files)
    "usage: il2json [-o FILE] SPECTEC ...";
  let script =
    List.rev !files |> List.concat_map Frontend.Parse.parse_file |> Frontend.Elab.elab |> fst
  in
  list def script;
  add "\n";
  match !output with
  | None -> print_string (Buffer.contents buf)
  | Some f -> Out_channel.with_open_bin f (fun oc -> Buffer.output_buffer oc buf)
