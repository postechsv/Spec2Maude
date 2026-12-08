(* One-off inventory: count IL constructors used by an elaborated script.

   Rerun from the Spec2Maude root (the lean/ directory is data-only for dune):
     mkdir tmp_il_inventory
     cp lean/upstream/inventory/il_inventory.ml tmp_il_inventory/
     printf '(executable\n (name il_inventory)\n (libraries frontend il util xl))\n' > tmp_il_inventory/dune
     dune build ./tmp_il_inventory/il_inventory.exe
     ./_build/default/tmp_il_inventory/il_inventory.exe spectec/wasm-3.0/*.spectec
     rm -r tmp_il_inventory
   The script is parsed and elaborated exactly as bin/spec2maude.ml does. *)
open Il.Ast
open Util.Source

let counts : (string, int) Hashtbl.t = Hashtbl.create 97
let bump k = Hashtbl.replace counts k (1 + Option.value ~default:0 (Hashtbl.find_opt counts k))

let numtyp = function `NatT -> "nat" | `IntT -> "int" | `RatT -> "rat" | `RealT -> "real"
let optyp = function `BoolT -> "bool" | #Xl.Num.typ as t -> numtyp t

let iter = function
  | Opt -> "?" | List -> "*" | List1 -> "+"
  | ListN (_, None) -> "^n" | ListN (_, Some _) -> "^(i<n)"

let rec typ t =
  match t.it with
  | VarT (_, args) -> bump "typ/VarT"; List.iter arg args
  | BoolT -> bump "typ/BoolT"
  | NumT n -> bump ("typ/NumT " ^ numtyp n)
  | TextT -> bump "typ/TextT"
  | TupT fs -> bump "typ/TupT"; List.iter (fun (_, t) -> typ t) fs
  | IterT (t, i) -> bump ("typ/IterT " ^ iter i); typ t; iter_exp_of i

and iter_exp_of = function ListN (e, _) -> exp e | _ -> ()

and iterexp (i, xes) =
  bump ("iter/" ^ iter i); iter_exp_of i; List.iter (fun (_, e) -> exp e) xes

and exp e =
  let c name = bump ("exp/" ^ name) in
  match e.it with
  | VarE _ -> c "VarE"
  | BoolE _ -> c "BoolE"
  | NumE _ -> c "NumE"
  | TextE _ -> c "TextE"
  | UnE (op, t, e1) -> c ("UnE " ^ Il.Print.string_of_unop op ^ " " ^ optyp t); exp e1
  | BinE (op, t, e1, e2) -> c ("BinE " ^ Il.Print.string_of_binop op ^ " " ^ optyp t); exp e1; exp e2
  | CmpE (op, t, e1, e2) -> c ("CmpE " ^ Il.Print.string_of_cmpop op ^ " " ^ optyp t); exp e1; exp e2
  | TupE es -> c "TupE"; List.iter exp es
  | ProjE (e1, _) -> c "ProjE"; exp e1
  | CaseE (_, e1, ck) -> c (if ck = Checked then "CaseE checked" else "CaseE"); exp e1
  | UncaseE (e1, _) -> c "UncaseE"; exp e1
  | OptE eo -> c "OptE"; Option.iter exp eo
  | TheE e1 -> c "TheE"; exp e1
  | StrE (fs, ck) -> c (if ck = Checked then "StrE checked" else "StrE"); List.iter (fun (_, e) -> exp e) fs
  | DotE (e1, _) -> c "DotE"; exp e1
  | CompE (e1, e2) -> c "CompE"; exp e1; exp e2
  | ListE es -> c "ListE"; List.iter exp es
  | LiftE e1 -> c "LiftE"; exp e1
  | MemE (e1, e2) -> c "MemE"; exp e1; exp e2
  | LenE e1 -> c "LenE"; exp e1
  | CatE (e1, e2) -> c "CatE"; exp e1; exp e2
  | IdxE (e1, e2) -> c "IdxE"; exp e1; exp e2
  | SliceE (e1, e2, e3) -> c "SliceE"; exp e1; exp e2; exp e3
  | UpdE (e1, p, e2) -> c "UpdE"; exp e1; path p; exp e2
  | ExtE (e1, p, e2) -> c "ExtE"; exp e1; path p; exp e2
  | CallE (_, args) -> c "CallE"; List.iter arg args
  | IterE (e1, ie) -> c "IterE"; exp e1; iterexp ie
  | CvtE (e1, t1, t2) -> c ("CvtE " ^ numtyp t1 ^ "->" ^ numtyp t2); exp e1
  | SubE (e1, t1, t2) -> c "SubE"; exp e1; typ t1; typ t2

and path p =
  match p.it with
  | RootP -> bump "path/RootP"
  | IdxP (p1, e) -> bump "path/IdxP"; path p1; exp e
  | SliceP (p1, e1, e2) -> bump "path/SliceP"; path p1; exp e1; exp e2
  | DotP (p1, _) -> bump "path/DotP"; path p1

and arg a =
  match a.it with
  | ExpA e -> bump "arg/ExpA"; exp e
  | TypA t -> bump "arg/TypA"; typ t
  | DefA _ -> bump "arg/DefA"
  | GramA _ -> bump "arg/GramA"

and param p =
  match p.it with
  | ExpP (_, t) -> bump "param/ExpP"; typ t
  | TypP _ -> bump "param/TypP"
  | DefP (_, ps, t) -> bump "param/DefP"; List.iter param ps; typ t
  | GramP (_, ps, t) -> bump "param/GramP"; List.iter param ps; typ t

let rec prem p =
  match p.it with
  | RulePr (_, args, _, e) -> bump "prem/RulePr"; List.iter arg args; exp e
  | IfPr e -> bump "prem/IfPr"; exp e
  | LetPr (qs, e1, e2) -> bump "prem/LetPr"; List.iter param qs; exp e1; exp e2
  | ElsePr -> bump "prem/ElsePr"
  | IterPr (p1, ie) -> bump "prem/IterPr"; prem p1; iterexp ie

let hints hs = List.iter (fun h -> bump ("hint/" ^ h.hintid.it)) hs

let case_like (t, qs, ps) = typ t; List.iter param qs; List.iter prem ps

let deftyp dt =
  match dt.it with
  | AliasT t -> bump "deftyp/AliasT"; typ t
  | StructT fs -> bump "deftyp/StructT"; List.iter (fun (_, x, hs) -> case_like x; hints hs) fs
  | VariantT cs -> bump "deftyp/VariantT"; List.iter (fun (_, x, hs) -> bump "deftyp/case"; case_like x; hints hs) cs

let rec def d =
  match d.it with
  | TypD (_, ps, insts) ->
    bump "def/TypD"; List.iter param ps;
    if ps <> [] then bump "def/TypD family";
    List.iter (fun i -> let InstD (qs, args, dt) = i.it in
      bump "def/InstD"; List.iter param qs; List.iter arg args; deftyp dt) insts
  | RelD (_, ps, _, t, rules) ->
    bump "def/RelD"; List.iter param ps; typ t;
    List.iter (fun r -> let RuleD (_, qs, _, e, prems) = r.it in
      bump "def/RuleD"; List.iter param qs; exp e; List.iter prem prems) rules
  | DecD (_, ps, t, clauses) ->
    bump "def/DecD"; List.iter param ps; typ t;
    if clauses = [] then bump "def/DecD no-clause";
    List.iter (fun cl -> let DefD (qs, args, e, prems) = cl.it in
      bump "def/DefD"; List.iter param qs; List.iter arg args; exp e; List.iter prem prems) clauses
  | GramD _ -> bump "def/GramD"
  | RecD ds -> bump "def/RecD"; List.iter def ds
  | HintD h ->
    (match h.it with
     | TypH (_, hs) -> bump "hintdef/TypH"; hints hs
     | RelH (_, hs) -> bump "hintdef/RelH"; hints hs
     | DecH (_, hs) -> bump "hintdef/DecH"; hints hs
     | GramH (_, hs) -> bump "hintdef/GramH"; hints hs
     | RuleH (_, _, hs) -> bump "hintdef/RuleH"; hints hs)

let () =
  let files = List.tl (Array.to_list Sys.argv) in
  let script = files |> List.concat_map Frontend.Parse.parse_file |> Frontend.Elab.elab |> fst in
  List.iter def script;
  Hashtbl.fold (fun k v acc -> (k, v) :: acc) counts []
  |> List.sort compare
  |> List.iter (fun (k, v) -> Printf.printf "%s\t%d\n" k v)
