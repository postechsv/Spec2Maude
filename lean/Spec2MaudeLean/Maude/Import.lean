import Spec2MaudeLean.Maude.Ast

/-!
# Metarepresentation ↔ `Maude.Module`

`ofMeta` reads the generic metaterm that Maude printed into the structured AST;
`toMeta` prints the AST back. The round-trip check (`Tools/MaudeRoundtrip.lean`) compares
the token sequence of `toMeta (ofMeta g)` with Maude's own output, so every value and
argument position that the AST keeps is checked against Maude.

Trusted parsing code (`partial`), not part of any proof.
-/

namespace Maude.Import

open Meta (GTerm)

abbrev Dec := Except String

/-- Remove Maude's backquote escapes. -/
def unescape (s : String) : String := Id.run do
  let mut out := ""
  let mut esc := false
  for c in s.toList do
    if esc then
      out := out.push c
      esc := false
    else if c == '`' then
      esc := true
    else
      out := out.push c
  return out

/-- Maude's printing escapes: a backquote before each of `( ) [ ] { } ,`. -/
def escape (s : String) : String :=
  s.foldl (fun acc c => if "()[]{},".contains c then acc.push '`' |>.push c else acc.push c) ""

def qid (g : GTerm) : Dec Name :=
  match g with
  | .node h [] => if h.startsWith "'" then pure (unescape (h.drop 1).toString) else throw s!"expected a quoted identifier, got {h}"
  | _ => throw s!"expected a quoted identifier, got {g.render.take 100}"

def mkQid (n : Name) : GTerm := .node ("'" ++ escape n) []

def bareNat (g : GTerm) : Dec Nat :=
  match g with
  | .node h [] => match h.toNat? with
    | some n => pure n
    | none => throw s!"expected a number, got {h}"
  | _ => throw s!"expected a number, got {g.render.take 100}"

/-- The elements of a metalevel list or set built with `sep` (`none`/`nil` is empty,
a single element is printed without `sep`). -/
def elems (sep : String) (g : GTerm) : List GTerm :=
  match g with
  | .node h as =>
    if h == sep then as
    else if as.isEmpty && (h == "none" || h == "nil") then []
    else [g]

def mkElems (sep empty : String) : List GTerm → GTerm
  | [] => .node empty []
  | [g] => g
  | gs => .node sep gs

/-! ## Reading -/

/-- Split a metaterm constant/variable name: `X:S` is a variable, `c.S` a constant
(the last `:` or `.` decides). -/
def leaf (s : String) : Dec Term := do
  let cs := s.toList
  let lastIdx (p : Char) : Option Nat :=
    (cs.zipIdx.filter (·.1 == p)).getLast?.map (·.2)
  match lastIdx ':', lastIdx '.' with
  | some i, some j => if i > j then pure (.var (String.ofList (cs.take i)) (String.ofList (cs.drop (i+1))))
                      else pure (.const (String.ofList (cs.take j)) (String.ofList (cs.drop (j+1))))
  | some i, none => pure (.var (String.ofList (cs.take i)) (String.ofList (cs.drop (i+1))))
  | none, some j => pure (.const (String.ofList (cs.take j)) (String.ofList (cs.drop (j+1))))
  | none, none => throw s!"metaterm leaf without sort: {s}"

partial def term (g : GTerm) : Dec Term := do
  match g with
  | .node "_`[_`]" [f, args] => pure (.app (← qid f) (← (elems "_`,_" args).mapM term))
  | .node _ [] => leaf (← qid g)
  | _ => throw s!"unexpected metaterm {g.render.take 100}"

def cond1 (g : GTerm) : Dec Cond := do
  match g with
  | .node "_=_" [l, r] => pure (.eq (← term l) (← term r))
  | .node "_:=_" [p, t] => pure (.match_ (← term p) (← term t))
  | .node "_:_" [t, s] => pure (.mem (← term t) (← qid s))
  | .node "_=>_" [l, r] => pure (.rw (← term l) (← term r))
  | _ => throw s!"unexpected condition {g.render.take 100}"

def cond (g : GTerm) : Dec (List Cond) := (elems "_/\\_" g).mapM cond1

def attr (g : GTerm) : Dec Attr := do
  match g with
  | .node "assoc" [] => pure .assoc
  | .node "comm" [] => pure .comm
  | .node "idem" [] => pure .idem
  | .node "ctor" [] => pure .ctor
  | .node "owise" [] => pure .owise
  | .node "iter" [] => pure .iter
  | .node "nonexec" [] => pure .nonexec
  | .node "memo" [] => pure .memo
  | .node "id" [t] => .id <$> term t
  | .node "left-id" [t] => .leftId <$> term t
  | .node "right-id" [t] => .rightId <$> term t
  | .node "prec" [n] => .prec <$> bareNat n
  | .node "frozen" [ns] => .frozen <$> (elems "__" ns).mapM bareNat
  | .node "gather" [qs] => .gather <$> (elems "__" qs).mapM qid
  | .node "format" [qs] => .format <$> (elems "__" qs).mapM qid
  | .node "strat" [ns] => .strat <$> (elems "__" ns).mapM bareNat
  | .node "poly" [ns] => .poly <$> (elems "__" ns).mapM bareNat
  | .node "label" [l] => .label <$> qid l
  | .node "metadata" [.node s []] => pure (.metadata s)
  | .node "special" [hs] => pure (.special (elems "__" hs))
  | _ => throw s!"unsupported attribute {g.render.take 100}"

def attrs (g : GTerm) : Dec (List Attr) := (elems "__" g).mapM attr

def opDecl (g : GTerm) : Dec OpDecl := do
  match g with
  | .node "op_:_->_`[_`]." [f, dom, rng, as] =>
    pure ⟨← qid f, ← (elems "__" dom).mapM qid, ← qid rng, ← attrs as⟩
  | _ => throw s!"unexpected operator declaration {g.render.take 100}"

def mb (g : GTerm) : Dec Mb := do
  match g with
  | .node "mb_:_`[_`]." [t, s, as] => pure ⟨← term t, ← qid s, [], ← attrs as⟩
  | .node "cmb_:_if_`[_`]." [t, s, c, as] => pure ⟨← term t, ← qid s, ← cond c, ← attrs as⟩
  | _ => throw s!"unexpected membership axiom {g.render.take 100}"

def eqn (g : GTerm) : Dec Stmt := do
  match g with
  | .node "eq_=_`[_`]." [l, r, as] => pure ⟨← term l, ← term r, [], ← attrs as⟩
  | .node "ceq_=_if_`[_`]." [l, r, c, as] => pure ⟨← term l, ← term r, ← cond c, ← attrs as⟩
  | _ => throw s!"unexpected equation {g.render.take 100}"

def rl (g : GTerm) : Dec Stmt := do
  match g with
  | .node "rl_=>_`[_`]." [l, r, as] => pure ⟨← term l, ← term r, [], ← attrs as⟩
  | .node "crl_=>_if_`[_`]." [l, r, c, as] => pure ⟨← term l, ← term r, ← cond c, ← attrs as⟩
  | _ => throw s!"unexpected rule {g.render.take 100}"

def import_ (g : GTerm) : Dec Import := do
  match g with
  | .node "protecting_." [m] => pure (.protecting m)
  | .node "extending_." [m] => pure (.extending m)
  | .node "including_." [m] => pure (.including m)
  | _ => throw s!"unexpected import {g.render.take 100}"

def subsort (g : GTerm) : Dec (Name × Name) := do
  match g with
  | .node "subsort_<_." [a, b] => pure (← qid a, ← qid b)
  | _ => throw s!"unexpected subsort declaration {g.render.take 100}"

def module (g : GTerm) : Dec Module := do
  let body (kind : ModKind) (n is ss sbs os ms es : GTerm) (rs : List GTerm) : Dec Module := do
    pure {
      kind, name := ← qid n
      imports := ← (elems "__" is).mapM import_
      sorts := ← (elems "_;_" ss).mapM qid
      subsorts := ← (elems "__" sbs).mapM subsort
      ops := ← (elems "__" os).mapM opDecl
      mbs := ← (elems "__" ms).mapM mb
      eqs := ← (elems "__" es).mapM eqn
      rls := ← rs.mapM rl }
  match g with
  | .node "fmod_is_sorts_.____endfm" [n, is, ss, sbs, os, ms, es] => body .fmod n is ss sbs os ms es []
  | .node "mod_is_sorts_._____endm" [n, is, ss, sbs, os, ms, es, rs] =>
    body .mod n is ss sbs os ms es (elems "__" rs)
  | _ => throw s!"unexpected module {g.render.take 100}"

/-- Read one exported `reduce` result. -/
def entry (r : Meta.Result) : Dec Entry := do
  let g ← Meta.parse r.text
  match r.sort with
  | "FModule" | "SModule" => pure (.module (r.command.endsWith ", true) .") (← module g))
  | "View" =>
    match g with
    | .node "view_from_to_is___endv" (n :: _) => pure (.view (← qid n) g)
    | _ => throw s!"unexpected view {g.render.take 100}"
  | s => throw s!"unexpected result sort {s}"

/-! ## Printing back -/

partial def termOut : Term → GTerm
  | .var x s => mkQid (x ++ ":" ++ s)
  | .const c s => mkQid (c ++ "." ++ s)
  | .app f args => .node "_`[_`]" [mkQid f, mkElems "_`,_" "empty" (args.map termOut)]

def condOut1 : Cond → GTerm
  | .eq l r => .node "_=_" [termOut l, termOut r]
  | .match_ p t => .node "_:=_" [termOut p, termOut t]
  | .mem t s => .node "_:_" [termOut t, mkQid s]
  | .rw l r => .node "_=>_" [termOut l, termOut r]

def condOut (cs : List Cond) : GTerm := mkElems "_/\\_" "nil" (cs.map condOut1)

def bare (n : Nat) : GTerm := .node (toString n) []

def attrOut : Attr → GTerm
  | .assoc => .node "assoc" [] | .comm => .node "comm" [] | .idem => .node "idem" []
  | .ctor => .node "ctor" [] | .owise => .node "owise" [] | .iter => .node "iter" []
  | .nonexec => .node "nonexec" [] | .memo => .node "memo" []
  | .id t => .node "id" [termOut t]
  | .leftId t => .node "left-id" [termOut t]
  | .rightId t => .node "right-id" [termOut t]
  | .prec n => .node "prec" [bare n]
  | .frozen ns => .node "frozen" [mkElems "__" "nil" (ns.map bare)]
  | .gather qs => .node "gather" [mkElems "__" "nil" (qs.map mkQid)]
  | .format qs => .node "format" [mkElems "__" "nil" (qs.map mkQid)]
  | .strat ns => .node "strat" [mkElems "__" "nil" (ns.map bare)]
  | .poly ns => .node "poly" [mkElems "__" "nil" (ns.map bare)]
  | .label l => .node "label" [mkQid l]
  | .metadata s => .node "metadata" [.node s []]
  | .special hs => .node "special" [mkElems "__" "none" hs]

def attrsOut (as : List Attr) : GTerm := mkElems "__" "none" (as.map attrOut)

def stmtOut (plain cond : String) (s : Stmt) : GTerm :=
  if s.cond.isEmpty then .node plain [termOut s.lhs, termOut s.rhs, attrsOut s.attrs]
  else .node cond [termOut s.lhs, termOut s.rhs, condOut s.cond, attrsOut s.attrs]

def moduleOut (m : Module) : GTerm :=
  let importOut : Import → GTerm
    | .protecting g => .node "protecting_." [g]
    | .extending g => .node "extending_." [g]
    | .including g => .node "including_." [g]
  let opOut (o : OpDecl) : GTerm :=
    .node "op_:_->_`[_`]." [mkQid o.name, mkElems "__" "nil" (o.domain.map mkQid), mkQid o.range, attrsOut o.attrs]
  let mbOut (b : Mb) : GTerm :=
    if b.cond.isEmpty then .node "mb_:_`[_`]." [termOut b.term, mkQid b.sort, attrsOut b.attrs]
    else .node "cmb_:_if_`[_`]." [termOut b.term, mkQid b.sort, condOut b.cond, attrsOut b.attrs]
  let common := [
    mkQid m.name,
    mkElems "__" "nil" (m.imports.map importOut),
    mkElems "_;_" "none" (m.sorts.map mkQid),
    mkElems "__" "none" (m.subsorts.map fun (a, b) => .node "subsort_<_." [mkQid a, mkQid b]),
    mkElems "__" "none" (m.ops.map opOut),
    mkElems "__" "none" (m.mbs.map mbOut),
    mkElems "__" "none" (m.eqs.map (stmtOut "eq_=_`[_`]." "ceq_=_if_`[_`]."))]
  match m.kind with
  | .fmod => .node "fmod_is_sorts_.____endfm" common
  | .mod => .node "mod_is_sorts_._____endm"
      (common ++ [mkElems "__" "none" (m.rls.map (stmtOut "rl_=>_`[_`]." "crl_=>_if_`[_`]."))])

def entryOut : Entry → GTerm
  | .module _ m => moduleOut m
  | .view _ g => g

/-- Read an export file (raw Maude output of `scripts/export-maude.sh`). -/
def readExport (file : System.FilePath) : IO (Array (Meta.Result × Entry)) := do
  let text ← IO.FS.readFile file
  let rs ← IO.ofExcept (Meta.results text)
  rs.mapM fun r => do
    match entry r with
    | .ok e => pure (r, e)
    | .error msg => throw (IO.userError s!"{r.command}: {msg}")

end Maude.Import
