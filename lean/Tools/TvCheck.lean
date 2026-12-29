import Spec2MaudeLean.Check
import Spec2MaudeLean.RuleCr
import Spec2MaudeLean.FunCb
import Spec2MaudeLean.FunLn
import Spec2MaudeLean.FunSu
import Spec2MaudeLean.FunIt
import Spec2MaudeLean.FunPi
import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.Maude.Import

/-!
`tv-check FILE.il.json FILE.maude.txt`: run `Check.check` (proved sound in
`Check.check_sound`) on an IL script and the flattened Maude module `WASM-BUILTINS`, and list
which IL types have a value encoding (step 8) and which IL definitions are accepted (with
their Maude operator), with the reasons for the others. The reasons are for the report only.
For the step relations it also counts the rules that pass `Goal.closedB` (`closedB_correct`) or
`RuleTr.ruleC` (`checked_rule`), and says what the IL → Maude direction still needs.
-/

open Maude Formal Check Encode

/-- Why a case has no representation. -/
def caseReason (M : Module) (tys : List Id) : TypCase → Option String
  | .mk m (.mk t' _) =>
    if isHoleOnly m then
      match t' with
      | _ => none
    else
      match findCtor M tys m (caseArgs t').1.length with
      | some _ => none
      | none => some s!"no constructor `{mixName m}`/{(caseArgs t').1.length} in Maude"

/-- The first component (inside `*`, `+`, `?`, tuples) that is not covered. -/
partial def badLeaf (C : List Id) (t : Typ) : Typ :=
  match t with
  | .iter t' it => if typOkB C t' then t else badLeaf C t'
  | .tup tbs => match tbs.find? (!typOkB C ·.t) with
    | some tb => badLeaf C tb.t
    | none => t
  | _ => t

/-- Why a type is not covered (for the report). -/
def typeReason (S : IL.Script) (st : Store) (M : Module) (R : Rep) (C : List Id) (x : Id) : String :=
  match lookupTyp st x with
  | some ⟨ps, [.mk _ _ dt]⟩ =>
    if !ps.all Goal.isExpParam then "a type with a type parameter" else
    match mkShape M (typeIds st) dt with
    | none =>
      match dt with
      | .variant tcs => (tcs.findSome? (caseReason M (typeIds st))).getD "no case representation"
      | _ => "no shape"
    | some sh =>
      if !localOkB M (storedTypes S) (x, sh) then
        match sh with
        | .struct _ => "a record with a stored field (hint(maude_array)/hint(maude_map), step 12)"
        | .variant cs =>
          match cs.find? (!ctorOkB M ·) with
          | some (.ctor _ op _ _ _) =>
            s!"constructor `{op}` shares its name with an operator with axioms (obs is by name)"
          | _ =>
            if cs.any isSoloB then "a `%` case is not the only case"
            else "two cases share a mixop or an operator"
        | .syn _ => "?"
      else
        let bad := (match sh with
          | .syn t => [t]
          | .variant cs => cs.flatMap fun (c : Case) => match c with
            | .ctor _ _ _ args _ => args
            | .transp _ t => [t]
            | .whole _ t => [t]
            | .natw _ => []
          | .struct fs => fs.map (·.2) : List Typ).filter (!typOkB C ·)
        let leaves := bad.map (badLeaf C)
        let pick := (leaves.find? fun | .var _ [] => false | _ => true).orElse fun _ =>
          leaves.find? fun | .var y [] => y != x | _ => true
        match pick.orElse (fun _ => leaves.head?) with
        | some (.var y []) => s!"uses the type `{y}`, not covered"
        | some (.var y _) => s!"uses the type `{y}(...)`, not covered"
        | some (.op (.num .int)) => "uses `int`"
        | some (.op (.num .rat)) => "uses `rat` (step 8 covers nat, bool)"
        | some (.op (.num .real)) => "uses `real`"
        | some (.op .text) => "uses `text` (step 8 covers nat, bool)"
        | some (.iter _ (.sup _ _)) => "uses an iteration `^n`"
        | some _ => "uses a type outside nat, bool, *, +, ?, tuples"
        | none => "?"
  | some _ => match entryOf st M x with
    | none => "a type family with an instance that cannot be merged"
    | some sh =>
      if !localOkB M (storedTypes S) (x, sh) then "a type family whose merged cases share a mixop or an operator"
      else "a type family that uses a type not covered"
  | none => "no declaration"

def flatBuiltins : Entry → Option Module
  | .module true m => if m.name == "WASM-BUILTINS" || m.name == "STEP-DRIVER" then some m else none
  | _ => none

/-- The sort of the results of `g`: the sort in the rewrite conditions `g(...) => X`. -/
def resSort (M : Module) (g : Name) : Name :=
  (M.rls.findSome? fun r => r.cond.findSome? fun
    | .rw t (.var _ s) => if topOp t == some g then some s else none
    | _ => none).getD "?"

/-- The rules of the relation `x`, translated to the operator `g`, that pass `closedB`. -/
def ruleReport (st : Store) (M : Module) (R : Rep) (x : Id) (g : Name) : Option String := do
  let ⟨[], t, ruls⟩ ← lookupRel st x | none
  let [τ, τ'] := Goal.relComps t | none
  let ms := M.rls.filter fun q => topOp q.lhs == some g
  let v := RuleTr.mkEv st M R
  let bad := (RuleTr.evTests v).filter fun p => !p.2
  -- the results for the pairs of an IL rule and a Maude rule
  let pass (r : Rul) (q : Stmt) : Option RuleTr.Res :=
    if Goal.closedB st R τ τ' g r q then some ⟨[], false⟩ else if bad.isEmpty then RuleTr.ruleC v τ τ' g r q else none
  let ok := ruls.filterMap fun r => ms.findSome? (pass r)
  let okM := ms.filter fun q => ruls.any fun r => (pass r q).isSome
  let tc := (ok.filter fun p => !p.tcs.isEmpty).length
  let ty := (ok.filter (·.typed)).length
  let reqLine := match M.ops.find? (·.name == g) with
    | none => "no operator"
    | some d => match concatOf M d.range with
      | none => "no concatenation"
      | some (h, e) =>
        let bad : List (String × Bool) := (reqTests M g d.range h e (resSort M g)).filter fun p => !p.2
        if bad.isEmpty then "request operator OK" else s!"request operator fails: {bad.map Prod.fst}"
  some s!"  RULES {x}: Maude → IL proved {okM.length}/{ms.length}; IL → Maude proved {ok.length}/{ruls.length} \
    ({tc} if `typecheck` accepts typed values, {ty} for well-typed results only); size bound {Goal.sizeB 100000 ruls}, {reqLine}\
    {if bad.isEmpty then "" else s!", module tests fail: {bad.map (·.1)}"}"

/-- The definitions that pass `RuleTr.fnC` (`checked_fun`), `RuleTr.lfC` (`checked_lf`), `RuleTr.suC` (`checked_su`), `RuleTr.mnC` (`checked_mn`), `RuleTr.sgC` (`checked_sg`), `RuleTr.knC` (`checked_kn`), `RuleTr.rcC` (`checked_rc`), `RuleTr.igC` (`checked_ig`) or `RuleTr.ccC` (`checked_cc`), and why the others do not. -/
def funReport (st : Store) (M : Module) (R : Rep) (inputs : List Typ) (xs : List Id) : List String :=
  let v := RuleTr.mkEv st M R
  let Ns := RuleTr.recN st 10
  let bad := (RuleTr.evTests v ++ RuleTr.envTests v Ns).filter fun p => !p.2
  if !bad.isEmpty then [s!"  FUNCTIONS: module tests fail: {bad.map (·.1)}"] else
  -- selecting elements of a list
  let lf : List (Id × (Name × Name) × List String) := xs.filterMap fun x => (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.lfIL st x).map fun d =>
      (x, f, ((RuleTr.lfTests v inputs f.1 d).filter fun (p : String × Bool) => !p.2).map (·.1))
  let okL := lf.filter fun p => p.2.2.isEmpty
  let xs := xs.filter fun x => !(lf.any fun p => p.1 == x)
  -- sums
  let su : List (Id × (Name × Name) × List String) := xs.filterMap fun x => (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.suIL st x).map fun d =>
      (x, f, ((RuleTr.suTests v inputs f.1 d).filter fun (p : String × Bool) => !p.2).map (·.1))
  -- minima
  let su := su ++ xs.filterMap fun x => (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.mnIL st x).map fun _ =>
      (x, f, ((RuleTr.mnTests v inputs f.1).filter fun (p : String × Bool) => !p.2).map (·.1))
  -- two clauses with conditions on numbers
  let su := su ++ xs.filterMap fun x => (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.sgIL st x).map fun d =>
      (x, f, ((RuleTr.sgTests v inputs f.1 d).filter fun (p : String × Bool) => !p.2).map (·.1))
  -- a constructor with a condition
  let su := su ++ xs.filterMap fun x => (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.ccIL st x).map fun d =>
      (x, f, ((RuleTr.ccTests v inputs f.1 d.1 d.2).filter fun (p : String × Bool) => !p.2).map (·.1))
  -- constants
  let su := su ++ xs.filterMap fun x => (opNames x).findSome? fun g =>
    (opOf M 0 g).bind fun f => match RuleTr.rcIL st R x, RuleTr.knIL st x with
      | some d, _ => some (x, f, ((RuleTr.rcTests v f d).filter fun (p : String × Bool) => !p.2).map (·.1))
      | none, some d => some (x, f, ((RuleTr.knTests v f d).filter fun (p : String × Bool) => !p.2).map (·.1))
      | none, none => none
  -- clauses chosen by a constant whose result is a number in a range
  let su := su ++ xs.filterMap fun x => if su.any (fun p => p.1 == x) || ((lookupFun st x).elim true (·.cls.isEmpty)) then none else (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.igIL v x f.1).map fun cs =>
      (x, f, ((RuleTr.igTests v inputs x f.1 cs).filter fun (p : String × Bool) => !p.2).map (·.1))
  let xs := xs.filter fun x => !(su.any fun p => p.1 == x)
  let res := xs.map fun x => (x, (opNames x).findSome? fun g =>
    ((lookupFun st x).bind fun d => opOf M d.ps.length g).bind fun f => (RuleTr.fnParts v x f.1).map fun d => (f, d))
  let tested : List (Id × (Name × Name) × List String) := res.filterMap fun (x, r) => r.map fun (f, d) =>
    (x, f, ((RuleTr.fnTests v inputs f.1 d).filter fun (p : String × Bool) => !p.2).map (·.1))
  let ok := tested.filter fun p => p.2.2.isEmpty
  s!"  FUNCTIONS selecting elements: proved {okL.length} of {lf.length}" ::
    okL.map (fun (x, f, _) => s!"  PROVED ${x} -> {f.1} : {f.2}") ++
    (lf.filter fun p => !p.2.2.isEmpty).map (fun (x, _, ts) => s!"  NOT PROVED ${x}: {ts}") ++
  su.map (fun (x, f, ts) => if ts.isEmpty then s!"  PROVED ${x} -> {f.1} : {f.2}" else s!"  NOT PROVED ${x}: {ts}") ++
  s!"  FUNCTIONS with one clause: proved {ok.length} of {xs.length}" ::
    ok.map (fun (x, f, _) => s!"  PROVED ${x} -> {f.1} : {f.2}") ++
    (tested.filter fun p => !p.2.2.isEmpty).map (fun (x, _, ts) => s!"  ONE CLAUSE, NOT PROVED ${x}: {ts}") ++
    [s!"  NO SINGLE CLAUSE AND EQUATION: {" ".intercalate ((res.filter fun p => p.2.isNone).map (·.1))}"]

def main (args : List String) : IO UInt32 := do
  match args with
  | [ilFile, maudeFile] =>
    let s ← IL.Json.readScript ilFile
    let es ← Import.readExport maudeFile
    let some m := es.findSome? (fun (_, e) => flatBuiltins e)
      | IO.eprintln s!"{maudeFile}: no flattened WASM-BUILTINS"; pure 1
    match Check.check s m with
    | .error e => IO.println s!"{ilFile}: check rejected the input: {e}"; pure 1
    | .ok c =>
      match Formal.FromIL.script s with
      | .error e => IO.eprintln e; pure 1
      | .ok F =>
        let st := Formal.FromIL.storeOf F
        let xs := (st.fun_.map (·.1)).eraseDups
        let acc := xs.filterMap fun x => (c.defOp x).map (x, ·)
        let rej := xs.filter fun x => (c.defOp x).isNone
        IO.println s!"{ilFile}: check OK (module conditions hold)"
        let tys := (st.typ.map (·.1)).eraseDups
        if let some R := Check.table s st m then
          let C := Check.cover R
          IO.println s!"  types: {tys.length}, encoded {C.length}, not covered {tys.length - C.length}"
          IO.println s!"  ENCODED: {" ".intercalate C}"
          let treasons := (tys.filter (!C.contains ·)).map fun x => (x, typeReason s st m R C x)
          for r in (treasons.map (·.2)).eraseDups do
            let xs := (treasons.filter (·.2 == r)).map (·.1)
            IO.println s!"  TYPE NOT COVERED ({xs.length}): {r}: {" ".intercalate (xs.take 12)}{if xs.length > 12 then " ..." else ""}"
        IO.println s!"  definitions: {xs.length}, accepted {acc.length}, not covered {rej.length}"
        for (x, (f, srt)) in acc do IO.println s!"  ACCEPT ${x} -> {f} : {srt}"
        if let some R := Check.table s st m then
          let reasons := rej.map fun x => (x, Check.reason st m R x)
          for r in (reasons.map (·.2)).eraseDups do
            let xs := (reasons.filter (·.2 == r)).map (·.1)
            IO.println s!"  NOT COVERED ({xs.length}): {r}: {" ".intercalate (xs.take 8)}{if xs.length > 8 then " ..." else ""}"
        if let some R := Check.table s st m then
          for l in funReport st m R c.inputTypes rej do IO.println l
          for (x, g) in [("Step_pure", "Step-pure"), ("Step_read", "Step-read"), ("Step", "Step")] do
            if let some l := ruleReport st m R x g then IO.println l
        pure 0
  | _ => IO.eprintln "usage: tv-check FILE.il.json FILE.maude.txt"; pure 2
