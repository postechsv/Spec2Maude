import Spec2MaudeLean.Check
import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.Maude.Import

/-!
`tv-check FILE.il.json FILE.maude.txt`: run `Check.check` (proved sound in
`Check.check_sound`) on an IL script and the flattened Maude module `WASM-BUILTINS`, and list
which IL types have a value encoding (step 8) and which IL definitions are accepted (with
their Maude operator), with the reasons for the others. The reasons are for the report only.
-/

open Maude Formal Check Encode

/-- Why a case has no representation. -/
def caseReason (M : Module) (tys : List Id) : TypCase → Option String
  | .mk m (.mk t' _) =>
    if isHoleOnly m then
      match t' with
      | .tup [_] => none
      | _ => some "a `%` case whose payload is not one component"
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
  | some ⟨[], [.mk [] [] dt]⟩ =>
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
            if cs.any isTranspB then "a `%` case is not the only case"
            else "two cases share a mixop or an operator"
        | .syn _ => "?"
      else
        let bad := (match sh with
          | .syn t => [t]
          | .variant cs => cs.flatMap fun (c : Case) => match c with
            | .ctor _ _ _ args _ => args
            | .transp _ t => [t]
          | .struct fs => fs.map (·.2) : List Typ).filter (!typOkB C ·)
        let leaves := bad.map (badLeaf C)
        let pick := (leaves.find? fun | .var _ [] => false | _ => true).orElse fun _ =>
          leaves.find? fun | .var y [] => y != x | _ => true
        match pick.orElse (fun _ => leaves.head?) with
        | some (.var y []) => s!"uses the type `{y}`, not covered"
        | some (.var y _) => s!"uses the parametric type `{y}(...)`"
        | some (.op (.num .int)) => "uses `int` (step 8 covers nat, bool)"
        | some (.op (.num .rat)) => "uses `rat` (step 8 covers nat, bool)"
        | some (.op (.num .real)) => "uses `real`"
        | some (.op .text) => "uses `text` (step 8 covers nat, bool)"
        | some (.iter _ (.sup _ _)) => "uses an iteration `^n`"
        | some _ => "uses a type outside nat, bool, *, +, ?, tuples"
        | none => "?"
  | some ⟨_ :: _, _⟩ => "parametric type"
  | some _ => "a type family (several instances)"
  | none => "no declaration"

def flatBuiltins : Entry → Option Module
  | .module true m => if m.name == "WASM-BUILTINS" then some m else none
  | _ => none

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
        pure 0
  | _ => IO.eprintln "usage: tv-check FILE.il.json FILE.maude.txt"; pure 2
