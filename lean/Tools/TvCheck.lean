import Spec2MaudeLean.Check
import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.Maude.Import

/-!
`tv-check FILE.il.json FILE.maude.txt`: run `Check.check` (proved sound in
`Check.check_sound`) on an IL script and the flattened Maude module `WASM-BUILTINS`, and list
which IL definitions are accepted (with their Maude operator) and why the others are not.
-/

open Maude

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
        IO.println s!"  definitions: {xs.length}, accepted {acc.length}, not covered {rej.length}"
        for (x, (f, srt)) in acc do IO.println s!"  ACCEPT ${x} -> {f} : {srt}"
        let reasons := rej.map (Check.reason st m)
        for r in reasons.eraseDups do
          IO.println s!"  NOT COVERED ({reasons.count r}): {r}"
        pure 0
  | _ => IO.eprintln "usage: tv-check FILE.il.json FILE.maude.txt"; pure 2
