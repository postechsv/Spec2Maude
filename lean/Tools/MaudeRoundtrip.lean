import Spec2MaudeLean.Maude.Import

open Maude

/-- `lake exe maude-roundtrip FILE.maude.txt`: read every exported metamodule/view into
`Maude.Entry`, print it back, and compare the token sequence with Maude's own output. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let es ← Import.readExport file
    let mut bad := 0
    for (r, e) in es do
      let orig := Meta.tokenize r.text
      let back := (Import.entryOut e).tokens
      let ok := orig == back
      if !ok then bad := bad + 1
      let mark := if ok then "ok  " else "DIFF"
      match e with
      | .module flat m =>
        IO.println s!"{mark} {if flat then "flat " else ""}{m.name}: {m.imports.length} imports, {m.sorts.length} sorts, {m.subsorts.length} subsorts, {m.ops.length} ops, {m.mbs.length} mbs, {m.eqs.length} eqs, {m.rls.length} rls"
      | .view n _ => IO.println s!"{mark} view {n}"
    if bad == 0 then
      IO.println s!"{file}: round-trip identical ({es.size} entries)"
      pure 0
    else
      IO.eprintln s!"{file}: {bad} entries differ"
      pure 1
  | _ =>
    IO.eprintln "usage: maude-roundtrip FILE.maude.txt"
    pure 2
