import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.IL.JsonOut

/-- `lake exe il-roundtrip FILE.il.json`: decode, encode, and compare with the input JSON. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let text ← IO.FS.readFile file
    let json ← IO.ofExcept (Lean.Json.parse text)
    let s ← IO.ofExcept (IL.Json.script json)
    let back := IL.JsonOut.script s
    if back.compress == json.compress then
      IO.println s!"{file}: round-trip identical ({s.length} top-level defs)"
      pure 0
    else
      IO.eprintln s!"{file}: round-trip differs"
      pure 1
  | _ =>
    IO.eprintln "usage: il-roundtrip FILE.il.json"
    pure 2
