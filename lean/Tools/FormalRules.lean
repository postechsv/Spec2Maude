import Spec2MaudeLean.Formal.Semantics

/-! Print the constructor names of `Formal.Holds`, one per line.
Run with `lake env lean Tools/FormalRules.lean`; `scripts/check-formal-rules.sh` compares them
with the upstream rule names. -/

open Lean in
#eval show CoreM Unit from do
  let some (.inductInfo info) := (← getEnv).find? ``Formal.Holds | throwError "no Formal.Holds"
  for c in info.ctors do IO.println c.getString!
