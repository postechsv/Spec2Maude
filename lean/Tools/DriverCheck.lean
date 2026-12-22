import Spec2MaudeLean.ExecCheck
import Spec2MaudeLean.Maude.Import

/-!
`driver-check FILE.maude.txt EXEC RANGE STEP SORT`: test `DriverShape` (`Goal.driverB`, proved
sound in `driverB_sound`) on the last flattened module of an export.
-/

open Maude Goal

/-- The tests of `driverB` one by one, for the report. -/
def driverReport (M : Module) (exec R stepOp rs : Name) : List (String × Bool) :=
  [("exec is a plain constructor", plainB M exec R),
   ("exec is frozen", M.ops.any fun d => d.name == exec && d.attrs.any frozen0),
   ("result sort", !isKind rs && rs != "Universal"),
   ("step rule present", M.rls.any (stepRuleB exec stepOp rs)),
   ("other exec rules leave exec", M.rls.all fun r =>
      topOp r.lhs != some exec || stepRuleB exec stepOp rs r || leavesB M exec r),
   ("rules rooted", M.rls.all fun r => (topOp r.lhs).isSome),
   ("equations rooted", M.eqs.all fun e => (topOp e.lhs).isSome)]

def main (args : List String) : IO UInt32 := do
  match args with
  | [file, exec, range, stepOp, rs] =>
    let es ← Import.readExport file
    let ms := es.filterMap fun (_, e) => match e with | .module true m => some m | _ => none
    let some m := ms.back? | IO.eprintln s!"{file}: no flattened module"; pure 1
    let ok := driverB m exec range stepOp rs
    IO.println s!"{file}: {if ok then "OK" else "REJECTED"} ({m.name}: {m.ops.length} ops, {m.eqs.length} eqs, {m.rls.length} rls)"
    unless ok do
      for (n, b) in driverReport m exec range stepOp rs do
        unless b do IO.println s!"  fails: {n}"
    pure (if ok then 0 else 1)
  | _ => IO.eprintln "usage: driver-check FILE.maude.txt EXEC RANGE STEP SORT"; pure 2
