import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.IL.Inventory

/-- `lake exe il-inventory FILE.il.json`: import the script and print its inventory. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let s ← IL.Json.readScript file
    IO.print (IL.Inventory.table s)
    pure 0
  | _ =>
    IO.eprintln "usage: il-inventory FILE.il.json"
    pure 2
