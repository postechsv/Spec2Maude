import Spec2MaudeLean.IL.Json
import Spec2MaudeLean.Formal.FromIL

/-!
`lake exe il-to-formal FILE.il.json`: convert a script with `toFormal`, print the number of
formal declarations and rules, and classify every `IterPr` generator of a relation rule
(decision f): its source is a variable quantified by the rule (guessed by `Step_prems/REL`,
so a pull), or something else (reported).
-/

open IL

partial def premGens (qs : List Id) : Prem → (Nat × Nat × List String)
  | .iterPr p (.mk _ xes) _ =>
    let (a, b, l) := premGens qs p
    xes.foldl (fun (a, b, l) (x, e) => match e with
      | .mk (.varE y) _ => if qs.contains y then (a + 1, b, l) else (a, b + 1, l ++ [s!"{x} <- {y}"])
      | _ => (a, b + 1, l ++ [s!"{x} <- (non-variable)"])) (a, b, l)
  | _ => (0, 0, [])

partial def defs (ds : List Def) : List Def :=
  ds.flatMap fun | .recD inner _ => defs inner | d => [d]

def paramName : Param → Id
  | .expP x _ | .typP x | .defP x _ _ | .gramP x _ _ => x

def main (args : List String) : IO UInt32 := do
  match args with
  | [file] =>
    let s ← IL.Json.readScript file
    match Formal.FromIL.script s with
    | .error msg => IO.eprintln s!"{file}: toFormal failed: {msg}"; pure 1
    | .ok fs =>
      let ds := defs s
      let rules := ds.flatMap fun | .relD _ _ _ _ rs _ => rs | _ => []
      let (quant, other, list) := rules.foldl (fun (a, b, l) r => match r with
        | .ruleD _ qs _ _ prs _ =>
          prs.foldl (fun (a, b, l) p =>
            let (a', b', l') := premGens (qs.map paramName) p
            (a + a', b + b', l ++ l')) (a, b, l)) (0, 0, [])
      let elses := rules.foldl (fun n r => match r with
        | .ruleD _ _ _ _ prs _ => n + (prs.filter fun | .elsePr _ => true | _ => false).length) 0
      let store := Formal.FromIL.storeOf fs
      IO.println s!"{file}: toFormal ok: {store.typ.length} TYP, {store.rel.length} REL, {store.fun_.length} FUN, {store.gram.length} GRAM"
      IO.println s!"  relation rules: {rules.length}; IterPr generators: {quant} over a rule quantifier (pull), {other} other; ElsePr: {elses}"
      for g in list do IO.println s!"  other generator: {g}"
      pure 0
  | _ => IO.eprintln "usage: il-to-formal FILE.il.json"; pure 2
