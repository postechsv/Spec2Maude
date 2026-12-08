# Spec2MaudeLean

Lean 4 translation validation for Spec2Maude: a checker over SpecTec IL and the
generated Maude module, with a soundness proof. Plan and scope: [PLAN.md](PLAN.md).

```bash
cd lean
lake exe cache get   # Mathlib build cache
lake build
./scripts/check-il-import.sh     # step 2: dump Wasm IL (bin/il2json.exe), import, compare
./scripts/check-maude-import.sh  # step 3: export Maude metamodules, import, compare (MAUDE=path/to/maude)
```

- `Spec2MaudeLean/IL/Ast.lean`: `spectec/lib/il/ast.ml` in Lean.
- `Spec2MaudeLean/IL/Json.lean`: importer for `bin/il2json.exe` output (`data/`, not committed).
- `Spec2MaudeLean/IL/Inventory.lean`, `JsonOut.lean`, `Tools/`: import checks.
- `Spec2MaudeLean/Maude/Meta.lean`: reader for Maude's printed metaterms
  (`set print mixfix off`, `set print flat on`).
- `Spec2MaudeLean/Maude/Ast.lean`: Maude modules (sorts, ops, eqs, rules, attributes).
- `Spec2MaudeLean/Maude/Import.lean`: metaterm ↔ `Maude.Module`.
- `scripts/export-maude.sh`: loads `translator/backend/main*.maude` and prints
  `upModule`/`upView` of every added module and view, plus the flattened
  `WASM-BUILTINS`, to `data/wasm-VERSION.maude.txt`.
