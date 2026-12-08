# Spec2MaudeLean

Lean 4 translation validation for Spec2Maude: a checker over SpecTec IL and the
generated Maude module, with a soundness proof. Plan and scope: [PLAN.md](PLAN.md).

```bash
cd lean
lake exe cache get   # Mathlib build cache
lake build
./scripts/check-il-import.sh   # step 2: dump Wasm IL (bin/il2json.exe), import, compare
```

- `Spec2MaudeLean/IL/Ast.lean`: `spectec/lib/il/ast.ml` in Lean.
- `Spec2MaudeLean/IL/Json.lean`: importer for `bin/il2json.exe` output (`data/`, not committed).
- `Spec2MaudeLean/IL/Inventory.lean`, `JsonOut.lean`, `Tools/`: import checks.
