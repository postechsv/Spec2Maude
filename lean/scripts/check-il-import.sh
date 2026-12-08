#!/usr/bin/env bash
# Step 2 check: dump the Wasm IL with bin/il2json.exe, import it in Lean, and
# compare (1) the constructor inventory with upstream/inventory/wasm-*.tsv
# (written by the OCaml il_inventory.ml) and (2) a decode/encode round trip.
set -euo pipefail
lean_dir=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$lean_dir/.." && pwd)
(cd "$root" && dune build ./bin/il2json.exe)
(cd "$lean_dir" && lake build il-inventory il-roundtrip >/dev/null)
mkdir -p "$lean_dir/data"
status=0
for v in 1.0 2.0 3.0; do
  json="$lean_dir/data/wasm-$v.il.json"
  "$root/_build/default/bin/il2json.exe" -o "$json" "$root"/spectec/wasm-$v/*.spectec
  if "$lean_dir/.lake/build/bin/il-inventory" "$json" | diff -q - "$lean_dir/upstream/inventory/wasm-$v.tsv" >/dev/null; then
    echo "wasm-$v: inventory same as OCaml"
  else
    echo "wasm-$v: inventory DIFFERS from OCaml"; status=1
  fi
  "$lean_dir/.lake/build/bin/il-roundtrip" "$json" || status=1
done
exit $status
