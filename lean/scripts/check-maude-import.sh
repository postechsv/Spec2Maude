#!/usr/bin/env bash
# Step 3 check: export each Wasm model's metarepresentation with Maude
# (scripts/export-maude.sh), read it into Maude.Module in Lean, print it back,
# and compare the token sequence with Maude's output.
set -euo pipefail
lean_dir=$(cd "$(dirname "$0")/.." && pwd)
"$lean_dir/scripts/export-maude.sh"
(cd "$lean_dir" && lake build maude-roundtrip >/dev/null)
status=0
for v in 1.0 2.0 3.0; do
  "$lean_dir/.lake/build/bin/maude-roundtrip" "$lean_dir/data/wasm-$v.maude.txt" | tail -1 || status=1
done
exit $status
