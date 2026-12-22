#!/usr/bin/env bash
# Translate the Wasm specs without the optimization hints, export IL and the flattened
# Maude module (with scripts/step-driver.maude) to lean/data/hintfree-VERSION.*, and check
# the assumptions of exec_bisim (driver-check)
# and that `otherwise` is not circular (check-otherwise.py). Usage: check-hintfree.sh [VERSION ...]
set -euo pipefail
lean_dir=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$lean_dir/.." && pwd)
maude_bin=${MAUDE:-maude}
work=$(mktemp -d "${TMPDIR:-/tmp}/spec2maude-hintfree.XXXXXX")
trap 'rm -rf "$work"' EXIT
(cd "$root" && dune build ./bin/spec2maude.exe ./bin/il2json.exe)
(cd "$lean_dir" && lake build driver-check > /dev/null)
mkdir -p "$lean_dir/data"
b="$root/translator/builtins"

one() {
  local v=$1 tree="$work/$1" gen main vec=() vec_ops=()
  python3 -I "$lean_dir/scripts/strip-hints.py" "$root/spectec/wasm-$v" "$tree/spec"
  mkdir -p "$tree/translator"
  cp -R "$root/translator/backend" "$root/translator/builtins" "$tree/translator/"
  if [[ $v == 3.0 ]]; then gen="$tree/translator/generated"; main=main.maude
  else gen="$tree/translator/generated/wasm-$v"; main=main-wasm-$v.maude; fi
  if [[ $v != 1.0 ]]; then vec_ops=("$b/vector-ops.maude"); vec=("$b/vector.maude"); fi
  mkdir -p "$gen"
  "$root/_build/default/bin/spec2maude.exe" -o "$gen/output.maude" --builtins \
    "$b/core-ops.maude" ${vec_ops[@]+"${vec_ops[@]}"} "$b/wasm-$v-ops.maude" \
    "$b/core.maude" ${vec[@]+"${vec[@]}"} "$b/wasm-$v.maude" "$tree"/spec/*.spectec 2> "$tree/log"
  "$root/_build/default/bin/il2json.exe" -o "$lean_dir/data/hintfree-$v.il.json" "$tree"/spec/*.spectec
  python3 -I "$lean_dir/scripts/check-otherwise.py" "$lean_dir/data/hintfree-$v.il.json"
  printf '%s\n' "load $tree/translator/backend/$main" "load $lean_dir/scripts/step-driver.maude" \
    'set print mixfix off .' 'set print flat on .' 'set show stats off .' 'set show timing off .' \
    "red in META-LEVEL : upModule('STEP-DRIVER, true) ." quit > "$tree/export.maude"
  local out="$lean_dir/data/hintfree-$v.maude.txt"
  "$maude_bin" -no-banner "$tree/export.maude" > "$out" 2>&1 < /dev/null
  if grep -qE '^(Warning|Advisory)' "$out"; then
    echo "wasm-$v: Maude reported diagnostics" >&2; grep -E '^(Warning|Advisory)' "$out" >&2; return 1
  fi
  "$lean_dir/.lake/build/bin/driver-check" "$out" exec RunState Step SpectecTerminal
}

status=0
pids=()
for v in "${@:-1.0 2.0 3.0}"; do for w in $v; do one "$w" & pids+=($!); done; done
for p in "${pids[@]}"; do wait "$p" || status=1; done
exit $status
