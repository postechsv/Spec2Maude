#!/usr/bin/env bash
# Step 3 export: load each Wasm model exactly as the model checker does
# (translator/backend/main*.maude) and print, with Maude's own parser and
# META-LEVEL, the metarepresentation of
#   * every module and view the model adds to the prelude (unflattened), and
#   * the flattened top module WASM-BUILTINS (everything Maude executes).
# Output: lean/data/wasm-VERSION.maude.txt (raw Maude output, read by Lean).
set -euo pipefail
lean_dir=$(cd "$(dirname "$0")/.." && pwd)
root=$(cd "$lean_dir/.." && pwd)
backend="$root/translator/backend"
maude_bin=${MAUDE:-maude}
work=$(mktemp -d "${TMPDIR:-/tmp}/spec2maude-lean-export.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$lean_dir/data"

names() {  # $1 = file to load or empty; prints "module NAME" / "view NAME"
  { [[ -n "$1" ]] && echo "load $1"; echo "show modules ."; echo "show views ."; echo "quit"; } > "$work/list.maude"
  "$maude_bin" -no-banner -no-advise "$work/list.maude" \
    | awk '/^(fmod|mod|fth|th) [A-Za-z0-9-]+$/ {print "module", $2} /^view [A-Za-z0-9<>-]+$/ {print "view", $2}'
}

names "" | sort > "$work/prelude.txt"
for v in 3.0 2.0 1.0; do
  case $v in 3.0) main=main.maude ;; *) main=main-wasm-$v.maude ;; esac
  names "$backend/$main" | sort | comm -13 "$work/prelude.txt" - > "$work/added-$v.txt"
  {
    echo "load $backend/$main"
    echo "set print mixfix off ."
    echo "set print flat on ."
    echo "set show stats off ."
    echo "set show timing off ."
    while read -r kind name; do
      case $kind in
        module) echo "red in META-LEVEL : upModule('$name, false) ." ;;
        view) echo "red in META-LEVEL : upView('$name) ." ;;
      esac
    done < "$work/added-$v.txt"
    echo "red in META-LEVEL : upModule('WASM-BUILTINS, true) ."
    echo "quit"
  } > "$work/export-$v.maude"
  out="$lean_dir/data/wasm-$v.maude.txt"
  "$maude_bin" -no-banner -no-advise "$work/export-$v.maude" > "$out" 2>&1
  if grep -qE '^(Warning|Advisory)' "$out"; then
    echo "wasm-$v: Maude reported diagnostics" >&2; grep -E '^(Warning|Advisory)' "$out" >&2; exit 1
  fi
  echo "wasm-$v: $(grep -c '^result' "$out") metarepresentations ($(wc -l < "$work/added-$v.txt" | tr -d ' ') added modules/views + flattened top), $(wc -c < "$out" | tr -d ' ') bytes"
done
