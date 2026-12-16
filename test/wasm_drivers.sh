#!/usr/bin/env bash
# Check each public executable driver against the same observable Wasm call.
set -euo pipefail
cd "$(dirname "$0")/.."
dune build bin/wasm2maude.exe
tool=_build/default/bin/wasm2maude.exe
work=$(mktemp -d "${TMPDIR:-/tmp}/spec2maude-drivers.XXXXXX")
trap 'rm -rf "$work"' EXIT
echo '(module (func (export "f") (result i32) (i32.add (i32.const 2) (i32.const 3))))' >"$work/add.wat"
cp "$work/add.wat" "$work/add.wast"
echo '(assert_return (invoke "f") (i32.const 5))' >>"$work/add.wast"

execute() {
  "${MAUDE:-maude}" -no-banner -no-wrap "$@" </dev/null >"$work/log" 2>&1
  if grep -E 'Warning:|Advisory:|^\*\*\*' "$work/log"; then exit 1; fi
}

for version in 1.0 2.0 3.0; do
  loader=translator/backend/main-wasm-$version.maude
  if [[ $version == 3.0 ]]; then loader=translator/backend/main.maude; fi
  args=("$work/add.wat" --wasm "$version" --invoke f -o "$work/main.maude")
  "$tool" run "${args[@]}"
  execute "$work/main.maude"
  grep '^result RunState:' "$work/log" | grep -Fq 'CONST(I32, # 5) | nil >)'
  "$tool" modelcheck "${args[@]}" --expect i32:5 --reject i32:6
  execute "$work/main.maude"
  grep -Fq 'result ModelState: finished(CONST(I32, # 5))' "$work/log"
  [[ $(grep -c '^result Bool: true$' "$work/log") == 2 ]]
  grep -q '^result ModelCheckResult: counterexample' "$work/log"
  "$tool" harness "${args[@]}" --module-name CHECK-ADD --prefix sample
  echo 'rew in CHECK-ADD : sampleCall(nil) .' >>"$work/main.maude"
  execute "$loader" "$work/main.maude"
  grep -Fq 'result sampleRunState: sampleResult(CONST(I32, # 5))' "$work/log"
  "$tool" wast-run "$work/add.wast" --wasm "$version" -o "$work/main.maude"
  execute "$work/main.maude"
  grep -q '^result ScriptState: script.done$' "$work/log"
  "$tool" suite-run "$work/add.wast" --wasm "$version" --maude "${MAUDE:-maude}" -o "$work/report"
  grep -q '^PASS' "$work/report"
  echo "wasm_drivers: wasm-$version PASS"
done
