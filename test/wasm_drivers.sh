#!/usr/bin/env bash
# Check each public executable driver against the same observable Wasm call, and
# the WAST table.grow limit inside a larger instruction sequence with and
# without hint(split_head).
set -euo pipefail
cd "$(dirname "$0")/.."
dune build bin/wasm2maude.exe bin/spec2maude.exe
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

# 20000000 exceeds the allocation limit of the WAST runtime, so table.grow must
# return -1; the operands and instructions around it must be kept.
cat >"$work/grow.wast" <<'EOF'
(module (table $t 1 funcref)
  (func (export "one") (param i32) (result i32)
    (i32.const 5) (table.grow $t (ref.null func) (local.get 0)) (nop) (i32.add))
  (func (export "two") (result i32)
    (table.grow $t (ref.null func) (i32.const 1)) (drop)
    (table.grow $t (ref.null func) (i32.const 20000000))))
(assert_return (invoke "one" (i32.const 20000000)) (i32.const 4))
(assert_return (invoke "one" (i32.const 1)) (i32.const 6))
(assert_return (invoke "two") (i32.const -1))
EOF
root=$PWD
for version in 2.0 3.0; do
  generated=translator/generated/wasm-$version
  if [[ $version == 3.0 ]]; then generated=translator/generated; fi
  for hint in split unary; do
    copy="$work/$hint-$version"
    mkdir -p "$copy"
    cp -R spectec translator wasm2maude "$copy"
    if [[ $hint == unary ]]; then
      perl -pi -e 's/ hint\(split_head\)//' "$copy/spectec/wasm-$version"/*.spectec
      "$root/_build/default/bin/spec2maude.exe" -o "$copy/$generated/output.maude" \
        --builtins translator/builtins/{core,vector,wasm-$version}{-ops,}.maude \
        "$copy/spectec/wasm-$version"/*.spectec >"$work/translate.log" 2>&1
    fi
    (cd "$copy" && "$root/$tool" suite-run "$work/grow.wast" --wasm "$version" \
      --maude "${MAUDE:-maude}" --timeout 60 -o "$work/report") >/dev/null 2>&1 || true
    if ! grep -q '^PASS' "$work/report"; then cat "$work/report"; exit 1; fi
    echo "wasm_drivers: wasm-$version table.grow $hint PASS"
  done
done
