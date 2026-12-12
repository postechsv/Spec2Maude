# Baseline: Official Wasm Test Suite Results

## How many test files in the official Wasm test suite pass?

- Time limit: 120 seconds per test file (end-to-end wall-clock time)
- SpecTec Interpreter: 254/260 passed (6 timeouts)
- Spec2Maude: 250/260 passed (10 timeouts)

## How often is Spec2Maude faster than the SpecTec interpreter?

Among the 249 test files that both systems passed:

- Spec2Maude was faster on 227 test files (91.16%).
- Spec2Maude was slower on 22 test files (8.84%).

## Test Files Where Spec2Maude Was Slower

| Test File | SpecTec Interpreter (s) | Spec2Maude (s) | Difference (s) |
|---|---:|---:|---:|
| `skip-stack-guard-page.wast` | 5.2099 | 67.8685 | +62.6586 |
| `call.wast` | 9.0253 | 54.4375 | +45.4122 |
| `float_exprs.wast` | 5.5938 | 35.4099 | +29.8162 |
| `call_ref.wast` | 8.7078 | 23.8648 | +15.1569 |
| `bulk-memory/table_copy.wast` | 4.8980 | 9.9390 | +5.0410 |
| `memory64/table_copy64.wast` | 5.0399 | 9.5664 | +4.5264 |
| `br_table.wast` | 4.6660 | 8.2489 | +3.5829 |
| `multi-memory/float_exprs1.wast` | 5.4747 | 7.7087 | +2.2340 |
| `memory64/table_init64.wast` | 4.8307 | 6.9883 | +2.1576 |
| `bulk-memory/table_init.wast` | 4.9337 | 6.6958 | +1.7621 |
| `fac.wast` | 4.7322 | 6.4739 | +1.7417 |
| `loop.wast` | 5.0336 | 6.0032 | +0.9696 |
| `names.wast` | 4.7593 | 5.4500 | +0.6908 |
| `bulk-memory/bulk.wast` | 9.1803 | 9.6505 | +0.4702 |
| `f64_cmp.wast` | 4.7594 | 5.0805 | +0.3211 |
| `multi-memory/memory_fill0.wast` | 9.1467 | 9.4650 | +0.3183 |
| `left-to-right.wast` | 4.9108 | 5.1850 | +0.2741 |
| `f32.wast` | 4.9494 | 5.1583 | +0.2089 |
| `simd/simd_f64x2_cmp.wast` | 5.1545 | 5.2187 | +0.0642 |
| `f64.wast` | 4.9681 | 5.0204 | +0.0523 |
| `multi-memory/linking0.wast` | 4.5088 | 4.5410 | +0.0322 |
| `simd/simd_f32x4_cmp.wast` | 5.2278 | 5.2443 | +0.0165 |