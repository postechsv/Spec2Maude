# Baseline: Official Wasm Test Suite Results

## 1. Wasm 3.0 Official Core Suite (260 `.wast` files, 파일당 300s 제한)

| | Spec2Maude (Maude 3.5.1) | SpecTec Interpreter |
|---|---|---|
| PASS / TIMEOUT | **253 / 7** | **257 / 3** |
| 총 wall time | 47m 20s (2837.2s) | 38m 24s (2303.6s) |
| 파일당 wall 중앙값 | 0.1s | 3.0s |

- **파일별 비교 (260개)**: 
  - Spec2Maude가 **247개** 더 빠름, **13개** 더 느림
    - 파일당 평균 29.3배 빠름 (기하평균 19.3배, 중앙값 26.1배; 타임아웃 제외 둘 다 PASS한 244개 기준 평균 22.3배, 총합 시간 12.3배 더 빠름)
  - 양쪽 모두 300s 타임아웃: `return_call.wast`, `return_call_ref.wast`
  - SpecTec만 타임아웃: `gc/type-subtyping.wast` 300.1s vs Maude 0.2s
- **측정 비고**:
  - SpecTec 기본 설정은 `is_long_test` 12개 파일을 스킵하므로, 본 측정에서는 파일명만 변경해 12개도 실제 실행함.
  - SpecTec은 `assert_exhaustion`을 검사하지 않음(`| _ -> pass`). 따라서 `skip-stack-guard-page.wast`는 SpecTec이 실제 테스트를 측정하지 않았으며, 이를 제외하면 Spec2Maude가 더 느린 파일은 **12개**임.

### Spec2Maude가 더 느린 파일 목록

| 파일 | Spec2Maude | SpecTec | 비고 |
|---|---:|---:|---|
| `bulk-memory/memory_fill.wast` | TIMEOUT (300.0s) | 46.8s | |
| `bulk-memory/memory_copy.wast` | TIMEOUT (300.1s) | 67.6s | |
| `memory64/memory_fill64.wast` | TIMEOUT (300.0s) | 82.0s | |
| `memory64/memory_copy64.wast` | TIMEOUT (300.1s) | 94.8s | |
| `return_call_indirect.wast` | TIMEOUT (300.0s) | 120.4s | |
| `memory64/memory_grow64.wast` | 236.9s | 103.2s | |
| `memory_grow.wast` | 178.5s | 82.5s | |
| `call_indirect.wast` | 143.5s | 16.8s | |
| `skip-stack-guard-page.wast` | 57.7s | 3.0s | **SpecTec 미측정** (`assert_exhaustion` 10개 미실행) |
| `call.wast` | 27.2s | 5.6s | |
| `float_exprs.wast` | 18.6s | 3.5s | |
| `call_ref.wast` | 8.3s | 5.0s | |
| `bulk-memory/table_copy.wast` | 3.7s | 3.2s | |

### Maude가 더 느린 주원인: Rule & Condition Failure 집중

Maude `show profile` 및 macOS `sample` 확인 결과, 느려지는 원인은 대량의 **rule/condition failure**가 반복되면서 중첩 `=>` 조건(`StateTransitionGraph`)을 계속 열기 때문임(누적 Store `Z`가 클수록 실패 1회당 비용도 함께 커짐).

- **`step-read-heat` / `step-pure-heat` 실패**: 매 `Step`마다 양쪽 모두 시도되며 대량 실패 (`call`: 각 `38.2만` / `32.6만` 회, `memory_fill` 2M스텝: `289만` / `300만` 회, `float_exprs`: `4.7만` / `4.8만` 회).
- **`step-ctxt-instrs-heat-3` 100% 실패**: 1번 조건(`identifyFocus(...) => ...`)을 매번 실행한 뒤 2번 조건(`VAL* =/= nil or INSTR_1* =/= nil`)에서 전부 실패 (`call` `21.6만` 회, `memory_fill` 2M스텝 `144.4만` 회, `float_exprs` `1.6만` 회, `call_indirect` 5만스텝 `3.5만` 회, `return_call_indirect` 5만스텝 `3.8만` 회).
- **`step-ctxt-instrs-heat-1` 실패**: `call` `7.8만` 회, `memory_fill` 2M스텝 `66.7만` 회, `float_exprs` `1.5만` 회.
- **`focus-call-ref-hostfunc-res` 100% 실패 / `subst-typevar` 실패**: `CALL-REF`마다 호스트함수 규칙 조건 5개를 통과한 뒤 6번 `HOSTFUNC` 조건에서 100% 실패 (`call` `5.5만` 회), `call_indirect`(5만스텝)에서 `subst-typevar` 88% 실패(`2.6만` 회).
- **`exhaustion-done` 실패 (`skip-stack-guard-page`)**: 매 스텝 실패(`1.77만` 회)하며 `activeFrameDepth(close(...))`를 호출해 전체 rewrite의 56% 소모.

---

## 2. `fib32.wat` (`i32`, `n <= 1 -> 1`, 3회 평균 wall time)

| N (결과) | Maude `rew` | Maude `search` | SpecTec Interpreter |
|---:|---:|---:|---:|
| 5 (`8`) | 0.1s | 0.1s | 2.9s |
| 10 (`89`) | 0.1s | 0.1s | 2.9s |
| 15 (`987`) | 0.4s | 0.5s | 3.1s |
| 20 (`10946`) | 3.6s | 5.1s | 5.1s |