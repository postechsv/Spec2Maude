# Spec2Maude 실행 최적화 개발 계획 (2026-12-15)

대상 독자: 이전 대화를 모르는 구현자(Codex). 이 문서만 읽고 시작할 수 있게 썼다.
상태: **① 완료(2026-12-15, 1절). ②부터 구현할 차례다.** 아래 표의 속도는 생성된 Maude를 후처리한 실험 프로토타입의 값이다. ① 구현의 실측은 1.6절.

순서: **① Baseline 개선(`wrap` 제거) → ② Sort-Based Focusing → ③ Partial Evaluation**.
`foc` 상태 표현 변경은 PE가 아니므로 **③-F**로 따로 두고, 별도 승인 전에는 구현하지 않는다.

| 단계 | fib(20) `rew` | fib(20) `search` | 프로토타입 이름 |
|---|---|---|---|
| 현재 baseline | 7.35 s | 27.0 s | `B0` |
| ① 홀 스택 | 3.61 s | 6.28 s | `STK` |
| ①+② | 2.32 s | 4.21 s | `STK+FEQ` |
| ①+③ (PE까지, 상태 표현은 ① 그대로) | 1.89 s | 5.29 s | `FAU` |
| ①+③+③-F (`foc`) | **0.52 s** | **2.68 s** | `FFOC` |

Maude 3.5.1, Apple M5, 순차 실행. rew n=3, search n=2의 중앙값. search는 모두 251,746 상태.
원자료: `perf/log/FINAL-rew.txt`, `perf/log/FINAL-search.txt`.
**0.52초는 PE만의 효과가 아니다.** PE까지는 1.89초이고 나머지는 상태 표현 변경의 효과다. 또 PE(`FAU`)의 search는 ②보다 느리다(5.29 대 4.21초).

---

## 0. 공통 사항

### 0.1 경로와 작업 위치
| 이름 | 경로 | 규칙 |
|---|---|---|
| 원본 | `~/Dev/projects/Spec2Maude` (branch `technique-b` `f1e7e78`; `baseline` `ab71a8a`, `main` `e0231b5`) | 사용자가 작업 위치로 지정하기 전에는 수정 금지 |
| 논문 초안 | `~/Dev/projects/Spec2Maude-techrep` (`sections/execution.tex`) | 수정 금지 |
| 실험 도구 | `~/Dev/projects/WasmSuiteTest/experiments/20261215-perf/perf` | 측정·그래프 비교 도구와 기록(0.4). 저장소 밖. 같은 폴더에 `PERF_INVESTIGATION.md`, 처음 판 `DEVELOPMENT_PLAN-original.md` |

- 이 문서에서 `translator/…`, `wasm2maude/…`, `spectec/…`, `test/…`는 저장소 루트 기준이고, `perf/…`는 `~/Dev/projects/WasmSuiteTest/experiments/20261215-perf/perf` 기준이다.
- 2절 이후의 줄 번호는 `8d7b1cc` 기준이다. 바뀌었으면 함수 이름으로 찾는다.
- commit, push는 하지 않는다. 사용자가 직접 한다.
- 먼저 읽을 것: `AGENTS.md`, `docs/TRANSLATION.md`의 heating/cooling 절(600–735행), `translator/heatcool.ml` 머리 주석. 문서가 코드와 다르면 코드와 실행이 기준이다.

### 0.2 지켜야 할 원칙
1. 전이 하나 = source `Step` 하나. 중간 계산이 `search` 상태로 드러나면 안 된다.
2. `eq`/`ceq`는 수학적으로 참이고 합류·종료해야 한다. source의 선택(한 sequence를 여러 방법으로 나누는 것, `memory.grow` 성공/실패)은 `rl`로 남긴다.
3. `LABEL_`, `TRAP`, `Step` 같은 이름으로 분기하지 않는다. IL AST와 hint에서 유도한다. 이 문서의 Wasm 이름은 예시다.
4. premise 순서와 변수 바인딩을 보존한다. 속도를 위해 `.spectec`의 premise 순서를 바꾸지 않는다.
5. hint 조합은 사용자의 선택이다. `hint(k_heatcool)`만 쓴 경우도 계속 옳게 번역되어야 한다.
6. 지원하지 않는 모양은 `Unsupported` 진단(AST 종류, 위치, 규칙 이름, 이유)을 낸다. 조용히 근사하지 않는다.
7. 작고 직접적인 재귀 함수를 쓴다. 새 framework를 만들지 않는다.

### 0.3 용어와 현재 동작
- **heating**: `LABEL_ n {..} instr*`의 안쪽을 꺼내 실행 요청으로 만든다. **cooling**: 결과를 다시 넣는다. **hole**: 꺼낸 자리와 바깥 값들. 예: `hole-Step-ctxt-label(INSTR_0*, N)`.
- **Proper 리스트**: 값이 아닌 첫 원소가 더 실행할 명령인 리스트. **NonProper**: 값뿐이거나 첫 비값 원소가 `BR`, `TRAP`처럼 바깥 문맥이 소비하는 결과형(`hint(maude_result)`)인 리스트. 모든 리스트는 둘 중 정확히 하나다.
- **열린 홀**: 안쪽이 Proper인 동안 다시 넣지 않고 상태에 남긴 홀.

현재 상태와 driver(① 이후, `wasm2maude/run-runtime.maude`):
```maude
--- 상태: < C | H1 H2 ... >   (C가 다음 step이 실행할 configuration, 뒤는 열린 홀 스택)
crl [step] : exec(< C | HS >) => exec(< K | HS >) if Step(C) => K .
```
자세한 식은 1.2절.

### 0.4 기준 자료와 명령
```bash
dune build
test/non_wasm.sh                     # technique-b 36개, main/baseline 32개. 2026-12-15 모두 PASS
test/spectec_to_maude.sh             # 1.0/2.0/3.0 번역, checked-in 출력 비교, Maude load
WASM_VERSION=3.0 RESULT_DIR=<새 디렉터리> test/wasm_core_suite.sh   # 2.0, 1.0도 같은 방식
```
생성 출력을 의도적으로 바꾸면 `test/spectec_to_maude.sh`가 출력하는 `regenerate it with:` 명령으로 다시 만들고, diff를 읽은 뒤 검사한다.

실험 도구:
| 파일 | 용도 |
|---|---|
| `~/Dev/projects/WasmSuiteTest/experiments/20261215-perf/PERF_INVESTIGATION.md` | 실험 기록 전체. 앞부분의 "첫 FFOC" 수치(509/2729 ms, depth 0/1/3)는 버그 버전이므로 쓰지 않는다 |
| `perf/mkv.py NAME STK FEQ BR …` | `perf/v/B0`에서 변형을 만드는 후처리기. 이름이 하드코딩된 프로토타입이다 |
| `perf/fuse.py` | ③, ③-F 프로토타입 |
| `perf/v/<변형>/{output,run-runtime,all}.maude` | 변형별 생성 Maude |
| `perf/in/{fib15,fib20,depth0..160}.maude` | 실행 입력 |
| `perf/run.py V1,V2 PROG[,PROG2] rew\|search N` | 시간·rewrite·상태 수·결과 해시 |
| `perf/sem/cmp.py PROG V1 V2` | 홀을 다시 넣은 뒤 **도달 그래프 전체**(노드·간선) 비교 |
| `perf/sem/{grow,mix,trap,exn,uncaught}.maude` | 의미 비교용 작은 프로그램 |
| `perf/mkwast.py`, `perf/suite/` | 변형으로 공식 suite를 돌리기 위한 트리 |
| `perf/plan-evidence/` | 0.5(해결됨) 결함의 수정 전 재현 |

새 translator 출력을 측정하려면 ① 이후의 변형 `perf/v/BL`(baseline `ab71a8a`)을 새 이름으로 복사하고 `output.maude`, `types.maude`, `run-runtime.maude`와 `translator/builtins/*.maude`를 교체한다. `cmp.py`의 `kind()`는 **변형 이름**으로 상태 모양을 고르며, 이름이 `WS`로 시작하면 ①의 `< C | HS >` 모양으로 본다. 새 이름이 그 모양이면 `kind()`에 추가한다.

### 0.5 (해결됨) late-condition 열린 홀 결함
①과 함께 고쳤다. 1.3절.

### 0.6 문헌 근거의 범위
| 문헌 | 쓰는 곳 | 그대로 인용할 수 없는 이유 |
|---|---|---|
| Danvy–Nielsen 2004, *Refocusing in Reduction Semantics*; *Generalized Refocusing* 2017 | ①, ③-F | 유일 분해와 결정적 언어를 가정. `TRAP`처럼 분할이 여럿이면 범위 밖 |
| Șerbănuță–Roșu–Meseguer, I&C 2009, Thm 2(3), Thm 3 | ①의 증명 틀(split/plug를 등식으로, 문맥을 스택으로) | 문맥 축약의 유일 분해 가정 |
| K의 `KProper`/`KResult`, strictness | ①, ② | 구현 방식의 선례이지 우리 번역의 증명은 아님 |
| Durán 외, *Programming and symbolic computation in Maude*, JLAMP 110 (2020) §3 | ②, 모든 `eq` | 실행 가능 조건(등식의 합류·종료, 규칙의 coherence)을 우리가 보여야 함 |
| Jones–Gomard–Sestoft, *Partial Evaluation* 4장 | ③ (transition compression) | 함수형 언어 기준. 코드 중복과 무한 펼치기 주의 |
| Alpuente 외, *Unfolding Completeness* | ③의 위험 | 조건 없는 규칙 대상, associativity만 있는 경우 제외, 보존하는 것은 reduct이지 한 step이 아님 |
| Farzan–Meseguer, AMAST 2006, Thm 1 | 이후의 invisible transition | 규칙 조건이 등식뿐이어야 함 → ③에서 `=>` 조건을 없애면 이 조건에 가까워진다 |

교수님 미팅(`~/Downloads/1211PM-transcript.txt`): 01:01–01:05 "더 실행할 것이 없을 때만 cooling, 그것을 조건이 아니라 sort로"(①), 01:51–01:56 결정적 명령 sort를 나눠 등식으로(②), 01:25–01:30 baseline **다음 단계**로 Step-pure 등의 heat/cool을 PE로 제거해 ADD 규칙에 문맥이 붙은 모양으로(③). `foc`는 미팅에서 나온 내용이 아니다.

---

## 1. ① Baseline 개선: `wrap` 제거 — **완료 (2026-12-15)**

커밋: `technique-b` `f1e7e78`, `baseline` `ab71a8a`, `main` `e0231b5` (같은 변경. `main`/`baseline`에는 θ₃ 제거가 없다).

### 1.1 문제였던 것
활성 설정이 왼쪽 중첩의 맨 안쪽에 있어, 매 step `wrap`이 홀 깊이만큼 내려가고 결과 항도 그만큼 다시 만들었다.
- fib(15)에서 `wrap` 등식 적용 831,258회, 전체 rewrite의 38%, step당 36.6회(`perf/log/print-fib15.txt`).
- `wrap`은 source나 논문에 있는 연산이 아니라 구현에서 들어온 연산이었다.

### 1.2 구현된 표현
step 사이의 상태는 **다음 step이 실행할 configuration을 맨 앞에, 열린 홀을 그 뒤의 스택에** 둔다(K의 `<k> C ~> K </k>`, Șerbănuță–Roșu–Meseguer I&C 2009 9절의 continuation). 스택은 Maude prelude `LIST`와 같은 방식의 리스트다.
```maude
sorts Hole HoleStack KState .
subsort Hole < HoleStack .
subsort Hole-Step-ctxt-instrs < Hole .                     --- 열릴 수 있는 홀마다
op nil : -> HoleStack [ctor] .
op __ : HoleStack HoleStack -> HoleStack [ctor assoc id: nil] .
op <_|_> : KCont HoleStack -> KState [ctor] .
op close : KState -> SpectecTerminal .
eq close(< K-CONT | nil >) = close(K-CONT) .

--- 열린 홀마다 세 식 (heatcool.ml: open_hole)
eq < (K-OPEN ~> K-HOLE) | K-STACK > = < K-OPEN | (K-HOLE K-STACK) > .               --- push
eq < (Z' ; NPINSTR'*) | (hole-Step-ctxt-label(INSTR_0*, N) K-STACK) >              --- 스택 위 cooling
 = < (Z' ; (LABEL- N { INSTR_0* } NPINSTR'*)) | K-STACK > .
ceq close(< K-CONFIG | (hole-Step-ctxt-label(INSTR_0*, N) K-STACK) >)               --- 관찰용 close
 = close(< (Z' ; (LABEL- N { INSTR_0* } INSTR'*)) | K-STACK >) if Z' ; INSTR'* := K-CONFIG .
eq < (K-PROPER ~> K-HOLE-2) | K-STACK > = < K-PROPER | (K-HOLE-2 K-STACK) > .       --- block 홀만
```
예: `1 (LABEL_ 1 {} (2 3 ADD NOP)) DROP`에서 `LABEL_` 안을 실행한 다음 상태는
`< Z ; 5 NOP | hole-Step-ctxt-label(nil, 1) hole-Step-ctxt-instrs(1, DROP) >`이다.

driver(`wasm2maude/run-runtime.maude` 등):
```maude
crl [step] : exec(< C | HS >) => exec(< K | HS >) if Step(C) => K .
```
`Step(C) => K`는 스택을 건드리지 않으므로 비용이 홀 깊이에 비례하지 않는다. `Step` 요청 **안쪽**의 `_~>_` heating/cooling, `KOpen`, `KCont`, `ProperConfig`, 기존 `close`는 그대로다.

표기 결정: `_>_`/`none` 사슬, 관계마다 하나의 일반 pop 식(sort 검사 조건), K처럼 모든 것을 하나의 assoc `~>` 리스트로 두는 방식을 비교했다. 관례(prelude `LIST`, PLC `strictness.maude`, I&C 2009 Table 12의 구문별 cooling)에 맞는 것이 위의 형태다. assoc `~>` 하나로 두면 `KOpen` 필터가 사라지거나(타입 없음), 경로 sort 선언이 3.0에서 69개 필요하고 더 느렸다.

### 1.3 함께 고친 결함 (구 0.5)
실행 premise 뒤에 다른 premise가 있으면 그 홀은 열지 않는다(`heatcool_rule`의 `last`). 예: `-- Step: ...` 다음 `-- if n = 1`이면 매 step cooling하며 조건을 검사한다. 테스트 `test/non-wasm/heatcool-block-late-condition`. Wasm 1.0/2.0/3.0에는 해당 규칙이 없어 Wasm 출력은 바뀌지 않았다.

### 1.4 의미 보존 증명 방향 (미완)
`⟦<C | HS>⟧`를 홀을 모두 다시 넣은 configuration이라 하자.
- **O1**: push·cool 식은 `⟦·⟧`를 바꾸지 않는다. 식마다 직접 확인한다.
- **O2**: 합류·종료. 안쪽이 Proper이면 block cool이 안 되고 NonProper이면 된다. 맨 위 홀은 하나이므로 겹침이 없다.
- **O3**: `S → S'`이면 `⟦S⟧ ~> ⟦S'⟧`, 반대로 `⟦S⟧ ~> c`이면 `⟦S'⟧ = c`인 `S → S'`이 있다. 역방향에서 "바깥 규칙이 열린 block을 실행하지 않음"(`k_heatcool_proper`의 가정, 검사 안 함)이 쓰인다.
- 틀은 I&C 2009 Thm 2(3), Thm 3. 유일 분해 가정은 "스택의 홀 안쪽이 Proper"라는 불변식으로 바꿔야 한다. **증명은 아직 쓰지 않았다.**

### 1.5 검증 결과
- `test/non_wasm.sh`: technique-b 36/36, main·baseline 32/32 PASS. 기존 기대값은 새 출력을 복사하지 않고 상태를 대응시켜 바꿨다.
- `test/spectec_to_maude.sh` 1.0/2.0/3.0 PASS, 경고·advisory 0.
- `perf/sem/cmp.py`: `grow mix trap exn uncaught`와 fib(15)(22,689 상태)의 노드·간선이 `wrap` 버전과 같다(technique-b 출력).
- `wasm2maude run/modelcheck`(1.0/2.0/3.0), `harness`(3.0) 결과가 이전과 같다.
- 공식 wast 14개 PASS(3.0: block, br, call, nop, exceptions/throw, exceptions/try_table; 2.0·1.0: block, br, memory_grow, nop). **suite 전체는 돌리지 않았다.**

### 1.6 측정
**측정 대상:** `baseline` 바로 전 커밋 `1ae565e`(`wrap`, 변형 `BA`)과 ① 커밋 `ab71a8a`(스택, 변형 `BL`). 둘 다 θ₃ heating 규칙이 있다. 생성 출력·driver·builtins는 각 커밋의 파일 그대로 썼다.
**환경:** Maude 3.5.1, Apple M5, 순차 실행, 두 변형을 번갈아 실행. CPU ms의 중앙값과 [최소–최대] 범위. 원자료: `perf/log/BASELINE-20261215.txt`.

| 입력 | 명령 | `wrap` (BA) | 스택 (BL) | rewrite 수 BA → BL |
|---|---|---|---|---|
| fib(20) | `rew`, n=3 | 8,604 ms [8,585–8,822] | **4,743 ms** [4,676–4,824] | 30.2M → 17.2M |
| fib(20) | `search =>!`, n=2 | 32,162 ms [31,879–32,446] | **6,236 ms** [6,213–6,258] | 39.7M → 26.7M |
| 홀 깊이 0 | `rew`, n=3 | 47 ms | 38 ms | 108K → 90K |
| 홀 깊이 40 | `rew`, n=3 | 185 ms | 51 ms | 575K → 128K |
| 홀 깊이 160 | `rew`, n=3 | 741 ms | 83 ms | 2.47M → 243K |

- search 상태 수는 둘 다 251,746, 결과는 둘 다 `CONST(I32, # 10946)`.
- BA는 문서 맨 위 표의 B0(technique-b `8d7b1cc`, 7.35/27.0초)보다 느리다. 두 브랜치의 생성 출력 차이는 θ₃ heating 규칙이다. BL에서 그 규칙만 지운 변형(`ABL-NOT3`)은 3,741 ms, rewrite 15,050,100으로, ① 변경을 technique-b에 적용한 출력(`WSF` 3,829 ms, 같은 rewrite 수)과 맞는다. BA와 B0의 차이 자체는 따로 재지 않았다.
- 깊이에 따라 늘던 비용이 거의 사라졌다(0→160: BA 16배, BL 2.2배).

**시간 분해** (BL, fib(20), 251,743 source step). 세 가지를 따로 쟀다.

(1) 문장별 rewrite 수 (`set profile on`, fib(15) `rew`, 원자료 `perf/log/BASELINE-PROFILE-20261215.txt`). 전체 1,546,852 rewrite.

| 분류 | rewrite 비율 | 조건 실패 |
|---|---|---|
| 리스트 길이 `size`/`$size` | 27.0% | – |
| 타입 치환·검사(`subst-*`, `Expand`, `unroll*`, `blocktype`) | 15.7% | – |
| Bool 연산(prelude의 `or`→`xor`/`and` 정규화) | 11.0% | – |
| heating/cooling/홀(스택 식 포함) | 5.4% | 170,628 |
| `identifyFocus` | 3.2% | 65,081 |
| record 필드 접근 | 2.8% | – |

조건 실패가 많은 규칙: `step-pure-heat`·`step-read-heat` 각 41,425회 시도(매 step 둘 다 시도, 하나만 성공), θ₃ `step-ctxt-instrs-heat-3` 매치 18,741·성공 0·실패 37,482, `step-ctxt-instrs-heat-1` 실패 35,502, `focus-call-ref-func` 실패 29,580, `focus-call-ref-hostfunc-res` 실패 23,664(성공 0).

(2) 분류별 시간: 통제 실험 (`perf/mkabl.py`, 원자료 `perf/log/ABLATION-20261215.txt`). 결과 해시는 모두 BL과 같다. `rew` n=5, `search` n=3, 번갈아 실행, 중앙값.
- 함수 비용은 "한 번 계산하는 wrapper"(X1)와 "같은 일을 별도 사본으로 한 번 더 하는 wrapper"(X2)의 차이로 잰다. 같은 항을 두 번 쓰면 Maude가 공유해 한 번만 계산하므로 사본을 쓴다.

| 대상 | 방법 | `rew` 시간 | `search` 시간 |
|---|---|---|---|
| BL | – | 4,666 ms | 6,245 ms |
| `size` 전체 | SZ2 − SZ1 | **259 ms (5.6%)** | 419 ms (6.7%) |
| `Expand`와 그 아래 타입 계산 | EX2 − EX1 | **529 ms (11.3%)** (EX2 범위 넓음 5,005–5,761) | 948 ms (15.2%) |
| Bool `or`/`and` | `or-else`/`and-then`으로 교체 | 4,963 ms (이득 없음, 범위 4,650–5,244) | 6,249 ms (이득 없음) |
| θ₃ heating 규칙 | 규칙 제거 | **−925 ms (−19.8%)** | −1,045 ms (−16.7%) |
| ②의 heating `=>` 조건 | 프로토타입 `STK` → `STK+FEQ` (θ₃ 없는 출력 기준) | 3,725 → 2,347 ms (**−37%**) | – |

(3) 함수 단위 CPU (macOS `sample`, 실행 전체 1 ms 간격, 함수 **이름**으로 분류; `perf/profbuckets.py`, 원자료 `perf/log/BASELINE-SAMPLE-{rew,search}-full-20261215.txt`).

| | `rew` (3,366 표본) | `search` (5,107 표본) |
|---|---|---|
| hash-consing·상태/조건 탐색 표(`HashConsSet`, `PointerSet`, `SearchState`, `StateTransitionGraph`) | 35.5% | 30.4% |
| malloc/free/memset | 31.4% | 31.7% |
| 매칭(`LhsAutomaton`) | 14.6% | 13.0% |
| 식·규칙 적용과 항 생성 | 11.3% | 12.9% |
| GC 표시 | 0.1% | 3.4% |
| 기타 | 7.1% | 8.5% |

**해석:**
- 가장 큰 시간은 `=>` 조건을 푸는 Maude의 탐색 기구(상태 표와 hash-consing)와 그 메모리다. `rew`에는 최상위 search가 없으므로, 이 표는 driver·heating·`identifyFocus`의 `=>` 조건이 만든다(Maude 구현에서의 추론). 통제 실험에서 heating의 `=>`를 `:=`로 바꾼 ②가 −37%였던 것이 이 해석과 맞다. 문장별 시간으로 나눈 것은 아니다.
- rewrite 수와 시간은 다르다. `size`는 rewrite의 27%지만 시간은 5.6%, Bool 정규화는 11%지만 시간 이득이 없었다.
- θ₃ 규칙 제거(technique-b에서 한 것)가 −20%로 ②와 별개의 큰 항목이다.
- `Expand` 쪽 타입 계산(11%)은 이 계획 밖이다. 다룰지는 따로 정한다.

---

## 2. ② Sort-Based Focusing

### 2.1 문제
`identifyFocus`가 모든 명령에 대해 `rl`이고 heating 조건이 `=>` 탐색이다. `ADD`처럼 분할이 하나뿐인 명령도 매번 탐색 그래프를 만든다.

### 2.2 방법과 근거
첫 비값 명령의 **sort**로 나눈다.
- 분할이 최대 하나인 명령: `identifyFocus`를 `eq`로, heating 조건을 `:=`로.
- 분할이 여럿일 수 있는 명령: 지금처럼 `rl`과 `=>`.

함수의 값이 하나일 때만 등식으로 쓰므로 0.2의 원칙 2와 맞다.

교수님 제안(1211 미팅 01:51–01:59)은 `identifyFocus`만 sort로 overload하는 것이고, heating 규칙을 둘로 나누는 것은 측정에서 나온 추가 단계다. ① 위에서 둘을 따로 쟀다(`perf/log/EQONLY-20261215.txt`, fib(20), 결과 해시 같음, `trap` 그래프 같음).

| 변형 | 바꾼 것 | `rew` | `search` | rewrite 수 |
|---|---|---|---|---|
| `STK` | 없음(①) | 3,805 ms | 7,316 ms | 15.05M |
| `STK+EQONLY` | `identifyFocus`만 `eq`(TRAP, THROW_REF는 `rl`), heating은 `=>` 그대로 | 3,055 ms (−20%) | 5,827 ms (−20%) | 10.11M |
| `STK+FEQ` | 위 + 결정적 명령의 heating을 `:=`로 분리 | 2,462 ms (−35%) | 4,905 ms (−33%) | 10.11M |

- `identifyFocus`만 바꿔도 20% 준다. `rl`이면 Maude는 결과가 여럿일 수 있다고 보고, 조건 안의 rewrite를 탐색 기구(상태 표, hash-consing)로 계산하고 뒤의 조건이 실패하면 다른 규칙·다른 리스트 분할을 계속 시도한다. `eq`는 처음 맞는 식으로 확정한다. 그래서 결과가 하나라는 것이 sort로 보장된 곳에만 `eq`를 쓸 수 있다.
- heating 분리의 추가 이득(−19%)은 rewrite 수가 같으므로 `=>` 조건의 탐색 기구 비용이다. heating을 하나로 두고 `:=`를 쓰면 TRAP의 여러 분할을 잃으므로 둘로 나눠야 한다.
- B0(`wrap`) 위에서는 `identifyFocus`만 바꾼 실험(`USR`)이 7.35→7.05초로 이득이 거의 없었다. `wrap` 비용이 가려서다. ① 이후에는 위 표가 기준이다.

### 2.3 변환과 예시
```maude
--- 결정적: ADD는 바로 앞 값 두 개로 분할이 정해진다
eq identifyFocus(Z, VAL* CONST(NT, C1) CONST(NT, C2), BINOP(NT, OP), INSTR_1*)
 = { VAL* | (Z ; (CONST(NT, C1) CONST(NT, C2) BINOP(NT, OP))) | INSTR_1* } .
crl [heat-1d] : Step(Z ; (VALS+ (DINSTR INSTRS))) => Step(Z ; INSTR*) ~> hole(VAL*, INSTR_1*)
 if { VAL* | (Z ; INSTR*) | INSTR_1* } := identifyFocus(Z, VALS+, DINSTR, INSTRS) /\ … .

--- 분할이 여럿: 1 TRAP NOP는 {nil|1 TRAP|NOP}, {1|TRAP NOP|nil}, {nil|1 TRAP NOP|nil} 이 가능
rl  identifyFocus(Z, VALS-1 VAL*, TRAP, INSTR* INSTRS-1) => { … } .       --- 기존 rl 유지
crl [heat-1n] : Step(Z ; (VALS+ (MINSTR INSTRS))) => …
 if identifyFocus(Z, VALS+, MINSTR, INSTRS) => { … } /\ … .
```
`DINSTR`와 `MINSTR`의 sort는 서로소여야 한다. `=>` heating의 변수를 넓은 `PINSTR`로 두면 결정적 명령도 두 번 시도되어 더 느려진다.

### 2.4 결정성 판정 (이 단계의 핵심)
명령 이름이 아니라 `Hintd.focus_pattern`에서 판정한다. 패턴의 parts는 `값들 · 첫 비값 원소(head) · 나머지`다.

**(a) 한 패턴의 분할이 유일한가.** 양 끝에 길이가 정해지지 않은 리스트가 없어야 한다.
- 원소 하나짜리 part와 길이가 상수인 리스트는 괜찮다.
- `val^n`(`ListN`)은 `n`이 **입력의 나머지로부터 정해질 때만** 괜찮다. "정해진 변수" 집합을 다음처럼 고정점까지 키운다.
  - 시작: configuration의 sequence 외 성분의 변수, head 안의 변수, 이미 분할이 고정된 원소의 변수.
  - 선택된 premise(`selected_premises`)가 `e1 = e2`이고 한쪽의 자유 변수가 모두 정해졌으며 반대쪽이 구조 패턴이면 그 패턴의 변수도 정해진다. 리스트 패턴 `x^n`을 정해진 리스트와 맞추면 `x*`와 `n`이 정해진다. `e1 ++ e2`처럼 리스트 변수가 둘 이상 이어진 패턴은 정하지 못한다.
  - relation premise는 `hint(maude_compute)`로 함수임이 선언된 것만 입력→출력 방향으로 쓴다.
  - `identifyFocus`가 **실제로 검사하는 premise**만 쓴다. 선택되지 않은 premise로 유일성을 주장하면 안 된다.
- 길이가 정해지지 않은 `val*`가 앞에 있거나 `instr*`가 뒤에 있으면 "여럿"이다.
- 판단할 수 없으면 "여럿"으로 둔다. 느릴 뿐 틀리지 않는다.

**(b) 같은 head를 가진 패턴끼리 결과가 같은가.** 같은 생성자의 패턴 두 개마다, head 쪽에서부터 값을 맞춰 생성자 충돌로 동시에 매치될 수 없거나, 매치될 때 앞부분 길이가 같음을 구문으로 확인한다. 확인하지 못하면 그 생성자는 "여럿"이다.

현재 spec에서 양 끝에 리스트 변수가 있는 패턴을 직접 조사한 결과(`identifyFocus` 규칙 3.0: 148개, 2.0: 80개, 1.0: 39개):
| version | 리스트 변수가 있지만 길이가 정해지는 head | 여럿인 head |
|---|---|---|
| 3.0 | `BLOCK`, `LOOP`, `TRY_TABLE`, `CALL_REF`, `THROW`, `STRUCT.NEW`, `ARRAY.NEW_FIXED` | `TRAP`, `THROW_REF` |
| 2.0 | `BLOCK`, `LOOP`, `CALL_ADDR` | `TRAP` |
| 1.0 | `CALL_ADDR` | `TRAP` |

이 표는 분석 결과를 확인하는 용도다. **translator에 이 이름들을 넣지 않는다.** (b)는 이 조사에서 쌍마다 확인하지 않았다.

### 2.5 수정할 코드
1. `translator/hintd.ml`: `focus_pattern` 옆에 판정 함수를 두고 `scan_contexts`(1614)에서 head 생성자별 결과를 계산한다.
2. sort: 지금 생성자의 결과 sort는 `Hintd.constructor_sort`(760)가 `<C>Proper` 또는 `<C>Result`로 정한다. `Det`/`Multi`는 이와 독립인 구분이다. `<E>Det`, `<E>Multi` < `<E>NonValue`를 만들고, `<C>Proper`나 `<C>Result` 안에 "여럿"인 생성자가 있을 때만 그 sort를 `…Det`, `…Multi`로 나눈다. 3.0에서는 `InstrResult`만 나뉜다. `Multi`를 항상 `Result`의 하위로 두는 프로토타입의 방식은 일반적이지 않다.
3. `constructor_sort`는 `typd.ml`(184)과 `heatcool.ml`의 `part_sort`(260)에서 쓰인다. 판정에는 `contexts`가 필요하므로 `Prescan`에 `constructor_sort index mixop`을 두고 두 곳을 함께 바꾼다. 리스트 sort(`typd.ml`의 `Lists.proper_list`)는 상위 sort를 쓰므로 그대로여야 한다. preregularity 경고가 나오면 여기가 원인일 가능성이 크다.
4. `translator/heatcool.ml`: `translate_pattern`(573)이 head의 판정에 따라 `Eq`/`Ceq` 또는 `rule`을 낸다. `focus_condition`(358), `group_parts`(796), `context_transitions`(907), `heat_rules`(729)가 `Det`/`Multi` heating을 따로 만든다. `substitution_partition`, `partial_eval "i"`는 양쪽에 똑같이 적용한다.
5. `k_heatcool_proper` 없이 `k_heatcool`만 쓴 context는 head로 나눌 수 없으므로 전부 기존 `rl`을 쓴다.
6. `rew`에 `=>` 조건이 있는 focus 규칙은 `eq`로 만들지 않는다(현재도 `Unsupported` 검사가 있다).

새 hint는 넣지 않는다. IL에서 판정할 수 있고 의미에 영향이 없다.

### 2.6 일반 적용 조건
첫 비값 원소가 redex 안에 있어야 한다(`split_at_nonvalue`가 패턴마다 검사). 그 밖에는 조건이 없다. 판정에 실패하면 `rl`로 남으므로 모든 지원 spec에서 옳다.

### 2.7 의미 보존 증명 방향
- **분할 유일성 정리**: 판정이 "결정적"이면 모든 ground `(Z, VALS, P, INSTRS)`에 대해 `identifyFocus`의 결과가 최대 하나다. 2.4의 "정해진 변수" 폐포에 대한 귀납.
- 따라서 해당 `eq`들은 합류한다. 오른쪽은 생성자 항이라 종료한다.
- `P`가 `Det`이면 `identifyFocus(…) => F`와 `F := identifyFocus(…)`의 해가 같다. `Det ∩ Multi = ∅`, `Det ∪ Multi = NonValue`이므로 heating 전체의 해 집합이 같고, 전이 관계는 ①과 정확히 같다.

### 2.8 검사와 완료 조건
1. non-wasm 예제를 추가한다: (i) 고정 길이, (ii) 길이가 premise로 정해짐, (iii) 같은 모양이지만 그 premise를 `hint(identifyFocus)`로 선택하지 않음 → `rl`, (iv) `TRAP`형 → 모든 후속 상태, (v) Proper이면서 "여럿"인 명령, (vi) 같은 head의 두 규칙이 서로 다른 길이 → `rl`.
2. 세 version의 판정 결과를 2.4 표와 비교한다. 다르면 이유를 설명할 수 있어야 한다.
3. `trap`, `exn`, `uncaught`, `mix`, `grow`의 그래프가 ①과 같음. 특히 `search`의 모든 해. 프로토타입 STK+FEQ는 통과했다.
4. 공식 suite, load 검사, 측정. 예상은 rew 약 2.3초, search 약 4.2초.

### 2.9 주의사항
- `fib` 결과만 맞는 것은 증거가 되지 않는다. `TRAP`, 예외, `memory.grow`를 포함한 그래프를 비교한다.
- `val^n CALL_REF`의 길이 조건을 잃으면 잘못된 `n`까지 매치되어 비합류가 된다.
- `eq` 안의 `Expand` 같은 조건은 실패해도 비용이 든다. 조건 순서는 `schedule_rule_conditions`를 따르고 수동으로 바꾸지 않는다.

---

## 3. ③ Partial Evaluation

### 3.1 문제
규칙 하나를 적용할 때마다 번역 시점에 이미 알 수 있는 과정을 반복한다. `NOP`은 항상 `Step/ctxt-instrs` heat → `Step/pure` heat → `Step_pure/nop` → cool → cool이다. 그리고 driver의 `=>` 조건이 매 step 탐색을 만든다. 같은 규칙에서 이 조건 하나만 남긴 실험은 0.52초가 2.56초가 되었다(`FFOC` 대 `FCOND`).

### 3.2 방법과 근거
정적 입력은 SpecTec 규칙, 동적 입력은 실행 중인 configuration이다. 문맥·다리·driver를 각 규칙에 **펼쳐서(unfolding)** 중간 요청이 없는 규칙을 만든다. Jones 외의 transition compression에 해당한다. 교수님이 말씀하신 "ADD 규칙에 문맥이 붙은 모양"이 결과다.

현재의 `hint(partial_eval "i")`는 θ₃ heating 규칙 하나를 지우는 작은 PE다(techrep 4.3의 Lemma). 이 단계는 그 확장이며, 기존 hint의 의미는 바꾸지 않는다.

### 3.3 변환과 예시
기본 연산은 하나다. **`unfold outer inner`**: `outer`가 실행 premise `P ~> Q`를 가지고 `inner`가 `L ~> R if D`일 때, 변수를 서로 다르게 바꾸고 `σ = unify(P, L)`을 구해
`outer.left σ ~> outer.right σ[Q := R]  if (outer의 나머지 조건) ∧ D`를 만든다. 조건은 source의 premise 자리를 지켜 끼워 넣는다.

`NOP`:
```
Step_pure/nop          :  NOP ~> eps
∘ Step/pure            :  z; NOP ~> z; eps
∘ Step/ctxt-instrs     :  z; val* NOP instr_1* ~> z; val* instr_1*
```
생성 결과 (①의 상태 표현 그대로):
```maude
rl  [nop] : < Z ; (VALS0 NOP REST0) | HS > => < Z ; (VALS0 REST0) | HS > .
crl [add] : < Z ; (VALS0 CONST(NT, C1) CONST(NT, C2) BINOP(NT, OP) REST0) | HS >
         => < Z ; (VALS0 CONST(NT, C) REST0) | HS >  if … .
```
- **`ctxt-instrs`의 조건 `val* ≠ eps ∨ instr_1* ≠ eps`**: `val* = instr_1* = eps`인 경우는 규칙을 직접 적용한 경우와 같은 전이다. 그래서 "직접 적용"과 "문맥 적용"을 합치면 조건이 사라진다. 조건이 정확히 "남는 모든 slot 중 하나가 비어 있지 않음"일 때만 합친다. 아니면 두 규칙을 따로 낸다.
- **`ctxt-instrs`의 반복 적용**: `(l, r)` 안의 `(l', r')`은 `(l l', r' r)` 한 번과 같으므로 한 번만 펼친다.

block(`LABEL_`, `HANDLER_`, `FRAME_`) 들어가기는 source step이 아니므로 등식이다:
```maude
eq [label-open] : < Z ; (VALS0 (LABEL- N { INSTR_0* } PROPERS) REST0) | HS >
 = < Z ; PROPERS | hole-label(INSTR_0*, N) hole-instrs(VALS0, REST0) HS > .
--- cooling은 block 홀과 그 아래 sequence 홀을 함께 소비한다
eq [label-cool] : < Z' ; NPINSTR'* | hole-label(INSTR_0*, N) hole-instrs(VALS0, REST0) HS >
 = < Z' ; (VALS0 (LABEL- N { INSTR_0* } NPINSTR'*) REST0) | HS > .
```
`PROPERS`의 sort는 `ProperInstrList`, `NPINSTR'*`는 `NonProperInstrList`라 두 식이 되풀이되지 않는다. **이 단계의 모든 block 홀은 sequence 홀과 짝으로 push한다**(빈 문맥이면 `hole-instrs(nil, nil)`). 그래야 한 상태의 정규형이 하나다.

driver의 step 규칙은 없어지고 `rl`이 `KState`에서 바로 적용된다. 따라서 `exec : KState -> RunState [ctor]`에는 `frozen`이 없어야 한다.

### 3.4 구현 순서
**③-a 다리 펼치기 (`Step/pure`, `Step/read`).** 이름이 아니라 `focus_pattern.bridges`로 찾는다. 이것만으로는 이득이 없다(`STK+FEQ+BR` 2.36/4.73초). 중간 확인 지점이다.
**③-b 문맥과 driver 펼치기.** `focus_pattern`마다 잔여 규칙 하나. 프로토타입은 3.0에서 211개다.
**③-c 결과형 머리를 가진 block.** `LABEL_ {} (1 TRAP NOP)`에서는 안쪽의 `trap-instrs`도 source step이다. 프로토타입은 이 경우에만 `Step(...) =>` 조건 규칙 3개(`ctxt-label/handler/frame-result`)를 남겼다. block 문맥마다 **head가 결과형인 규칙**만 한 단계 더 `unfold`하면 없앨 수 있을 것으로 본다. **아직 확인하지 않았다.** 안 되면 조건 규칙을 남기고 그 사실을 기록한다.

수정할 코드:
1. 새 파일 `translator/unfold.ml`: `unfold`와 잔여 규칙 생성만 둔다. `heatcool.ml`은 이미 1,296줄이다.
2. 재사용: `unify`(57), `rename_apart`(69), `lowered_rule`(145), `pattern_call`(394), `split_config`(206), `split_at_nonvalue`(286). `lift_bridge`(405)는 **왼쪽만** 합성하고 결과를 버린다. 결과와 전체 조건까지 합성하는 `unfold`로 일반화하고 `lift_bridge`가 그것을 쓰게 한다.
3. 안쪽 규칙의 오른쪽이 configuration 모양이 아니라 변수이면(프로토타입의 `RESULT-3`) `Z'' ; INSTR''* := RESULT` 조건을 추가한다.
4. `translate_relation`(1272)에서 hint가 있을 때만 잔여 규칙을 추가한다.
5. 원래 `Step`, `Step-pure`, `Step-read` 요청 규칙은 **남긴다**. `Steps/trans`, `Eval_expr`처럼 `Step`을 premise로 쓰는 규칙이 필요로 한다. `< C | none > => S`를 premise 조건으로 쓰면 안 된다. Maude의 `=>` 조건은 0번 이상의 rewrite라 source step 하나가 아니다.
6. driver: `run-runtime.maude`, `modelcheck-runtime.maude`, `emit.ml`은 `[step]` 규칙을 없앤다. **WAST driver는 조건부 한 step을 유지한다.** `rew`의 규칙 선택에 맡기면 `memory.grow` 성공/실패 중 무엇이 선택될지 바뀔 수 있다. 잔여 규칙의 왼쪽을 `step(KState)`로 감싼 요청형을 쓰는 프로토타입 `FCOND`(`perf/mkwast.py`)를 참고한다. `wasm2maude/wast-runtime-vector.maude`의 `TABLE.GROW` override도 함께 옮겨야 한다. 프로토타입은 여기서 한 번 틀렸다.

선택 방법: ③은 번역 방식을 바꾸므로 명시적 hint로 켠다. 권장은 sequence context 규칙에 붙이는 새 hint 하나다(가칭 `hint(k_unfold)`). **이름과 도입은 구현 전에 사용자가 정한다.** hint가 없으면 ②의 출력과 byte 단위로 같아야 한다.

### 3.5 일반 적용 조건 (번역 시 검사, 실패하면 진단)
| 조건 | 이유 |
|---|---|
| G1. context에 `k_heatcool_proper`와 `k_proper`가 있다 | 첫 비값 원소로 문맥을 정함 |
| G2. 패턴이 `값들 · head · 나머지`로 나뉜다(`split_at_nonvalue`) | 잔여 규칙의 왼쪽을 만듦 |
| G3. context 규칙의 다른 조건이 없거나 "slot 하나 이상이 비지 않음"이다 | 조건 흡수. 아니면 두 규칙으로 |
| G4. 다리와 문맥에 순환이 없고 `unify`가 하나의 일반해를 준다 | 유한한 펼치기. 합성할 두 패턴 안에 이웃한 리스트 변수가 있어 해가 여럿이면 진단. 문맥의 hole 변수 하나에 redex 전체를 넣는 경우는 해가 하나다 |
| G5. **block 안을 매치하는 다른 규칙의 안쪽 패턴이 Proper일 수 없다** | `open`이 등식이므로, 그런 규칙이 있으면 전이를 잃는다 |
| G6. block 홀이 `opens_block`을 만족한다 | ①과 같음 |
| G7. block 규칙에 실행 premise보다 앞선 조건이 있으면 `open`을 `ceq`로 만든다 | 조건 보존 |

G5는 `focus_pattern`마다 해당 block 인자의 패턴을 `split_at_nonvalue`로 나눠, 값뿐이거나 head의 sort가 `<E>Result` 이하임을 확인한다. 맨 리스트 변수(`BOX instr*`)이면 실패다. Wasm 3.0에서는 해당 규칙 24개가 모두 값 또는 결과형이었다. 1.0/2.0은 확인하지 않았다. ①에서는 hint의 가정으로 두어도 되지만, ③에서는 반드시 검사한다.

### 3.6 의미 보존 증명 방향
정리: `⟦·⟧`에 대해 잔여 시스템의 `rl` 하나 = source `Step` 하나(양방향). 따라서 ①의 시스템과 strong bisimilar.
- **건전성**: `unfold`의 정의에서 바로 나온다. 잔여 규칙의 적용마다 source 유도 트리를 되살린다.
- **완전성**: source `Step` 유도의 높이에 대한 귀납. 유도는 (기본 규칙) → (다리 0개 이상) → (sequence/block 문맥들) 모양이다. 연속한 sequence 문맥은 하나로 합쳐지고, block 문맥은 `open`이 만든 스택과 대응한다. 기본 규칙마다 잔여 규칙이 있음을 생성 함수의 경우 나누기로 보인다.
- **등식과 규칙의 coherence**: `open`/`cool`이 적용되는 항에서는 다른 `rl`이 적용되지 않거나, 정규화한 뒤에도 같은 전이가 있다. G5가 여기에 쓰인다.
- `TRAP`·`THROW_REF`의 여러 분할은 `rl` 왼쪽의 리스트 매치로 남는다.
- Alpuente 외의 정리로 완전성을 대신하지 않는다(0.6).

### 3.7 검사와 완료 조건
1. non-wasm 예제: 다리 0/1/2개, 상태를 바꾸는 규칙, 조건이 있는 block(G7), G5 위반 → 진단, context 조건이 다른 모양(G3), `Steps`형 premise가 함께 있는 relation, `grow`형 두 후속 상태.
2. 그래프가 B0와 같음: 다섯 프로그램과 fib(15). `FAU`는 다섯 프로그램만 검사했다.
3. source step 수 비교. fib(20)에서 B0와 FFOC 모두 251,743이었다(`perf/log/recheck-*.txt`).
4. 남은 `=>` 조건의 수와 규칙 이름을 보고한다.
5. suite 1.0/2.0/3.0. 프로토타입은 3.0만 돌렸다: 60초 제한 260개 중 B0 250 PASS/10 TIMEOUT, `FCOND` 250 PASS/9 TIMEOUT/1 오류. 오류는 driver 버그이고 고친 뒤 그 파일은 PASS했지만 **전체는 다시 돌리지 않았다**.
6. 측정. 예상은 rew 약 1.9초, search 약 5.3초.

### 3.8 주의사항
- **`FAU`의 search는 ②보다 느리다.** 스택 안의 리스트 매치 비용과 탐색 시 GC가 원인 후보이지만 확정하지 않았다. ③만으로 search가 빨라진다고 쓰지 않는다. 측정 뒤 `show profile`과 `perf/gc.sh`로 확인한다.
- 결과형 head에서 cool과 다른 식이 겹치면 실행이 중간에 멈춘다. 첫 프로토타입이 그랬고 fib만으로는 드러나지 않았다.
- 규칙 수와 조건 중복이 늘어난다. 생성물 크기와 load 시간을 기록한다.
- premise 순서를 바꿔 실패를 줄이는 최적화와 `Expand [memo]`(FFOC rew 543→417 ms)는 이 단계에 넣지 않는다.

---

## 4. ③-F `foc` 상태 표현 변경 (PE 아님, 별도 승인 필요)

### 4.1 PE와의 차이
| | ③ PE | ③-F `foc` |
|---|---|---|
| 바꾸는 것 | 규칙(중간 과정을 펼침) | **상태의 모양**(분할 결과를 저장) |
| 성격 | unfolding | refocusing / 추상 기계식 표현 |
| 문헌 | Jones 외 4장 | Danvy–Nielsen |
| 미팅에서 논의 | 있음 | **없음** |
| 속도(누적) | 1.89 / 5.29초 | 0.52 / 2.68초 |

논문에서 0.52초를 "partial evaluation의 결과"라고 쓰면 안 된다.

### 4.2 문제와 변환
③의 규칙은 `VALS0 redex REST0`를 매번 리스트 매치로 찾는다. 첫 비값 명령을 찾는 일을 등식 하나로 미리 하고 결과를 상태에 둔다.
```maude
sort FocusCtx .
op ctx : InstrList HoleStack SpectecTerminal -> FocusCtx [ctor] .     --- 나머지, 홀 스택, Z
op foc : ValList InstrNonValue FocusCtx -> KState [ctor] .

eq [focus-split]        : < Z ; (VALS (PROPER INSTRS)) | HS >   = foc(VALS, PROPER, ctx(INSTRS, HS, Z)) .
eq [focus-split-result] : < Z ; (VALS (RINSTR INSTRS)) | nil > = foc(VALS, RINSTR, ctx(INSTRS, nil, Z)) .

rl [nop] : foc(VALS0, NOP, ctx(REST0, HS, Z)) => < Z ; (VALS0 REST0) | HS > .
eq [label-open] : foc(VALS0, LABEL- N { INSTR_0* } PROPERS, ctx(REST0, HS, Z))
 = < Z ; PROPERS | hole-label(INSTR_0*, N) hole-instrs(VALS0, REST0) HS > .
```
예: `< Z ; 1 2 ADD NOP | HS >`는 `foc(1 2, ADD, ctx(NOP, HS, Z))`로 정규화되고 ADD 규칙은 두 번째 인자의 생성자로 바로 선택된다.

**세 경우가 서로소여야 한다**: head가 Proper → `foc`; 결과형이고 스택이 `nil` → `foc`; NonProper이고 홀이 있음 → cool. 결과형 head에 스택 조건 없이 split 식을 내면 cool과 겹쳐 비합류가 된다. 이것이 첫 프로토타입의 버그였다.

### 4.3 구현
③이 끝나고 승인을 받은 뒤 진행한다. ③의 잔여 규칙 생성 함수에서 `(values, head, rest)`를 이미 알고 있으므로 왼쪽을 만드는 마지막 부분만 다르게 낸다. 규칙 합성 코드를 복제하지 않는다. 선택 hint는 ③과 분리한다. 관찰 함수에 다음을 추가한다.
```maude
eq close(foc(VALS, PINSTR, ctx(INSTRS, HS, Z))) = close(< Z ; (VALS (PINSTR INSTRS)) | HS >) .   --- 그대로 쓰면 안 됨
```
오른쪽이 다시 `foc`로 정규화되어 **순환한다**. `closeH(Z ; (VALS (PINSTR INSTRS)), HS)`처럼 configuration과 스택을 따로 받는 보조 연산으로 닫는다(`perf/mkv.py`의 `closeS`, `perf/sem/cmp.py`의 `closeH`).

### 4.4 조건, 증명, 검사
- 조건: G1–G7에 더해 모든 실행 가능한 configuration이 위 세 경우 중 하나이거나 값뿐이다.
- 증명: ③의 정리에 "정규화 식은 `⟦·⟧`를 보존하고 합류·종료한다"를 더한다. 유일 분해는 값 접두사의 길이가 하나로 정해진다는 사실에서 나온다.
- 검사: 다섯 프로그램과 fib(15)의 그래프가 B0와 같아야 한다(프로토타입 `FFOC`는 둘 다 통과). suite 전체, 1.0/2.0, LTL은 새로 해야 한다.
- 최종 상태의 모양이 바뀐다. 잡히지 않은 trap은 `foc(nil, TRAP, ctx(nil, nil, Z))`다. WAST driver의 완료 패턴과 모든 명제를 `close`를 거쳐 쓰도록 바꾼다.

교수님께 여쭐 것: "PE 뒤에 첫 명령을 상태에 저장하는 표현까지 baseline 번역의 일부로 둘지, 별도 최적화로 둘지."

---

## 5. 진행 방식

| 순서 | 작업 | 다음으로 넘어가는 조건 |
|---|---|---|
| 0, 1 | 0.5 결함 수정, ① | **완료** (1.5, 1.6) |
| 2 | ② | 2.8 전부 |
| 3 | ③-a → ③-b → ③-c | 3.7 전부. hint 이름은 시작 전에 확정 |
| 4 | 여기서 멈추고 보고 | ③-F는 승인 후 |

- 한 번에 한 단계만 구현하고 측정한다. 여러 단계를 섞으면 효과와 버그의 원인을 나눌 수 없다.
- 의미 변경이 큰 ②의 판정 함수와 ③의 `unfold`는 구현 뒤 독립 검토를 한 번 받는다.
- 단계마다 기록: revision과 diff, Maude 버전, 명령, 입력, 시간 제한, PASS/TIMEOUT/Unsupported 수, 로그 경로.
- 긴 실행에는 제한을 건다. step별 원시 출력을 파일로 쓰지 않는다(과거에 디스크 746 GB를 채운 적이 있다).
- 이 계획의 범위 밖: invisible transition, partial order reduction, 분산 객체 모델, `Expand [memo]`, 정적 분석기.

## 6. 확인한 것과 확인하지 않은 것
- **확인함**: 위 속도표, 다섯 프로그램에서 STK·STK+FEQ·STK+FEQ+BR·FAU·FFOC의 그래프 일치, fib(15)의 FFOC 그래프 일치, 0.5의 결함, ① 구현의 검사(1.5)와 측정(1.6), 2.4의 리스트 변수 조사.
- **확인하지 않음**: ②·③ translator 구현, ①의 공식 suite 전체와 증명, Wasm 1.0/2.0에서의 모든 변형, FAU의 suite, LTL, 2.4 (b)의 쌍별 검사, ③-c, 모든 증명, Wasm이 아닌 실제 언어에서의 적용.
