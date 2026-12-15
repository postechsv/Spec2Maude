# Partial Evaluation Plan

완료:
1. step-ctxt-instrs-heat-3 제거
2. identifyFocus: 결정적인 경우는 eq로, 비결정적인 경우는 rl로 나누기

TODO:
3. Step/pure, Step/read: heat/cool을 거치지 않게 하기(bridge heat 없애기)
   - 2번에서 바뀐 identifyFocus가 Step_pure/Step_read 요청을 바로 돌려주게 해서 없앰
4. block heat(label/frame/handler): 
   - 진입할 때 하는 identifyFocusContext 검사를 narrowing/variant로 미리 계산
   - 효과가 제일 작아서 마지막에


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


--- 

- 참고:
   ```
   2026년 12월 11일 개인 미팅 녹음 전사

   시각은 녹음 시작 기준입니다. 한국어 발화의 흐름을 유지하면서 SpecTec·Maude 용어와 코드 표기를 발표 자료에 맞춰 교정했습니다. 자동 전사와 대조 결과에서 문구가 불분명한 곳은 대괄호로 표시했습니다. 화자 이름은 판별 근거가 부족해 생략했습니다.

   찾아보기
   00:00:00  정적 분석과 hint 자동 생성
   00:12:18  Step/ctxt-instrs와 substitution partition
   00:48:11  빠진 θ₃와 도달 가능성
   00:54:14  heating/cooling 재적용 비용
   01:02:42  cooling과 KResult sort
   01:05:19  identifyFocus와 proper / non-proper instruction list
   01:16:43  baseline 프로파일링과 condition failure
   01:25:24  Technique B와 Step-pure의 partial evaluation
   01:35:08  P4-SpecTec와 실행 의미론
   01:51:35  identifyFocus의 determinism과 sort 분리
   02:04:03  model checking 대상, CRDT와 벤치마크
   02:09:05  Wasm 분산 시스템의 object wrapper
   02:16:10  invisible transition reduction과 coherence
   02:17:40  전체 논문의 기여와 적용 범위
   02:23:20  논문 가제와 제출 일정 논의


   [00:00:00] 정적 분석과 hint 자동 생성

   [00:00:00] 사실 개발이 아니라 연구 쪽에서 먹히고, 논문 같은 거 쓸 때도 좋고, 모든 점에서 [일부 불확실] 낫기 때문에.
   [00:00:12] 그래서 그쪽으로, 우리가 discussion 많이 하면서, 좀 쉬운 길은 그냥 low-level optimization을 하면 어떻게든 간에.
   [00:00:22] 뭔가 그렇게 하는 데에는 남는 게 없거든요.
   [00:00:31] 그런 방향으로 아마 좀 얘기해 보면 될 것 같아요.
   [00:00:34] 네 알겠습니다.
   [00:00:35] 그리고 이제 아무리 그렇다 하더라도 마법처럼 [동사 불확실] 하는 건 아니니까.
   [00:00:43] 저희 원칙을 얘기하는 거예요.
   [00:00:45] 그래서 뭔가 할 때는 추가적인 정보가 필요하다.
   [00:00:48] 저희 현재 세팅은 추가적인 정보는 별도의 연구를 통해서
   [00:00:52] 별도의 분석기가 주는 거로 세팅이 된 거죠.
   [00:00:57] 네.
   [00:00:58] 그래서 현재 세팅은
   [00:01:00] general framework이 있고
   [00:01:02] 그 다음에 그 general framework 위에서
   [00:01:05] 그 variation을 줄 수 있는 방법들이 있고, 그 variation을 줄 수 있는 방법들에 추가적인 정보가 필요할 수가 있는데.
   [00:01:16] 걔네들은 일단은 별도의 컴포넌트가 주는 거고
   [00:01:20] 그래서 그 별도의 component한테 정보를 받는 현재의 interface는 일단 annotation이고요. 그죠? 네, hint고.
   [00:01:28] 그다음에 그렇게 줘야 되는 hint를 최대한 나중에 자동으로 생성할 필요가 있거든요.
   [00:01:37] 그 파트는 이제 약간 별도로 진행이 돼야 되는 파트죠
   [00:01:44] 그리고 참고로 이제 나중에 논문 같은 것을 제출한다 하면 그 파트가 연구가 되어야 되겠네요.
   [00:01:57] 우리가 annotation을 통해 얘기했는데 그런 annotation이 굉장히 많을 거란 말이에요.
   [00:02:03] 네. 그런 annotation들을 자동으로 파악하는 이런 것들?
   [00:02:07] 그 혹시 근데 제가 이제...
   [00:02:10] 한 가지 더 얘기하면 이 Wasm, [연구실·행사명 불확실] 실제로 가보고 했었지만, 거기서 top-tier conference라고 하는 논문들이 몇 가지 있잖아요.
   [00:02:26] 이런 뭐지?
   [00:02:28] SpecTec 관련된 논문이 있었던 것 같고
   [00:02:32] 근데 그거 보면 다 이제 아까 제가 얘기했던
   [00:02:35] 이 annotation으로 자동으로 생성하여야 하는 그런 게 필요하다고 얘기한 거 있죠?
   [00:02:41] 그런 거를 한 다음에 그런 식의 약간 분석을 해서
   [00:02:44] 어떠한 정보를 얻은 다음에 그걸로 테스팅을 하던
   [00:02:48] 뭐 다 그렇게 한 거거든요. 가만히 다 보시면.
   [00:02:54] 그러니까 이것 자체가 애초에 이제 약간 좀 검증된 방향일 수도 있는 거죠.
   [00:02:59] 검증된 방향이라는 게 여기서 모자 집계로 얘기하는 게 아니라
   [00:03:03] SpecTec이나 mechanized spec, 유수아 교수님의 재산 쪽 연구실에서 성공적인 어떤
   [00:03:13] 그러한 것도 있는 거기 때문에. 하여튼 정리해보면 이 말씀입니다.
   [00:03:18] 아 네. 그 하나 말씀 드릴게요.
   [00:03:20] general framework 기준, 그 다음에 general framework 위에서
   [00:03:27] 이런 문제점을 해결하는 Variations들이 있는데
   [00:03:30] Variations들은 일단은 독립적으로 다른 컴포넌트가 annotation로 전골을 주는 거고
   [00:03:37] 3번째로 annotation을 자동으로 파악해서 분석하는 연구는
   [00:03:44] 모드 관련 연구는 아니긴 하지만 하여튼 별도로 진행되어야
   [00:03:48] 별도로 진행되어서 하나의 연구로 합쳐져야 된다고 되었습니다.
   [00:03:52] 세 가지가 있다고 생각하시면 될 것 같습니다.
   [00:03:55] 초창기는 아니고 작년? 작년도 아닌가? 여름 이전까지는 1번에 포커스를 맞추고 있었던 거고요. 대부분.
   [00:04:07] 오히려 low-level optimization은 피했으면 했던 거고, 지금은 학생이 2번 쪽에 focus를 맞추고 있는 거죠. 한번 정리해 봤고요, 학생이 얘기하는 거.
   [00:04:19] 말씀하신 정적 분석을 실제 책에 나오는 정적 분석 기법으로 해야 하나요?
   [00:04:28] 아니요 아니요. 정적 분석이라는 건
   [00:04:31] 참고로 [학회명 불확실]에 나오는 정적 분석은 pattern matching이에요.
   [00:04:37] KL에서 그 뭐지?
   [00:04:39] 이론적으로 했던 정적 분석은 아무 상관없어요.
   [00:04:43] 정적 분석이라는 용어가 굉장히 광범위하거든요.
   [00:04:48] 그래서 약간 좀 이론적으로 하는 abstract interpretation을 요약해서
   [00:04:54] type checking 관련된 쪽도 있지만
   [00:04:56] 그냥 코드 이런 거 혹시 본 적 있어요?
   [00:05:03] 기억이 안 나요. 자바 프로그램에서 버그 파인더인가?
   [00:05:07] 하여튼 뭐 이런 식의 정적 분석기 한 다음에 붙어있는 거
   [00:05:13] 걔에 대해서 pattern matching해서 그냥 찍어주는 맨들도 있거든요?
   [00:05:17] 네
   [00:05:19] 흔하게 하는 오류 패턴들을 저장해 놓고 찍어주는 것도
   [00:05:24] 걔는 soundness 아무 상관없고요
   [00:05:28] 되게 방법이 한 거고
   [00:05:30] 그 다음에 단순하게 코드 스트럭쳐 분석해서 찍어내는 것도
   [00:05:36] 걔를 사운드하게 이론적으로 하면
   [00:05:41] data-flow analysis이라든지, control-flow analysis이라든지 이런 테크닉으로 되는 거지만
   [00:05:48] 그냥
   [00:05:51] 그런 사운드 컴퓨터에서 신경할 수 없기도 많거든요.
   [00:05:55] 물론 이런저런 데이트를 한게 맞긴 하겠지만, 그래서 학생이 방금 말하는게 어떤걸 말하는지 저는 개인은 잘 모르겠는데 만약에 textbook에 보통 있는 뭐 abstract interpretation 관련된 거라든지 뭐 이런걸 얘기하는거라면 그건 아니죠.
   [00:06:11] 아 이게 제가 이걸 왜 말씀드렸냐면 제가 일단 정적 분석기를 좀 대략적으로는 만들어 놓긴 했습니다.
   [00:06:19] 스펙을 보고
   [00:06:22] pattern matching 같은
   [00:06:24] 그런 걸로 해서 하게끔
   [00:06:26] 알고리즘 간략하게 짜서 했는데
   [00:06:28] 제가 이거를 말씀드린 게
   [00:06:30] 제가 일단 정적 분석하려고
   [00:06:33] Rice's theorem 이런 걸 공부하고 있었거든요
   [00:06:35] 근데 송병호 학생이
   [00:06:37] 그걸 왜 하고 있냐 해서
   [00:06:38] 이런 거 하려고 한다 얘기하니까
   [00:06:40] 교수님이 바라시는 게
   [00:06:43] 그런 것까지는 아닐 텐데
   [00:06:45] 한번 물어봐봐라 이래가지고
   [00:06:47] 제가 좀 여쭤봤습니다
   [00:06:49] 근데 Rice's theorem은 컴퓨테이션 뭐죠? 컴플렉스티 시어렘 아니에요?
   [00:06:57] 아 네 그냥 그게 정적 분석 책 1장이 나오더라고요
   [00:07:02] 그래가지고..
   [00:07:03] Rice's theorem은 워낙 많아가지고? 선생님이 말하는 Rice's theorem은 뭐죠?
   [00:07:06] 아 그..
   [00:07:09] 워낙 다양한 Rice's theorem이 있어가지고
   [00:07:13] 그그그..
   [00:07:14] 그..
   [00:07:17] 그..
   [00:07:19] halting problem 얘기인데
   [00:07:21] 네 그러니까요. 컴퓨터.. 컴퓨터.. 컴퓨터.. 컴퓨터.. 뭐죠?
   [00:07:25] 컴퓨터셜 시어랩 맞잖아요.
   [00:07:27] 네네.
   [00:07:28] 그.. 그건 정적 분석이
   [00:07:30] 틀리비안에서 안타 보여주는 게 아니라
   [00:07:32] 정적 분석이 큰 상관없는데
   [00:07:33] 아 네네네. 아 그렇군요.
   [00:07:36] 네.
   [00:07:37] 일단 그래서 어느 정도를 조금 해놓긴 했습니다.
   [00:07:40] 이번 주에 살짝.
   [00:07:42] 근데 그건 나중에 좀 얘기를 해보죠.
   [00:07:44] 지금은 뭐..
   [00:07:45] 오늘 주제는 아니고 그냥..
   [00:07:47] 그리고 Rice's theorem..
   [00:07:49] 학생이 그런 거 공부하는 건 좋아요, 참고로.
   [00:07:52] 공부하는 건 좋은데
   [00:07:54] 일단 Rice's theorem에는 그거와 상관없고요, 정적 분석하고.
   [00:07:58] 선배 학생이 얘기하는 거는
   [00:08:00] 정적 분석이라고 했는데 왜 컴퓨테이션 컴퓨터..
   [00:08:03] computation theory를 보고 있지?
   [00:08:06] 아니, 그건 아니고 이론적인 정적 분석 기법을 적용하는 것은 왜 그렇게 하려고 하냐고 이래서 그런 얘기를 했었습니다.
   [00:08:17] 근데 대부분의 이론적인 정적 분석은 imperative programming language 위에서 정의하는 거거든요.
   [00:08:26] 어떤 인지 아시겠어요?
   [00:08:30] 어떤 프로그램에 랭귀지가 있고, SpecTec 레벨이 아니라
   [00:08:34] Wasm 레벨이 있는 거죠.
   [00:08:37] 그래서 그 Wasm 같은, 아니면 시던, 하여튼 러스트던 간에
   [00:08:43] 그런 랭기식 위에서 뭐 imperative 든 펑셔널이든 간에 그 위에서 들어가는 걸 얘기하는 거기 때문에
   [00:08:50] 우리는 지금 SpecTec 자체에 대해서 하는 거잖아요. SpecTec에 왔으면
   [00:08:57] 그런 의미에서 학생이 만약에 이제 공부하더라도 쓸 수가 없긴 할 거예요.
   [00:09:03] 아 그렇군요.
   [00:09:05] 왜냐하면 학생이 만약에 공부를 한다면 그거는 말씀에 정적 분석 테크닉을 보는
   [00:09:12] 할 때 하는 거고 걔는 굳이 얘기하는데 말씀에서 어떤 테크닉을 어떻게 SpecTec으로 구열할지에 대한 게 가까운 거죠.
   [00:09:22] 학생이 만약에 공부를 한다면 그 공부한 내용은 어떠한 정적 분석 테크닉을 SpecTec으로 어떻게 정리하느냐 혹은 SpecTec으로 어떻게 구열하느냐에 가까울 테고요.
   [00:09:33] 제 의견이 필요한 것은 그게 아니라 스펙트가 어떤 정의를 분석해서
   [00:09:38] 그 정의를 약간 context-free grammar가...
   [00:09:42] 약간...
   [00:09:44] 뭔가...
   [00:09:47] 분석해서
   [00:09:50] 뭐...
   [00:09:51] propagation 분석을 한다든지 이런 식으로 해서 하는 거니까
   [00:09:55] 학생이 공부할 내용에 있는 테크닉을 쓰지는 않을 거죠. 그런 컨텍스트일 수도 있어요. 정적 분석은 맞는데, SpecTec 자체에 대한 정적 분석이고, 그리고 학생이 그런 정적 분석 책에서 볼 대부분의 내용들은 그것보다는 프로그래밍, NGD에 대한 정적 분석 테크닉이라는 거죠.
   [00:10:16] 아, 알겠습니다.
   [00:10:18] 뭐 어떤 의미인지 아시겠어요?
   [00:10:21] 네, 이해됐습니다. 교수님.
   [00:10:24] 일단은 어떤 annotation 관련된 정보가 필요한지도 한번 정리를 해야 되고
   [00:10:30] 그거를 좀 체계적으로 정리한 다음에
   [00:10:33] 그 다음에 스펙트에 일종의 일하이트 CMI 보다는 룰 트랜지션식 정의죠.
   [00:10:40] 룰 트랜지션 언어인데 이런 룰 트랜지션 언어에서
   [00:10:46] 정의해서 그런 분석을 정리하는 것을 포말라이즈를 하고
   [00:10:51] 그런 식으로 하면 되거든요.
   [00:10:53] 바꿔서 말하면 SpecTec, 그래서 유성훈 교수님 연구시가 발표한 논문 중에 있을지 모르겠는데
   [00:10:57] SpecTec 스펙을, 스펙에 formal definition이 있을 거고요.
   [00:11:02] 얘는 아마 syntax, signature나 function이나 rule로 정의가 됐을 것 같긴 한데.
   [00:11:09] 하여튼 SpecTec 자체의 formal definition이 존재할 테고
   [00:11:14] 그러면 그 SpecTec 자체의 formal definition을 가지고
   [00:11:18] 거기서 어떻게 한다 이럴 수 있도록 될 테고요.
   [00:11:21] 마치 모두 관련된 논문을 보셨으면 rewriting logic, rewrite theory 자체가
   [00:11:29] 그 시그니처하고 equation으로 해서 트리플이잖아요.
   [00:11:36] 그 다음에 거기서 어떤 테크닉, 예를 들어서 confluence를 증명한다고 얘기하거든요.
   [00:11:41] 그 다음 equation 시어리에서.
   [00:11:43] 그런 confluence를 증명하기 위해서는 예를 들어서 local confluence하고 termination를 증명하는 거고
   [00:11:48] local confluence을 하기 위한 sufficient condition은
   [00:11:52] 모든 룰 페어들의 critical pair를 분석한 다음에
   [00:11:55] critical pair를 분석한 다음에 그 critical pair가 [이후 표현 불확실]. 이런 이름도 있잖아요. 그래서 이런 거에 가까운 형태일 거라는 건데, 제 말은.
   [00:12:09] 그제 한다면.
   [00:12:11] 뭐 하죠.
   [00:12:13] 그럼 일단 오늘 얘기 시작해볼까요, 교수님?
   [00:12:17] 네.

   [00:12:18] Step/ctxt-instrs와 substitution partition

   [00:12:18] 일단 이거 Step/ctxt-instrs 방법론부터 말씀드리겠습니다.
   [00:12:22] 근데 여기에 대해서 제가 약간 좀 주의를 하고 싶은 게 있어요.
   [00:12:26] 왜냐하면 우리가 하는 방법론은 꼭 Step/ctxt-instrs rule에만 적용될 수 있는 게 아니라. 지금 얘기하는 것은 어떤 방법론이냐면.
   [00:12:38] 룰 컨디션이 있는 개를 시뮬레이트를 하는데 flatten 시키는 거죠.
   [00:12:46] 기본적으로 사실 그거는 [일부 불확실] 적용할 수 있는 technique이긴 해요. conditional rewrite rule을 unconditional로 바꾸는 technique이 있거든요, 참고로.
   [00:12:58] 내가 이걸 얘기한 적이 없었을 수도 있는데?
   [00:13:01] 오케이, 일단은 이런
   [00:13:04] Horn clause라든지, 그러니까 rewriting logic이 Horn clause니까
   [00:13:07] Horn logic이 일종이니까
   [00:13:09] 아니면 뭐
   [00:13:11] equational logic 커뮤니티나 아니면 rewriting logic 커뮤니티나 이런 데 보면
   [00:13:16] conditional 룰하고 unconditional 룰이 있는데
   [00:13:19] conditional이 훨씬 복습하다는 건 사람들이 다 이렇게 알고 있었고
   [00:13:23] 그래서 거기에 어떠한 라인 of work이 있는데, 연구 방향이 있는데
   [00:13:26] 그중에 연구 방향이 하나는
   [00:13:28] conditional한 COA를 unconditional식으로 바꾸는 라인 of work이 있어요.
   [00:13:35] 오케이.
   [00:13:36] 그 다음에
   [00:13:38] K도 일종의 그런 라인에
   [00:13:40] 오버랩이 된다고 생각해 볼 수가 있고
   [00:13:43] 왜냐하면
   [00:13:45] K 테크닉 자체가 inference rule에서
   [00:13:48] 이런 inference rule를 많이 보셨잖아요.
   [00:13:51] 현재 시점에서 책 같은 거 봤을 때
   [00:13:54] 이렇게 있어서 A, B, C, D가 있을 때 이런 거 있잖아요.
   [00:14:02] 그래서 operational semantics가 이렇게 적혀 있는 거잖아요.
   [00:14:05] 대부분.
   [00:14:06] 근데 이게 얘는 이제 기본적으로 A하고 B하고 C하고 D가 되면 E가 된다는 무조건 conditional인데.
   [00:14:17] conditional이잖아요. 왜냐하면 지금 제가 계획 이름을 적었지만 L에서 L'인 거는 A에서 B고 C에서 D고
   [00:14:28] E에서 D고 이런 식의 꼴이니까 무조건 conditional인데 K 테크닉은 기본적으로 얘를 flatten시킵니다.
   [00:14:35] unconditional을 가꾸는 테크닉으로도 생각할 수가 있거든요.
   [00:14:40] 정확히 K에서의 컴퓨테이션이라는 것.
   [00:14:45] 그래서 저희가 하는 것도 사실 개념적으로는 꼭 K를 좀 사용한 것이기 때문에
   [00:14:50] 있을 것은 잘 쓰일 이유가 없으니까요. 그렇죠?
   [00:14:53] conditional한 execution을 unconditional execution을 바꾸는 라인이에요.
   [00:14:59] 일단 그렇고요.
   [00:15:00] 그럼 왜 conditional한 건의 unconditional한 걸 바꿔야 되냐.
   [00:15:04] rewriting 기반 execution에서는 unconditional한 execution이 훨씬 더 빠르기도 하고 분석이 용이하거든요.
   [00:15:14] 네.
   [00:15:16] 그래서 지금 더까말하면 이 파트를 conditional한 unconditional execution으로 바꾸는 general한 프린시프로 정의하고 있다.
   [00:15:28] SpecTec의 conditional execution을
   [00:15:32] unconditional execution으로 바꾸는 것을 하고 있다.
   [00:15:35] 이렇게 이 방향으로 좀 보셔야 되고요.
   [00:15:39] 그걸 하기 위한 테크닉은 그냥 K에서 사용하는
   [00:15:43] heating/cooling 테크닉을 사용하는 거예요.
   [00:15:46] 일단 그렇습니다.
   [00:15:48] 그래서 컨텍스트라는 것을 너무 최적화를 시키면
   [00:15:54] 우리가 아까 얘기했던 원칙 중에서 하나를 깨뜨리게 된다.
   [00:15:58] 그거를 약간 염두해주시면 좋겠어요?
   [00:15:59] 아 네 염두하고 있습니다.
   [00:16:02] 물론 여기서 nil을 처리하는 건 별도이긴 하죠.
   [00:16:06] 아 네.
   [00:16:07] 별도의 토크는 얘기하자. 뭐 했잖아요.
   [00:16:09] 여기서요. 한번 얘기해보시나요?
   [00:16:11] 네 일단 그래서 말씀드리고 싶은 거는 일단 제가 생각을 했던 게 뭐 이런 거였습니다.
   [00:16:16] 이 θ₁을 제가 이해했던 게, 이 VAL이 nil이냐 non-nil이냐.
   [00:16:23] 근데 이거는 완전 별도의 테크닉이에요.
   [00:16:26] 얘는 꼭 콘텍스트에 적은 데는 테크닉이 아니라
   [00:16:29] 지금 우리가 사용하는 테크닉들을 완벽하게 구분을 해야 돼요.
   [00:16:34] 타입별로.
   [00:16:35] 저는 이제 hint(multiple_rule)을 주면은
   [00:16:37] 이 원...
   [00:16:38] 얘는 달라. 얘는 꼭 콘텍스트가 아니라
   [00:16:41] 다른 팀이 엄컨디션으로 해도 좋은 거죠.
   [00:16:44] 그러니까 지금 콘텍...
   [00:16:46] 이건 약간 좀...
   [00:16:48] 학생이 알면 좀 재미있는 거 있을 수도 있는 건데
   [00:16:51] 지금 대부분의 처작가는 이렇게 스텝, 이 스텝, 뭐 어쩌고 저쩌고가 컨디션에 있는 것만 가지고 보고 있었잖아요.
   [00:16:59] 이렇게 해가지고. 지금 학생이 화면에 띄는 요거는 그거와 상관없는 더 공법이 있는데 적용될 때 큰일이에요.
   [00:17:06] 아 네. 뭐냐면 스텝이 컨디션에 있을 필요도 없고 그냥 얘가 아예 없는 다른 룰이 있는데 이런 식으로 돼 있을 때
   [00:17:16] 뭐가 non-emptiness conditions들이 disjunction으로 포함한 모든 룰이요?
   [00:17:22] 네네네.
   [00:17:24] 그런 룰 더 있지 않아요? 사용하면?
   [00:17:26] 어 일단은 Wasm spec에는 이거밖에 없긴 합니다.
   [00:17:31] 아 그래요? 뭐가 널이 아닌 EPS가 아니라는 컨디션 자체가 이거밖에 없어요?
   [00:17:36] 네. 제가 알기로는.
   [00:17:37] 제가 보기에는 얘는 별도의 테크닉으로 얘기해야 되거든요. 제목들은 색깔인건데.
   [00:17:41] 아 예.
   [00:17:42] 그러니까 non-emptiness condition을 처리하는 테크닉이라고 봐야 됩니다.
   [00:17:47] non-emptiness condition.
   [00:17:51] 그래서 기본적으로 이것은 대학생으로 정리를 할게요.
   [00:17:54] 얘는 [이전 condition과의 관계 일부 불확실] 그거와 상관없는 거긴 한데, non-emptiness를 처리하기 위해서는 기본적으로 sort로 encoding한다는 방법이고요. 우리가 하는 거죠. 그다음에 만약에 걔네들이 conjunction으로 되어 있으면 상관없는데, disjunction으로 되어 있을 때는.
   [00:18:12] disjunction으로 되어 있을 때는
   [00:18:19] 그런데 여기서 주의해야 할 점은 비효율성을 없애기 위해서 그때
   [00:18:30] complete하고 disjoint and covering을 개선한다.
   [00:18:34] substitution을.
   [00:18:36] 각각의 이제
   [00:18:40] 그래서 얘가 complete and covering이라는 게 이 두 개의 substitution이
   [00:18:45] 얘를 만족하는 모든 substitution 집합하고 갖고 온 union이.
   [00:18:49] 그 다음에 얘의 intersection이 empty set인 거죠.
   [00:18:52] 딱 이 식 아닌가요? 이런 식.
   [00:18:56] 보통은 이 식은 아니긴 한데, 왜냐하면 하나가 더 있어야 되기 때문에.
   [00:19:00] θ₁, intersection, θ₂, empty set도 같이 있어야 되니까.
   [00:19:03] 아 네.
   [00:19:05] 그래서 플러스가 있기는.
   [00:19:07] 두 가지가 들어가면 맞긴 하죠.
   [00:19:09] θ는 substitution에 학생이 약간 좀
   [00:19:12] Notation of Viewsion을 좀 확인했거든요.
   [00:19:16] 그렇긴 한데 대형적으로
   [00:19:18] 그래서 θ를 substitution 하나가 아니라 instance의 집합이라고 한다면, 우리가 필요한 거는 θ를 여러 개 쪼개는데 θ₁부터 θₖ까지의 union이 θ하고 같고, 그다음에 pairwise disjoint, 각각의 θᵢ, θⱼ의 intersection이 empty set입니다. 이 두 가지가 들어가죠.
   [00:19:47] 그러니까 partition이, 정확히 얘기하면 얘는 약간 포바른 용어로
   [00:19:51] theta의 partition을 구하는 거죠.
   [00:19:53] Partition이라는 것 자체가 [일부 불확실] set theory에서 나오는 용어잖아요. 네. 어, union하면 전체가 되고, 각각은 [일부 불확실]. 네, 오케이. 그래서 저번에 이제 discussion 했던 내용이 VAL이 뭐지, non-nil인 거랑 nil인 거, 그런 두 가지로 이 조건, SpecTec의 원본 rule의 조건을 보고 이런 식으로.
   [00:20:25] SpecTec의 원본 rule의 조건을 보고 이런 식으로 쪼개자였고
   [00:20:30] 여기서 포인트가 제가 저번에 여기를 플러스로 안 했었는데
   [00:20:35] 이런 걸 플러스로 해야 된다 라는 그런 얘기를 했었습니다.
   [00:20:39] 그렇다기보다는 이론적인 방법을 일단은
   [00:20:43] 이거예요. 일단 두 가지를 좀 좀 해야 되는데
   [00:20:47] 보통 어떤 걸 할 때는 먼저 이론적으로 커렉트한 방법으로 하고요.
   [00:20:53] 약간 좀 재난한 컨텍스트에서 그 다음에 그 문제 스페시틱하게 로컬하게 커넥트하면서 오피바이트한 방법으로 하고요.
   [00:21:02] 이 두 개의 스텔을 나눠야 되거든요.
   [00:21:06] 그런 의미에서 지금 이거를 본다면 첫 번째 이론적으로 커넥트한 재난한 방법을 취한다는 것은 그냥 substitution Apply에서 를 리스트하셔야 하는 거죠.
   [00:21:16] 무조건.
   [00:21:17] 아 그런 건 이미 다 힌트를 줘서 할 수 있으니까.
   [00:21:21] 그 다음에 2단계는 뭐냐면 이렇게 해서 봤더니
   [00:21:25] 이 스페시티컬 콘텍스트 내에서 약간 더 뭔가
   [00:21:29] 이렇게 하면 더 나을 수도 있긴 한데
   [00:21:31] 제네랄 때 거의 커버를 못한다
   [00:21:33] 그래서 진짜 로컬한 콘텍스트에 추가적인 optimization이 되는 거고
   [00:21:39] 걔도 이제 또 커렉트하다는 걸 보여야 되는데
   [00:21:42] 어떤 거냐면 이러한 컨디션을 만족하는 콘텍스트에서는
   [00:21:45] 이렇게 해야 되는 거고
   [00:21:46] 일단 그럴까요?
   [00:21:48] 근데 여기서 어떤 게 있을까요?
   [00:21:50] 여기서 플러스를 다 광범위하게 한다는 거는 이 어프로치 자체가
   [00:21:55] 이 어프로치 자체가 예를 substitution라고 했을 때, variable, VAL, SET, substitution이니까 이 substitution을 이 룰에 딱 적용해야 되는 거니까 어떤 substitution을 어떤 텀에 적용한다는 자체가 그 텀에 해당돼야 모든 배경합을 동시에 바꿔야 되잖아요.
   [00:22:14] 그렇죠. 예를 들어서 term은 f, x하고 x하고 y가 있는데
   [00:22:21] 여기에 substitution, x에 3을 넣는 걸 한다고 할 때
   [00:22:27] substitution에 x에 3을 넣는 걸 어플로 한다는 것은
   [00:22:31] 무조건 f, 3, 4가 나와야지.
   [00:22:35] 뜬금없이 f, 3, g, y가 나오면 안 되는 거잖아요.
   [00:22:42] 자문적으로 이용한 거잖아요.
   [00:22:43] 그렇죠.
   [00:22:44] 그래서 여기서 보면 VAL*에 어떤 substitution을 적용하는 거였으니까 θ₁이
   [00:22:51] 그래서 VAL*가 하나, 둘, 셋이 나오니까 이 세 개 공시에 substitution을 적용해야죠.
   [00:23:01] 근데 이렇게 하면 이게 지금 잘못된 어프로치인 게 이유가 뭐냐면
   [00:23:07] 예를 들어 뭐 스택에 이런 식으로 있다고 가정을 할게요.
   [00:23:11] 근데 일단은
   [00:23:14] 얘는 잘못된 것은 절대로 안 해요.
   [00:23:17] 잘못됐습니다.
   [00:23:19] 학생이 잘못 적용한 거예요. 잘못됐다는.
   [00:23:23] 잘못됐다는 자체 학생이 뭔가 잘못했기 때문이에요.
   [00:23:26] 이론적으로 제가 얘기한 것은 일반적인 룰일 경우는 잘못될 수가 없고요.
   [00:23:32] 어떤 룰이 있을 때 그 룰을 instantiation 한다는 것은
   [00:23:36] 예를 들어서 어떤 rule을 일단 편의상 적을게요. L ⇒ R if φ라고 했을 때. 네. 이 rule을 substitution instance θ로 instantiate한다는 것은 그냥 기본적으로 Lθ.
   [00:23:54] Rθ, if φθ거든요. 얘가 잘못됐다는 건 기존의 Maude 자체가 잘못된 거예요. 사실 이론적으로 이미 다 증명이 끝난 거예요. 네, 그렇죠. 그렇기 때문에 이거 자체가 잘못된 게 아니고요. 뭐가 잘못됐다면 학생이 딴 걸 잘못한 거예요. 그럼 제가 한번 질문을 드리겠습니다. 그래서 뭐를 잘못했는지를 파악해야 되는 거예요. 다른 얘기예요. 네, 제가 그걸 지금 파악을 못 하고 있는 상태예요.
   [00:24:25] 여튼 제 질문이 뭐냐면
   [00:24:26] 지금 앱셋 분석 자체가 뭔가 로컬하게 하고 있잖아요.
   [00:24:28] 제네럴하게 하고 있는 거에요.
   [00:24:30] 아...
   [00:24:32] 그러니까 예를 들어서...
   [00:24:33] 왜냐하면 지금 하고 있는 거는 그냥 제네럴한 방법론이기 때문에
   [00:24:37] 모든 룰에 적용하는 얘기인 거고
   [00:24:39] 그렇죠 그렇죠
   [00:24:40] 얘는 하여튼 뭔가 그 다음에
   [00:24:43] 모든 컨디션이 보존 돼야 돼요.
   [00:24:44] θ를 적용했다면 앞으로 가보시겠어요? 네. VAL*가 남아 있는 곳은 다 있어야 되는데, 임의로 condition을 제거한다든지 이런 것도 허용 안 되는 거거든요.
   [00:24:57] 이거.. 이거요?
   [00:24:59] 아니요. 그러니까.. 이것도 남아 있어야 돼요.
   [00:25:01] 그러니까 제가 얘기했잖아요.
   [00:25:02] 두 가지 스텝이 있는 거라고.
   [00:25:04] 예를 들어서 VAL*에 3을 적용했다고 할 게 substitution을.
   [00:25:10] 네.
   [00:25:12] 그럼 얘가 다 3위로 적혀야 되는 거.
   [00:25:13] 이 3개 전부 다.
   [00:25:16] 이 단계하고요.
   [00:25:17] 그 다음에 partial evaluation 단계는 다르다는 거죠.
   [00:25:20] 아 네.
   [00:25:21] 3하고 eps하고 obviously 다르니까 얘는 트루네.
   [00:25:25] 그래서 이 컨디션 자체가 트루가 되네.
   [00:25:27] 지워도 되네.
   [00:25:29] 이거는 이 컨디션 대사하는 거잖아, 추가로.
   [00:25:33] 그래서 일단 룰을 얻는 단계하고요.
   [00:25:36] partial evaluation을 해서 그 텀들을.
   [00:25:41] 컨디션이나 텀들을 심플리파이 된 게 다른 단계예요, 두 개가.
   [00:25:45] 그건 저번 주에 얘기했죠.
   [00:25:46] 저번에 얘기했죠.
   [00:25:47] 근데 이게 제가 이거를, 그러니까
   [00:25:50] 그 관점에서 뭔가 이상한 게 뭐냐면은 일단 지금 교수님 말씀을 듣고 생각난 건데
   [00:25:55] 말씀을 듣고 생각난건데. 어... 뭔가... 그러니까 지금 문제가 뭐냐면 어... 이걸 저희가 VAL+로 해놨잖아요. 그러니까... 넌 VAL, non-nil...
   [00:26:08] 아 근데 지금 학생이 두 가지 섞여놓고 있어서 그것도 또 문제에요. 앞으로 가보시면 제가 θ 인스턴셜 얘기할 때는 SpecTec rule을 보고 얘기하고 있었고.
   [00:26:18] 네.
   [00:26:19] 그 다음에 학생이 문제를 얘기할 때는 Maude를 보고 얘기하고 있기 때문에. 두 개가 다른 거를 보고 얘기하고 있거든요.
   [00:26:24] 그래서 사실 처음에 먼저 뭘 해야 되겠다면
   [00:26:27] 이 stack 룰을 이 seta 구분 없이
   [00:26:30] 시내스코만 Maude rule을 먼저 적어놔야 되고요.
   [00:26:34] 그 모드를 대비해서 분석해야 돼요. 그래야 얘가 만든 방향인 거죠.
   [00:26:38] 그래서 그 Maude rule에 따르면 일단 그냥 기존의 θ 처리 없이
   [00:26:44] θ 처리 없이 일어난 컴퓨터에서 많이 나오던
   [00:26:48] 이게 있고 이게 그건가요 정확하게?
   [00:26:52] 네 맞습니다.
   [00:26:52] 얘를 일단 얻은 것 자체라고요.
   [00:26:56] 그 다음에 여기서
   [00:26:58] 근데 여기에는
   [00:27:00] VAL* 자체가 여기 없잖아 왼쪽에.
   [00:27:03] 그러니까 지금 애초에 학생이 하는 얘기하고 있다는 게 다 보이잖아요.
   [00:27:06] 아니 그거는 제가...
   [00:27:08] 여기에서 발...
   [00:27:09] 아니 힌트를 다르게 주면 그거는 그냥...
   [00:27:13] 제가 얘기하고 싶은 건 뭐냐면
   [00:27:14] 먼저 θ를 적용하는 룰이 하나가 나와야 되는 거고요.
   [00:27:19] 그 다음 θ가 적용한 룰에다가 substitution을을 적용하는 단계이기 때문에
   [00:27:23] 만약 학생이 주장하기에는 θ를 적용한 룰이 얘라고 주장한다면
   [00:27:27] VAL*에 substitution로 적용하면 정확히 여기야만 적용해야 되는 거고요
   [00:27:31] 그 다음에 애초에 처음에 트랜스폼드린 룰이 이거라면
   [00:27:37] 그러니까 substitution분할 테크닉을 어느 룰에 적용하냐는 거죠
   [00:27:43] Subtation of the attack는 절통하기 전에 룰이 얘냐? 아니면 얘냐?
   [00:27:49] 얘부터 시작했다면 이 룰에다가 세트를 종종해야 하는 건데
   [00:27:53] 갑자기 엉뚱하게 튀어나와 버리면
   [00:27:54] 가장 아까 슬쩍 슬야죠. 그 정도 룰이 튀어나왔다는 것은
   [00:27:57] 완전 다른 걸 한 거예요.
   [00:28:00] 아니 아니.
   [00:28:01] 그러니까 지금 annotation 2단계로 구분돼야 돼요. 바꿔만 하면.
   [00:28:05] 이런 것이 아니라 그냥 annotation으로 Set1, Set2를 안 나누는 룰을 변화하는 단계가 하나가 있고요. 1번.
   [00:28:15] 그 다음에 그 1번에 substitution을 종합하는 게 2번. 딱 그렇게 구분을 정확히 해야 되고
   [00:28:23] 그렇게 구분해서 룰을 보신다면 잘못된 게 하도 없을 거에요.
   [00:28:26] 지금 제 생각에 뭐가 문제냐면
   [00:28:29] 학생이 임의로 이 룰을 만들어낸 다음에
   [00:28:32] 원래는 방금 학생이 지은 그 룰인데
   [00:28:36] 방금 지은 그 룰하고 이 룰에다가
   [00:28:38] 서브특스 회원과 비교해서
   [00:28:40] 비교해둘 때 생긴 문제였거든요.
   [00:28:42] 아니 이게 이게
   [00:28:45] 문제가 뭐냐면
   [00:28:48] 인풋이 들어와서
   [00:28:50] LHS에 인풋이 들어와서
   [00:28:51] identifyFocus를 거치면은
   [00:28:54] 그 VAL*가 달라집니다.
   [00:28:56] 왜냐하면은 이 INSTR*가
   [00:28:59] 아니요. 달라지는 문제가 아니라
   [00:29:01] 지금 두 가지 약간 구분해서 해야 된다는 거예요.
   [00:29:03] 그리고 substitution 분할을 하는 단계는요.
   [00:29:06] SpecTec 레벨이 아니라 Maude 레벨이에요.
   [00:29:10] 그러니까 바꿔만 하면 달라지는 건 상관없고
   [00:29:12] 여기서 substitution VAL*에 θ를 적용되어야 되니까
   [00:29:15] 지금 여기서 substitution이 적용될 수 있는
   [00:29:17] NLVAL*에 θ를 밖에 없다는 거죠.
   [00:29:19] 만약에 YORU를 기준으로 한다면 만약에
   [00:29:21] 일단 모두를 얻고
   [00:29:24] 그러니까 substitution보다는 아나 모두를 얻는 것 자체가
   [00:29:29] 중요한 파트인거죠. 바꿔서 말하면
   [00:29:31] 네
   [00:29:32] 어떤지 알겠어요?
   [00:29:33] 네네
   [00:29:33] substitution보다는 아나 모두를 얻은 다음에
   [00:29:36] 일단 예를 해볼게요
   [00:29:38] 그럼 여기서 VAL*에 3을 적용한다 이러면
   [00:29:44] 당연히 VAL*는 여기가 있어야 되는데
   [00:29:45] 여기에는 딱 3이 들어가야 되고
   [00:29:48] 딱 두 군데야만
   [00:29:49] 뜬 것이 발세지 3을 지원하면 안 되는 거죠.
   [00:29:54] 요거 하고 substitution이 스타팅을 하는 거고요.
   [00:29:59] 그 다음에, 효과가 없는 데와는 두 개는 다른 거예요.
   [00:30:03] 여기서는 효과가 없겠죠.
   [00:30:04] 왜냐면 원래 이걸 하고 싶은 목적 자체는 LHS를 제한하는 거였는데.
   [00:30:08] 아, 그런 관점이라면 이미 그건 해결이 됐습니다.
   [00:30:11] 효과가 없진 않아요.
   [00:30:13] 그런 관점이라면 이미 해결됐습니다.
   [00:30:15] 네, 그러니까 지금 여기서 VALS에는 substitution 할 수가 없어요.
   [00:30:20] VAL*이너 조회에 대한다고.
   [00:30:22] 두 가지를 구분해야 된다는 거예요.
   [00:30:23] 딱 구분해야 된다는 거예요.
   [00:30:24] 아 이해했습니다 교수님
   [00:30:28] 그리고 아마 좀 다른 식으로 했었어야 될 것 같긴 한데
   [00:30:31] 왜냐하면 만약에 왼쪽에 VALS가 non-empty 컨디션을 하고 싶었다면
   [00:30:38] 만약 original rule이 이 형태라면
   [00:30:40] VAL*의 머리를 넣던가에 그 문제가 도움이 안 되기 때문에
   [00:30:46] 아마 이거 자체에 VAL*가 들어가는 형태로 하던가
   [00:30:51] 다른 형태로 하던가를 뭔가를 한 다음에 해야만 되긴 하겠죠.
   [00:30:56] 결국 question은 뭐냐면, 이 substitution 분할 technique의 효과를 보기 위해서, substitution 분할 technique을 하기 전에 먼저 얻어져야 하는 Maude rule의 형태가 무엇인지가 더 중요합니다.
   [00:31:05] 먼저 얻어 넣어져야 되는 모듈의 형태가 무엇인지가 더 중요합니다.
   [00:31:09] 아... 저는 그 룰에 말씀 안 드린 이유가
   [00:31:13] 이미 충분히 교수님이랑 논의를 했다고 생각을 해가지고
   [00:31:17] 굳이 말을 안 했습니다.
   [00:31:20] 네, 근데 아까 전에 VAL*가 이렇게 되어 있는데
   [00:31:23] nonempty를 조종했는데
   [00:31:24] 그래서 제가 이제 암묵적으로 본 거는
   [00:31:26] 여기 VAL* nonempty를 해보는 것 같은 느낌을 받았거든요.
   [00:31:29] 근데 여기에 nonempty를 줘야죠. 왜냐하면...
   [00:31:32] 안 되죠. 그러니까 제 말은 안 된다고요, 그게.
   [00:31:34] 근데 지금...
   [00:31:34] 이 룰 자체... 그러니까 두 가지를 구분하셔야 된다는 거예요.
   [00:31:38] substitution 테크닉 하고요. 1번.
   [00:31:42] substitution 테크닉이 효과가 있는지 없는지는
   [00:31:45] 그 형태가 다른 거고요.
   [00:31:47] 지금 만약에 이 룰에 대해서 substitution을 적용했고
   [00:31:51] 얘가 VAL*에다가
   [00:31:55] VAL+, 3 넣는 substitution이었다면, 만약에, 이 substitution은 VAL* 배경으로 보면 될 수가 있어요. 그래서 이 룰만 딱 봤을땐 VAL*는 어디에만 있어, 문법적으로 딱, 여기하고, 여기에만 있잖아요, 여기 세 군데만 있잖아요. 그래서 VAL+, 3 바뀌기 전에 딱 이 세 개라고요. 딴 데만 보면 틀린거야.
   [00:32:20] 아니, 그러니까 제 마음을 한 번만 틀어주시면 안 되나요?
   [00:32:24] 그래서 썸트이셔기로 하는 건 이거고요.
   [00:32:26] 그 다음에 룰 왼쪽에 VAL+가 안 들어가는데 어떻게 하나요?
   [00:32:31] 그러면 이거 자체를 좀 다른 식으로 해야 하면 되는 거고요.
   [00:32:35] rule instantiation 하는데 제가 틀린 게 없다고 하려는 건 뭐냐면요.
   [00:32:39] 정확하게 해당된 대기업을만 스태션을 한 거고
   [00:32:43] 지금 원래 original rule이 이 모양이면 VALS를 바꿀 방법은 없어요.
   [00:32:50] VALS에다가 바꿔버리면 VAL+하고 상관없는 거죠.
   [00:33:00] VALS에 바꾸는 거죠. 그 substitution.
   [00:33:04] VAL+가 아니라 VALS에 컴퓨트니스한 커버링을 받는 거기 때문에
   [00:33:10] 근데 만약에 학생의 의도가 이 컨디션만 처리해서 오직 VAL*하고
   [00:33:15] INSTR_1*에만 substitution 만든다고 했다면
   [00:33:20] 우리 아까 방법론으로는 최소한 이 Maude rule에는
   [00:33:22] 얘는 건질 수가 없어요.
   [00:33:26] 그러면 문제가 생기죠.
   [00:33:29] 그러니까 그것을 구분해야 된다는 거죠.
   [00:33:31] substitution 방법론 자체하고요.
   [00:33:35] 학생이 변환한 룰에서 substitution 방법론을
   [00:33:38] 적용했을 때 효과가 있는지 구분해야 된다는 거죠.
   [00:33:42] 얘는 substitution을을 제대로 하면 효과가 없는 거죠?
   [00:33:45] 아시겠어요?
   [00:33:46] 네 그러면은
   [00:33:47] 그래서 아까 전에 슬라이드를 보여주셨는데
   [00:33:49] 제 생각에는 VALS에다가
   [00:33:50] VALS를 바꿔버려서 생긴 문제 같은데 맞죠?
   [00:33:53] 아니 그게 아니라
   [00:33:56] 뭐지?
   [00:33:57] 어떤 거예요 그러면?
   [00:33:58] 네.
   [00:34:00] 그러니까...
   [00:34:04] 그러니까 일단은... 일단은... 일단은... 이... 이...
   [00:34:09] 이 LHS를... 그러니까 안 바꾸고 substitution 방법론으로 적용을 해서
   [00:34:15] 이 같은 LHS로 룰을 두 개를 만든다고 하면은
   [00:34:18] multiple rule을 아예 그냥 만들 가치가 없고요. 그건 너무 느려지니까.
   [00:34:22] 그러니까요. 그건 알죠.
   [00:34:23] 제가 얘기하는 거 학생이 오해해서 가는 느낌은 안 돼요.
   [00:34:26] 네네네네.
   [00:34:27] 지금 저는 학생이 얘기한 문제가 뭔지 알고 있고요. 당연히.
   [00:34:31] 네.
   [00:34:32] 제가 지금 substitution 얘기를 한 거는
   [00:34:34] 어떤 해결책을 만들 때는 올바르게 해야 되는 게 제일 중요한 거예요.
   [00:34:38] 아 그럼요. 수학적으로 올바르게 해야 되는 거.
   [00:34:40] 그 다음에 이제 substitution 방법론 자체는 개념적으로 올바르다.
   [00:34:45] 근데 그 형태가 적용할 때
   [00:34:49] effective 했는지 아닌지 완전 별도로 하는 거거든요.
   [00:34:52] 별도로 하는 걸 얘기하는 거거든요.
   [00:34:54] 바꿔만 하면 substitution을 그대로 쓰는데
   [00:34:57] 지금 학생이 이 original를 바꾸던 아니면 substitution 자체를 좀 다르게 구하던 하면
   [00:35:02] 올바르게 되는 거고요.
   [00:35:06] 바꿔만 하면 substitution은 아까 전에
   [00:35:10] VAL*가 그게 아니라 달하고 VAL*하고
   [00:35:18] INSTR_1* 이 세 개에 대해서
   [00:35:20] substitution을 해서 커버리지구 했다면
   [00:35:24] 그러면 또 맞는 거죠
   [00:35:26] 그러면 주의할 수 있는 점이 있겠죠
   [00:35:27] 만약에 θ₁이 달에다가
   [00:35:32] 달 V플러스를 적용하고
   [00:35:37] 여기 VAL*에다가 다른 배경을 적용해야 되잖아요.
   [00:35:42] V 플러스 프라임을 적용하고
   [00:35:45] 뭐 이렇게 했다면
   [00:35:46] θ₂는 얘 나머지를 다 커버해야 되는 거지.
   [00:35:50] 발을 고려해서.
   [00:35:51] 그래서 만약에 추가적인 배경을 발까지 고려한다면
   [00:35:55] θ₁, θ₂가 VAL*하고 instruction 스타2만 아니라
   [00:36:00] 발하고 VAL*하고 instruction 스타는
   [00:36:02] 이 세 개의 배경으로 커버리지가 되어야 되는 거고요.
   [00:36:05] 참고로. 그래서 그 θ가 무엇이고 θ₁, θ₂가 무엇인지를 바꾸므로써 해결할 수 있기는 한 게 있지 참고로.
   [00:36:15] 뭐 그렇긴 한데 아까 학생이 잘못됐다고 했던 거 다시 보여주시겠어요?
   [00:36:18] 그러니까 이게 딱 뭐냐면은 지금 input이 일단 proper를 썼다고 가정을 할게요.
   [00:36:24] 이게 P일 거고, 이게 이제 VAL*일 거고, 그 다음에 이게 이제 instruction이겠죠?
   [00:36:30] 그러니까 지금 아까 전에 학생이 instantiation을 하는 룰이, 아까 다시 보여주시면
   [00:36:37] 여기에는 VALS 지, VAL*는 여기에만 있잖아요.
   [00:36:42] 그러니까 그런...
   [00:36:44] 학생이 아까 한 거는 VAL*에다가
   [00:36:48] VAL+를 넣는 substitution을 제가 했던 거였었잖아요?
   [00:36:51] 학생이 방금 보여준 룰을 딱 보시면
   [00:36:55] VAL*가 아니라 VALS가 바뀌어 있어.
   [00:36:58] 그러니까 잘못 적용한 거죠.
   [00:37:00] 그건 LHS로 룰을 두 개로
   [00:37:04] 룰에 적용할 수 없게 된 이유는
   [00:37:07] 그 substitution rule을 잘못 적용해서 그 룰이 보고서가 되기 때문이야.
   [00:37:12] 그 룰 자체가 unsound해지죠.
   [00:37:15] 아니 그래서 제가 말씀드리고 싶은데
   [00:37:17] 네 알겠어요. 제가 얘기하는 거는 여기서 룰을 적용할 수 없게 된 이유는 그거고요.
   [00:37:22] 네.
   [00:37:25] 네네.
   [00:37:27] 네.
   [00:37:29] 여보세요?
   [00:37:37] 룰을 적용할 수 없게 된 이유는 그거고요.
   [00:37:39] 네.
   [00:37:40] 일단은.
   [00:37:41] 그 다음에
   [00:37:43] 그러니까 이 방법론을 불가능하다고 한 게 아니라 룰을 잘못 적용한 거죠.
   [00:37:48] 그냥 발에서 발 풀어서 바뀌었습니다.
   [00:37:52] 두 가지면 오해하시면 안 돼요.
   [00:37:54] 저는 결론적으로 그 방법론이 효과가 있으려면
   [00:38:00] 여기에 발 풀어서 들어가야 된다는 걸 알고 있어요.
   [00:38:03] 네네네.
   [00:38:04] 알지겠어요?
   [00:38:05] 네.
   [00:38:05] 그런데 지금은 그 방법론을 잘못 적용했다고.
   [00:38:09] 그래서 이 룰이 더 이상 sound한 rule이 안 됐기 때문에.
   [00:38:13] 그래서 제가 생각을 한 건 이런 거였습니다.
   [00:38:16] 그냥 여기를 VAL*로 두자.
   [00:38:18] 아니, 이런 식으로 하면 안 된다고. 제가 정확하게 하고 싶은 말이.
   [00:38:21] 그런가요?
   [00:38:22] 그러니까 substitution을 앞으로 가보세요. 학생이 해야 되는 거는
   [00:38:30] 앞으로 더 가세요. 이 θ를 확장해서
   [00:38:35] 예를 들어서 지금 θ의 도메인이 dom(θ)가
   [00:38:39] 예를 들어서 VALS하고 INS 1로 했더니 안 됐잖아.
   [00:38:49] 그래서 요거는 요새 만족해야 된다고요.
   [00:38:54] 기본적으로 룰 인스탄시아이션 하는 거는 θ₁이 θ₂일 거고
   [00:38:59] 그래서 여전히 학생이 적어야 되는 거는
   [00:39:03] 뭐를 기준으로 얘기해야 되냐면 θ는 무엇이고
   [00:39:06] θ₁은 무엇이고 θ₂는 무엇이다를 얘기할 수가 있어야 돼요.
   [00:39:09] 아까 한번 가보지겠어요?
   [00:39:11] 아까 학생의 솔루션을 바꿨다고?
   [00:39:14] 이거 얘기하는 건 좋은데 이 얘기 자체가
   [00:39:17] 아 그래서 θ₁은 이 방법에서 θ₁이 무엇이고요?
   [00:39:23] θ₂가 무엇이고 θ₁은 무엇입니다? 라고 얘기할 수 있어야 된다고요.
   [00:39:30] 그리고 그게 방금 말한 partition 조건을 만족합니다.
   [00:39:35] 그래서 θ는 그냥 밸려블리잖아요. variable의 sort이잖아요.
   [00:39:42] θ₁과 θ₂가 할 일은 θ가 가리키는 모든 가능한 ground term들을 다 cover하는 것하고, θ₁하고 θ₂하고 disjoint한 것. 이 두 가지를 이해해야 된다고요.
   [00:39:55] 이 두 가지를 이해해야 된다고요. 지금 이렇게 1위를 바꿔버렸다는 건 학생이 θ₁을 정의한 건데, 그럼 θ₂가 무엇인지 딱 나와야 되고, 그럼 제가 지금 문제 성립 안 하는 건 뭐냐면요. 학생이 정의한 지금 이 룰을 딱 봐도 θ₁, 룰이 θ₂가 전체 집합이 아니야.
   [00:40:13] 아니, 얘는 전체 집합이 맞는데. 아, 그러면 θ₁과 θ₂가 뭐예요? θ하고 θ₁, θ₂를 얘기해보자.
   [00:40:22] 그 다음에 그게 original rule에 어떻게 적용하는지?
   [00:40:25] original rule이 무엇이고?
   [00:40:26] 학생이 너한테 세 가지를 얘기하네요.
   [00:40:28] original rule이 일단.
   [00:40:29] original rule이 무엇이다?
   [00:40:31] 그러니까 서브 투션이 적용 안 된 original rule이 무엇이다?
   [00:40:34] 1번.
   [00:40:36] 다음에 θ₁이
   [00:40:39] 그 다음에 original rule에서 포커스를 맞추고 싶은 배경합을 세 개는 무엇이다?
   [00:40:42] 두 개, 세 개는 네이. 하여튼 그 대리 앱을 집합하면 무엇이다?
   [00:40:46] 그 다음에 배경합을 적용한 서브 투션 θ₁, θ₂는 무엇이다?
   [00:40:50] 그래서 θ와 θ₂가 그 조건을 만족한다.
   [00:40:55] 이거를 얘기해야 돼요 저한테.
   [00:41:02] 일단은 어...
   [00:41:03] 제 직관적으로 지금 유명히 경찰 집합이 왔는데.
   [00:41:07] 그러니까 레프트...
   [00:41:10] 레프트핸드 사이드를 θ₁, θ₂로 이제...
   [00:41:17] 그러니까 지금 사이드 바이 사이드 보여주시겠어요?
   [00:41:20] 아까 오리지널으로 하고 이거를?
   [00:41:25] 그러니까 지금 여전히 오리지널으로는 이거 맞아요?
   [00:41:27] 한번 보여주세요.
   [00:41:29] 살짝 내려서 위아래로 좀.
   [00:41:30] 사이드 사이드로 잘 안 보이네.
   [00:41:32] 위아래로 보여주세요.
   [00:41:34] 네 잠시만요.
   [00:41:35] 그러니까 우리 학생이 주장하는 오리지널으로 하고
   [00:41:38] 셋타운, 셋타운, 셋타운, 제도한 룰을 다 보여주세요.
   [00:41:41] 한꺼번에.
   [00:42:00] 일단 뭐 proper을 쓴 거를 original rule로 친다고 치면은 이게 original rule일 것 같고요 왼쪽에 있는 게
   [00:42:08] 잠깐만요 다시 한번 띄워주시겠어요?
   [00:42:12] 오케이, 얘가 original rule이면
   [00:42:14] 지금 보니까 일단 VALS가 바뀌었고
   [00:42:20] 그럼 또 뭐가 바뀌었지?
   [00:42:20] 잠시만요, 이름이 지금 좀 이상한데
   [00:42:25] 네이밍이 좀 이상한데
   [00:42:27] 이렇게 보시면 될 것 같습니다
   [00:42:31] 요거죠?
   [00:42:33] 바뀐 거는
   [00:42:35] VAL*가 바뀌었고
   [00:42:37] 지금 제 말은
   [00:42:39] substitution, Instanciation 되는
   [00:42:41] variable 정확히 뭔지를 보는 거예요
   [00:42:43] 바크만 할게요
   [00:42:45] VAL*가 바뀌었고
   [00:42:47] 그 다음에
   [00:42:49] VAL*는 안 바뀌었네요
   [00:42:51] 네 네 네
   [00:42:53] 이 VALS 바꼈고, 이 컨디션은 일단 안 바꼈고
   [00:43:05] 자, 그래서 이 VS에다가
   [00:43:12] 일단 바이플러스를 한 거죠?
   [00:43:14] 네, 맞습니다.
   [00:43:16] θ₂를 봅시다. θ₂는 이 VALS가 바뀌었고, 여기가 nil로 바뀌었네요. 그래서 θ₂는 그냥 VALS는 VS라고 적을게요. 그래서 일단은 VS에 nil을 적용했고, 그다음에 V prime, VAL*에다가 nil을 넣고 [변수 표기 일부 불확실]. 근데 여기 왜 바뀌어 있지? 아, 위에 거죠? 오케이. 그다음에 instruction은 플러스로 바뀌었네. 네, 맞습니다.
   [00:43:55] 여기 왜 바뀌어 있지? 네? 아 위에 거죠? 아 오케이 오케이. 그 다음에 INSTRAUTION은 플러스로 바뀌었네. 네 맞습니다. 그 다음에 IN1에다가 IN1을 플러스를 했고. 네. 그 다음에 CONDITION도 사실은 사라졌나요? 아 뭐 넣어... 네 뭐 그렇죠. 그래서 만약 CONDITION을 넣는다면 VALCE에 NIL을 넣는 건가요?
   [00:44:25] 얘가 VAL*인가요? VAL*죠. 자, 이제 한번 보세요. 얘의 유니원이 전체 집합일까요?
   [00:44:34] intersection이 없는 건 맞는데 얘의 유니원이 전체 집합일까요?
   [00:44:38] 저는 그렇게 생각을 하긴 합니다.
   [00:44:41] 얘는 지금 VS가 예를 들어서 지금 얘가 화리를 안 하는 건 VS는 NIL이 아닌데 VS가 NIL인 것을 커버를 못 하고 있는데
   [00:45:00] 네?
   [00:45:02] 그러니까 지금 여기 첫 번째가 VS죠?
   [00:45:06] 네.
   [00:45:08] 네, 좀 다시 해볼게요. VS가 VS' 프라임이잖아요.
   [00:45:14] 네.
   [00:45:15] 참고로 얘는 메카니컬한 과정이어야 돼요.
   [00:45:18] 학생이 무슨 스페셜 콘텍스트를 보고 생각하는 게 아니라
   [00:45:21] 그냥 이미의 룰 같은 걸 고려하지 말고
   [00:45:23] Set of Term 때 얘가 그냥 다 고려하는지 봐야 돼요.
   [00:45:27] 네, 다 고려해서 봐서 할 수 있는 거.
   [00:45:29] 아냐, 그냥 아니야. 제가 이미지 텀은 f이고 여기가 vs
   [00:45:37] 그 다음에 v star라는 텀을 가져갈게요.
   [00:45:43] 여기. 얘 인스턴스 중에 뭐가 존재해요?
   [00:45:47] 얘 인스턴스 중에서?
   [00:45:50] 얘 인스턴스 중에는 f, nil하고
   [00:45:56] 그 다음에 VAL* 1이 아니네 3이라는 게
   [00:45:59] 된다 할 수가 있겠습니다.
   [00:46:01] 자, F1,3이 커버가 되어있어.
   [00:46:11] 안되잖아.
   [00:46:13] 얘가 놓친 거는 뭐냐면, VS가 nil이면서 VAL*가 nil이 아닌 걸 cover를 못 한다는 거예요. 그러니까 이론적으로 뭘 놓친 거예요. 두 개는 구분해야 돼요. 이론적으로 얘가 어떤 rule을 놓친 거고요.
   [00:46:28] 그 놓친 룰이 발생할 룰이 없기 때문에 지워도 되는지를 판단한 두 개가 다른 거예요.
   [00:46:34] 그래서 맞아요. θ3에 해당되는 게 있어야 되긴 하지만, 걔는 가만히 봤더니 실행된 룰이 없는 룰이었으니까 지웠다.
   [00:46:43] 그건 말이 되는데 일단 이것만 봐서는 뭘 놓쳤어?
   [00:46:48] θ₁, 유니어, θ₂가 전체 집합이 아닌 거.
   [00:46:51] 알겠어요?
   [00:46:54] 알겠습니다.
   [00:46:56] 그러니까 확실히 알기만 알겠어요.
   [00:46:58] 놓친 거는 지금 교수님께서 얘기하는 건 VS가 일이고 VST가 일이 아닌 걸 얘기하는데
   [00:47:04] 말씀에서 실행해서 그런 경우는 발생하는 게 없는데요?
   [00:47:07] 아니요. 그렇게는 생각을 한 적이 단 한 번도 없습니다.
   [00:47:10] 하여튼 발생 안해서 지었을 수도 있어요. 발생 안할 것 같기도 하고.
   [00:47:14] 만약 룰에 다른 룰에 아무런 오류가 없다면 발생할 일은 없을 것 같고.
   [00:47:17] 왜냐하면 현재 rule의 정의상은 VS가 empty면 VAL*가 empty가 아닐 일이 없잖아요. 그런데 누가 rule을 잘못 정의할 수도 있잖아요. 다른 rule이 잘못돼서. 그럼 발생할 수도 있죠. 학생이 가정하는 것은 Wasm의 모든 rule이 무결하다는 가정하에, 적어도 identifyFocus에 문제가 없다.
   [00:47:44] 학생이 의도한 것을 문제가 없다는 가정하에서
   [00:47:48] 얘가 느리고 얘가 논리인 경우가 발생하지 않기 때문에
   [00:47:51] 그 경우 자체는 무시했습니다 라고 하는데
   [00:47:53] 얘가 알게도 한 가지 문제가 있는 게 얘가 무결해야 되거든요
   [00:47:59] 그렇다 하더라도 실행될 수 없는 rule이라도 적는 건 맞고요. 그래서 제 생각에는 학생이 이거 제대로 하려면 θ₃를 정의해야 돼요. θ₃는 지금 이 두 개로 cover가 안 되는 애를 정의하는 substitution이고요. 그래서 rule 세 개로 딱 나누면, 이 두 개 rule 그대로 쓰고 싶으면, 첫 번째는 θ₁이잖아. 이건 좋아요. 얘가 non-nil을 다 cover하니까. 두 번째는 θ₂인데 VS가 nil인 거잖아요. 근데 추가로 요거가 [표현 불확실].

   [00:48:11] 빠진 θ₃와 도달 가능성

   [00:48:37] 근데 제가 추가로 요거가 어설프를 하고 있는 거잖아요.
   [00:48:40] 네.
   [00:48:41] 그래서 얘의 컴플리먼트 세팅.
   [00:48:44] VAL*가 non-nil이고 instruction이 nil인. 이 θ₃에서 VS는 nil인 거죠. VAL*는 non-nil이고, 그죠? 네. 그다음에 instruction은 nil.
   [00:49:00] 얘를 딱 정의하면 VS도 nil이고, θ₃가 VS는 nil, 얘는 non-nil, 얘는 nil로 하면 θ₂, θ₃가 정확하게 전체 집합이 되는 거 같잖아요. 딱 다들 이제. [마지막 표현 일부 불확실]
   [00:49:17] 그다음에 rule 세 개를 정의하면 방금 그 matching이 되는 거고. 그다음에 학생이 이 instruction star를 잘못 정의하지 않는 한, identifyFocus를 제대로 정의했다면 θ₃로는 실행되는 게 없는 거죠. 이게 올바른 argument라는 거죠.
   [00:49:47] 그렇지만 θ₃를 빼먹은 건 맞잖아
   [00:49:50] 그러네요
   [00:49:52] 그리고 이 identifyFocus 룰이 잘못 정리했다면
   [00:49:54] 네네
   [00:49:56] 그러니까 이 헐 룰이 잘못 정리했다면
   [00:49:58] θ₃가 사실 발생할 수도 있고요
   [00:50:00] 음...
   [00:50:05] 아... 네, 교수님 말씀이 어떤 뜻인지 이제 이해가 된 것 같습니다.
   [00:50:11] 그래서 약간만 보완하면 될 것 같아요.
   [00:50:14] 그거보다.
   [00:50:16] 그러니까...
   [00:50:18] 네.
   [00:50:20] 네, 교수님.
   [00:50:21] 네, 얘기하세요.
   [00:50:23] 그러니까 value가 non-nil인 거, value가 nil인 거, instruction이 non-nil인 거, 이렇게 세 개로 해야 되는 거죠?
   [00:50:29] 그러니까 바꿔 말하면 결론적으로 기억해야 되는 거는 substitution을 구하는데, 얘가 partition이어야 된다는 거죠, 원래 original rule의. 그리고 학생은 지금 그 partition 중에서 하나를 빼먹은 거지.
   [00:50:40] 그리고 학생은 지금 그 partition 중에서 하나를 빼먹은 거지.
   [00:50:44] 지금 학생은 얘하고 얘에 해당되는 룰이 있는데
   [00:50:51] 얘를 아예 빼먹은 건데 사실 프렉티컬하게 문제가 없을 수 있어.
   [00:50:57] 왜냐하면 이 케이스는 보니까 발생할 데가 없는 거거든.
   [00:50:59] 발생할 일이 없다고 빼먹긴 했는데, 그럼에도 불구하고 학생이 지금 proof를 한 게 아니잖아요. [일부 불확실] 누가 이 세 번째 rule은 발생할 일이 없으니까 지웠습니다 한다면, 오케이, 그럼 네가 생각한 이 set으로부터 그 집합이 unreachable하다는 걸 증명하세요. 이걸 한 다음에 해야 되잖아요. 얘는 model checking 문제예요, 정확하게.
   [00:51:26] 얘는 model checking 문제예요 정확하게
   [00:51:28] 그래서 굉장히 논치를 위한 문제예요 아시겠어요?
   [00:51:31] 논치를 위한다는 게
   [00:51:33] unreachable한 셋을 error state라고 하면
   [00:51:36] 방금 말한 문제는
   [00:51:37] 주어진 룰이 error state를 위치하는 과연가 전 동일한 문제거든요
   [00:51:42] 그래서 그 악기문토를 얘기하면서
   [00:51:45] 세 번째 룰을 지우는 것은 사실 배보다 더 큰 거예요
   [00:51:49] 그래서 Get Safe한가 우리 세계를 다 적는거죠.
   [00:51:51] 알겠습니다.
   [00:51:52] 아, 이 세계를 제 예측에 따르면
   [00:51:55] 하지만 일단 적었고, 왜냐하면 ConductorVilt, 우리가 증정할, 그렇게까지 하고 싶지 않기 때문에. 근데 이 substitution Methods, soundness에 의해서 얘가 Partition이기 때문에, 이 세 개를 다 커버합니다. 이게 되는거죠.
   [00:52:15] 네, value가 non-nil, value가 nil, instruction이 non-nil, 이렇게 세 개 하겠습니다. 왜냐하면 θ₂가 value가 nil인 것 중에 일부분을 cover하고 있으니까요. 나머지 cover 안 된 부분에 대해서도 정리해야 될 것 같아요.
   [00:52:28] 나머지 커버 안된 파트의 대로 정리해야 될 것 같아요.
   [00:52:33] 네 알겠습니다.
   [00:52:36] 네 그럼 그렇게 해서 다시 한번 생각을 해보겠습니다.
   [00:52:40] 네 그래서 이 substitution Split Methodology를
   [00:52:44] 일단 Split Methodology로 할게요. 올바르게 정리하는 게 중요합니다.
   [00:52:49] 여기서 두 가지 특미로운 관측이 있었던 거예요.
   [00:52:53] 뭐냐면, 첫 슬라이드 한번 가보시겠어요?
   [00:52:57] 첫 슬라이드 한번 가보시겠어요?
   [00:53:01] 더 앞습니까? 이 슬라이드인가?
   [00:53:03] 네 맞습니다.
   [00:53:03] 그래서 지금 이 룰의 변환, 이 substitution Methods를 적용하려고 할 때
   [00:53:08] 이런 거 관련돼서 지금 한국룰 관측 하나는
   [00:53:12] 이 컨디션에 있는 배경을 적용하는 것은 부족하다인 거죠. 관측은.
   [00:53:16] 여기에는 VAL*하고 이스터트 스타만 있어서
   [00:53:21] 이거에 대해서 서브튜션 하려고 하면
   [00:53:23] 사실 트랜스폰는데 모듈을 왼쪽에는
   [00:53:26] VAL*가 없기 때문에 힌트 로 생성되는 자체가
   [00:53:30] 그래서 도비 안 된다
   [00:53:32] 그래서 이것에 대해서 서브튜션 확장하는 거죠
   [00:53:36] 우리가 고려하는 서브튜션을 VAL*하고
   [00:53:40] 모듈으로 해서 VAL*하고
   [00:53:43] INSTR_1*뿐만 아니라
   [00:53:47] variable 세 개를 고려하자. 그래서 variable 세 개를 고려해서 θ₁, θ₂, θ₃로 나눠서 하면 우리가 의도했던 목적을 달성할 수 있다.
   [00:53:58] 우리가 의도했던 목성을 달성할 수 있다.
   [00:54:00] 이런 느낌이 들어요.
   [00:54:01] 알겠습니다. 일단 좀 시간이 많이 흘렀는데 일단 나머지 좀 빠르게 진행하겠습니다.
   [00:54:08] 일단 이 파트는 제대로 할 수 있겠죠?
   [00:54:11] 네, 할 수 있을 것 같습니다.

   [00:54:14] heating/cooling 재적용 비용

   [00:54:14] 일단 현재 heating/cooling 방식을 빠르게 말씀드리면, initial configuration가 이렇게 생겼습니다.
   [00:54:20] 프레임, label, 그 다음에 뭐 그런 instruction들이 있고요.
   [00:54:24] 여기 이제 저희가 스텝 1을 진행한다고 가정을 해보면은
   [00:54:27] 한번 그렇게 상황을 제안해보겠습니다 제가
   [00:54:30] 처음에 프레임 heating을 해서 이 프레임을 벗기고요
   [00:54:34] 그 다음에 label heating을 해서 label을 벗기고
   [00:54:36] 그 다음에 instruction heating을 해서 이 instruction을 벗기고요
   [00:54:41] 그래서 여기 instruction 하나만 남고
   [00:54:44] 그리고
   [00:54:45] 리드 heating을 해서 스텝을 Step-read로 넘겨주고요
   [00:54:49] 그리고 실제 룰을 계산을 하고
   [00:54:52] 그 다음에 이제 여기가 중요한데 실제 룰을 계산을 하고 그 다음에 cooling을 4번을 합니다.
   [00:54:57] 그러니까 Read, Instruction, Label Frame을 다 cooling을 해서 이거를 다시 만듭니다.
   [00:55:03] 그러면 이제 어떤건지 알겠는데 저는 전문점 짐작한 법이네요.
   [00:55:07] 네.
   [00:55:08] 근데 이제 사실 여기서 약간 좀 룰 정의 자체가 문제에 가까운 거죠.
   [00:55:13] 이 싱크림 문제 문제.
   [00:55:15] 사실 개념적으로는 read와 instruction까지만 클릭하거나
   [00:55:19] 아니면 최소한 read instruction, label까지만 클릭한 다음에
   [00:55:23] 이 프레임에 있는 next instruction을 해야 되는 거죠
   [00:55:26] 지금 포인트는 뭐냐면 이 프레임에 instruction 여러 개가 있는 거잖아요
   [00:55:30] 네
   [00:55:32] label 안에
   [00:55:35] 이 label 안에 instruction 여러 개가 있는 거죠
   [00:55:37] 이 프레임의 label 안에
   [00:55:40] 다시 제가 읽을게요
   [00:55:42] 그러면 이 label 안에 Instruction이 여러 개가 있는 건데
   [00:55:49] 그러면 Instruction 밑 밑까지는 좋겠어요. 그래서 I1을 했어요.
   [00:55:55] 클린을 알하고, 이 label의 원투수가 다 끝난 다음에 풀링을 해야하는데, 지금 정의는 L1을 한 다음에 다시 label을 풀링하고, 다시 label을 heating하고, 그래서 뜬거 세트없이 label 레벨을 계산할 때, label을 다 클로즈 한 다음에 풀링을 하면 좋겠는데, 클로아즈가 전에 풀링해버린 문제일거고, 프레임에도 똑같은 문제가 있는거일거잖아요. 그죠?
   [00:56:23] 얘는 룰 정의 자체 문제예요. 만약에 현재 룰이 그렇게 되어 있다면
   [00:56:28] SpecTec의 룰이요?
   [00:56:29] 현재 SpecTec 룰 혹은 SpecTec transformed 룰
   [00:56:33] 뭐든 간에 걔가 그렇게 되어 있다면
   [00:56:38] 그건 자체의 문제고 얘는 그거 자체를 약간 좀 추정할 필요가 있는 거예요.
   [00:56:42] 아마 이 룰을 명시적으로 정의하려고 해서 잘못 정의해서 생긴 문제일 것 같은데
   [00:56:48] 지금 개념적으로 이 문제인 거죠.
   [00:56:53] 제가 다시 한번 해볼게요.
   [00:56:56] 얘는 그냥 Evaluation Context 기법의 흔한 실수인데
   [00:57:01] 예를 들어서 어떤 Context가 있고 여기에 A, B, C가 있다고 쓸게요.
   [00:57:07] 네.
   [00:57:10] 그러면 Evaluation Context는 얘는 A, B, C를 다 개선하면 A' , B' , B' , C' 이 되는 거예요.
   [00:57:21] 그래서 얘는 이제 A가 A' A' B가 A' C가 C' 이때
   [00:57:34] 그러면 뭐 아니면 OK 근데 약간 더 다시 적으면 예를 들어서 C A rest가
   [00:57:44] 이게 약간 더 정확한 모양이네요 C는 컨텍스트에요.
   [00:57:50] A'REST, IF, A, A'R 이런 룩이 있고
   [00:57:55] A, A, A 이런 룩이 있고, 다르게 룩을 적용하는 term이 F, A, B, C라고 할 때, 참고로 이거는 prime을 붙이는 거라고 할게요.
   [00:58:12] 네, F라고 적용할게요. 그러면 이 컨텍스트 룩을 잘못 적용하면, heating 룩을 잘못 적용하면 어떻게 되겠어요?
   [00:58:24] 얘를 뺀 다음에 A를 A'로 바꾸고 다시 집어넣고
   [00:58:29] 다시 뺀 다음에 B를 부풀었고 다시 집어넣고
   [00:58:32] 실을 뺀 다음에 다시 집어넣고 잘못하는 거고
   [00:58:36] 사실 제대로 했다면
   [00:58:37] 요거를 다 뺀 다음에 이 세 개를 다시 하는 대로 집어넣는 거잖아요
   [00:58:42] 지금은 heating/cooling로 메소로이드 자체의 문제가 아니라요
   [00:58:47] 이런 evaluation context를 heating/cooling로 할 때
   [00:58:52] 이 테이크 cooling 룰을 잘못 정의하면 자체가 없을 거죠.
   [00:58:59] 그래서 제 생각에는 MN은 학생이 한 가지만 해도 해결될 텐데
   [00:59:03] label cooling은
   [00:59:07] 이 스테이션이면 안 되고 일단
   [00:59:10] label cooling 룰을 하고 프레임 cooling 룰을 잘 정의하면
   [00:59:14] 그러니까 지금 사실 label cooling 룰이 적용만 안 되면 되는 거잖아요.
   [00:59:18] 그러니까 그냥 조건하면
   [00:59:20] 아니면 cooling을 할 때 label 안 하는 걸로 한꺼번에 빼도록 하는 건가?
   [00:59:23] 네 그러니까 그냥 cooling을 할 때
   [00:59:27] identifyFocus 이거 원래 있는 거거든요?
   [00:59:31] 새로 이것 때문에 만든 건 아닙니다
   [00:59:33] identifyFocus를 해가지고
   [00:59:35] 이 label 안에 실행할 게 없을 때만 쿨을 하자
   [00:59:38] 그냥 딱 이거 하나만 넣으니까 15배가 발라주시더라고요
   [00:59:41] 그건 맞는 방향인데 일단 제가 보기에 룰 자체의 문제인지 안 될 보기위해
   [00:59:45] 스펙트 룰을 보여주시겠어요?
   [00:59:47] 네 알겠습니다
   [00:59:48] SpecTec rule 자체가 잘못 정리해서 생기면 좋을 수도 있어요.
   [00:59:51] 네 여기 있습니다.
   [00:59:55] 제가 이렇게 한 이유가? 잠깐만요 어디 있어요? label 여기 있습니다. label. 아아, 그래요. 제가 아래 걸 보고 있어요. 잠깐만요. instruction에서 인스튜러셔부터.
   [00:59:56] 제가 이렇게 한 이유가
   [01:00:12] 잠깐만요. 바뀐 얘가 얘네요. 네. 맞습니다. 아 그러면 얘는 전체 instruction이 바뀌었을때로 한게 맞네요. 아 그럼 제가 잘못하고 있는 거군요.
   [01:00:24] 네, 확실히 잘못한 거군요. 여기 INSTR* 자체가 instruction i₁, i₂, i₃, i₄라고 하더라도, 이거에 따르면 여기 동시에 heating돼야 되잖아요.
   [01:00:40] 왜냐하면 지금 여기 heating되는 스타를 heating하고 있으니까.
   [01:00:45] 근데 학생이 첫번째로 heating한 게 문제네요.
   [01:00:49] 만약 학생이 첫 번째 heating시켰다면
   [01:00:53] 이 label에 있는 예를 한꺼번에 heating시키기로 바꿔야 될 것 같은데요.
   [01:01:00] 최소한 이 label 자체는.
   [01:01:01] frame도 마찬가지예요. frame도 동시에 heating되잖아요.
   [01:01:05] 그래서 학생이 모듈을 정리할 때 혹시 첫 번째 instruction을 heating시켰다면
   [01:01:10] 제가 잘못된 거예요.
   [01:01:13] SpecTec으로 이런 문제가 없었네. 난 SpecTec에서 첫 번째만 heating시키도록 적었나.
   [01:01:19] SpecTec이 이렇게 적혀있었나. i, instruction, insta.
   [01:01:26] 그 다음에 여기가 insta prime, insta 한 다음에 여기가 in 이렇게 적혀있었는데.
   [01:01:35] 생각했었거든요. 혹시? 그래서 생각해서 첫 번째 heating했다 했는데 지금 보니까 한꺼번에 heating하고 있네.
   [01:01:41] 저도 근데 한꺼번에 heating을 하게 해 놓긴 했습니다.
   [01:01:45] 아, 그건 학생이 cooling rule을 잘못 정의한 거죠? 네, 제가 cooling rule을 잘못 정의한 것 같습니다. 아니, 애초에 cooling rule의 definition이 뭐예요? heating한 애에서 더 이상 실행될 게 없을 때 cooling해야 되잖아요.
   [01:01:57] 근데 heating했음에도 불구하고 실행된 게 남아있을 때 cooling했으니까.
   [01:02:00] 아, 네. 그럼 해결됐습니다. 저는 이거를 이제 제가 계속 이것 때문에 스트레스 받았던게 뭐냐면
   [01:02:08] 뭔가 제가 방금 교수님께 말씀드린 방식으로 하는게 맞는거 같은데
   [01:02:14] 뭔가 이게 틀린 방법인가 해서 뭔가 좀 자괴감이 빠졌다 하다가.
   [01:02:18] 저와기는 학생이 기존에 했던게 틀린 방법입니다.
   [01:02:21] 아, 예. 아, 그럼 좋습니다.
   [01:02:23] 일단은 cooling 자체의 definition이
   [01:02:26] heating이 된 애가
   [01:02:28] 컴플리트 앱에 베스트한 우편이거든요
   [01:02:30] 아...
   [01:02:32] 근데 이거는
   [01:02:34] 이걸 멈추면 해야 되고
   [01:02:35] 다시 한번 솔루션을 가면
   [01:02:37] 솔루션이 약간 좀 ad hoc한 걸로 보였거든요
   [01:02:39] 솔직히 말하면
   [01:02:42] 왜냐면 쿨은 identifyFocus를 할 필요가 없어

   [01:02:42] cooling과 KResult sort

   [01:02:45] 이 콘텍스트입니다
   [01:02:47] 아! 제 말은
   [01:02:50] 쿨 자체가
   [01:02:53] 그러니까 Instruction 집합이
   [01:02:56] 그러니까 Non-proper일 때만
   [01:02:58] 그냥 이렇게만 되는 거
   [01:02:59] 그냥 sort를 써야 되는 거거든요, sort. 여기가 non-proper instruction이어야 돼요.
   [01:03:04] 그냥 심플하게
   [01:03:08] 그냥 얘를 Non-proper로 바꾸면
   [01:03:10] 그러니까 proper, non-proper의 저희가
   [01:03:12] heating될 애가 없는 애는
   [01:03:14] Non-proper라고 할게요
   [01:03:19] 그냥 왼쪽에 얘 밸려보니 Non-proper해야 돼요
   [01:03:22] simpleA, 그럼 대결이 되는 문제거든요.
   [01:03:27] 그냥 non-proper 라는 종이 자체가 더 이상 쉽게 엄두에 걸려요.
   [01:03:33] 그래서 k로 갔을 때
   [01:03:35] 그쪽을 보면 KResult, non-proper는 KResult라는 애로
   [01:03:40] 프로트로 정리하고 있거든요.
   [01:03:42] k-definition을 보셨으면
   [01:03:44] 특히 제가 초창에 줬던 그 mode 쪽 definition을 보셨으면
   [01:03:47] k의 subsort로 KProper하고 KResult가 있어요.
   [01:03:51] value는 KResult의 subsort고, 참고로. 그다음에 proper expression 이런 애들은 KProper의 subsort고요.
   [01:04:03] 그다음에 직관적으로 KResult의 뜻은 KResult에는 더 이상 heating될 수 있는 게 없는 거예요. [일부 불확실] KResult의 맨 왼쪽은 더 이상 heating될 게 없어요. KProper는 직관적으로 맨 왼쪽에 heating될 게 있습니다.
   [01:04:23] 얘가 예를 들면 KResult의 subsort면, subsort일 때만 cooling을 시켜야 되거든요. 그래서 그냥 subsort만 잘 정의한 다음에 얘가 KResult의 subsort가 되기만 하면 돼요. 그럼 이 condition 필요 없어요.
   [01:04:41] 그럼 이 조건 필요 없어요.
   [01:04:43] 아 알겠습니다.
   [01:04:45] 이렇게 하니까 일단 인터프리터급으로 빨라졌고
   [01:04:48] 그다음에 이제 그 n이 커져도 스텝당.
   [01:04:51] 피보나치에서 피보나치의 N이 커진다 해도 스텝당 시간이 거의 일정합니다
   [01:04:56] 네 그러니까요 제가 제대로 했을 때 발생해야 된다는 큰 회 정확히 입어 오고
   [01:05:01] 풀링불들이 잘못적인 게 있어서
   [01:05:03] 뭔가 에펙트가 안 나오고 있던 거잖아요
   [01:05:04] 네
   [01:05:06] 아 네 감사합니다
   [01:05:07] 그리고 여기는 SORT 기반으로 약간 수정하세요
   [01:05:10] 이건 약간 좀 ad hoc한 컨디션이에요
   [01:05:11] 네 알겠습니다
   [01:05:13] 그리고 이제 마지막인데
   [01:05:15] 10분 만에 끝내겠습니다 교수님
   [01:05:17] 그 뭐냐면은

   [01:05:19] identifyFocus와 proper / non-proper instruction list

   [01:05:19] 저희가 지금 identifyFocus 인자를 instruction 하나로 봤는데요
   [01:05:25] 통제로
   [01:05:26] 여기서 이제 AU
   [01:05:28] identifyFocus를 Maude가 호출할 때마다
   [01:05:30] LHS에다가 AU matching으로 자를 위치를 다 시도를 하니까
   [01:05:35] 오래 걸리는 문제가 있더라고요
   [01:05:38] 이것도 제 생각에는 identifyFocus
   [01:05:40] definition 잘못해서 승기 문제라고 생각하는데
   [01:05:42] 그래서
   [01:05:43] proper를
   [01:05:43] 그래서 지금 이제 하태 약간 부셨겠지만
   [01:05:47] 원래 이 Maude나 K로 정의한 이 Semantics가
   [01:05:52] 3대 2 한 15년 정도 연구를 합쳐서는 모드만 보면 더 됐고요.
   [01:05:57] 한 20년 정도, 25년 정도 됐고요.
   [01:05:59] 더 됐나? 30년 정도 됐고요. 30년까지는 안 돼.
   [01:06:03] 그쵸?
   [01:06:05] 그래서 이제 거기가 이미 어느 정도 프로그램이 됐어요. 어떻게 뭐가 프로그램이 됐냐면, IL AST, NOSI, Symmetrix 자체는, Computation이 실제의 구현체 가깝게 빠르다.
   [01:06:19] 요새 구현체험을 하는 이유는 뭐냐면
   [01:06:25] C 언어나 어셈블리 언어로 짠 것보다 빠를 수는 없죠. overhead 때문에.
   [01:06:30] 근데 그런 거를 amortize 했을 때
   [01:06:34] 그냥 rewriting만 본다면 그 자체는 구현체험으로 빠르다.
   [01:06:40] 라는 건 사실은 이미 푸른 것 같애고요.
   [01:06:45] 그런 측면에서 이제 우리가 제대로 했었으면
   [01:06:49] 포스트한 스펙트러로 돼야 된다는 거죠.
   [01:06:52] 그래서 그런 걸 갈 수 있었을 때 학생한테
   [01:06:54] 되게 느리다고 그랬어요. 표현한 제가.
   [01:06:56] 아 뭔가 좀 잘 된 게 있다. 라고 얘기를 했던 거죠. 항상.
   [01:07:00] 그래서 이제
   [01:07:03] 가장 학생이 느리다고 했던 이슈가
   [01:07:05] 사실 옵티미지에서 필요했던 게 아니라 그냥
   [01:07:09] 퀼퀸, 아니 프레임 로지 잘못 종이가 되었던 거였었잖아요.
   [01:07:12] 심플한 거.
   [01:07:14] 그랬더니 예측한 대로 됐잖아요.
   [01:07:19] 오케이. 자 그래서 여기도 마찬가지인 거예요.
   [01:07:22] 이제 기본적으로 학생이 얘기하면 identifyFocus 키티에 대한 거니까
   [01:07:26] heating 자체가 뭔가 좀 1년 전 때 컴퓨터에 있다는 거는
   [01:07:31] 거기에 뭔가 기존 방법론에서 다 뭔가 커버를 하고 있는 테크닉인데
   [01:07:36] 그런 기존 방법론이 커버 적용이 안 돼서
   [01:07:38] 지금 여기 크다. 라는 거고요. 그냥 심플하게.
   [01:07:41] 자 그래서 다시 한번 보여주시겠어요?
   [01:07:43] identifyFocus 자체는 일반적으로 문제가 없는데
   [01:07:46] 사실 현재 저희 identifyFocus의 스페시피한 폼이 문제일 것 같은데
   [01:07:50] 네
   [01:07:51] 그 스페시피한 폼이 어떤 폼이에요? 정확하게?
   [01:07:54] 그게 좀 이상해가서 하는 게 문제일 것 같은데
   [01:07:56] 지금 이거 자체는 제가 본에 아무 문제가 없거든요?
   [01:07:59] 네
   [01:08:00] 제 말은 이 identifyFocus의 definition이 문제일 것 같아요
   [01:08:03] 아! 뭐 이렇게 되어 있습니다. 여기 하나 예시를 한 개 정도만 가지고 오긴 했는데 다 이런 느낌으로 되어 있습니다.
   [01:08:10] 아이고 아이고. 아 오케이. 그러면 여기에 우리가 이미 얘기했던 문제가 있는 거네요. 지금 어떤 리스트가 있을 때 매처가 비타비스트한 상황에서 유니크한 게 아니라
   [01:08:24] 맨처가 오디터로 있어야지 항상 문제인거고
   [01:08:28] 근데 솔루션 여기가 proper화되지 않아요?
   [01:08:31] 얘가 proper하면 유익하지 않아요?
   [01:08:33] 네 딱 그래서 제 솔루션이 딱 그겁니다
   [01:08:35] 그냥 이러고 proper로 두면 끝난다
   [01:08:37] 를 교수님한테 말씀을 여쭤보고 싶어요
   [01:08:40] 네 맞는 방향이고요 그렇게 좋습니다
   [01:08:43] 사실 우리가 얘기한 방향이 하잖아요
   [01:08:45] 네
   [01:08:46] 근데 사실 한 가지 약간 좀 애력한 게 하나 있어요
   [01:08:51] 학생이 정확하게 사실은 추바생 배경을 쓸 필요가 없거든요.
   [01:08:55] 아까 전에 제가 이제 어느 정도 정리가 된 것 같으니까 얘기할게요.
   [01:08:59] 네.
   [01:09:00] 아까 전에 컨텍스트를 보여주시겠어요?
   [01:09:02] SpecTec 롤을 말씀하시나요?
   [01:09:04] 아니요 모듈이요. 선생님 모듈을.
   [01:09:08] 여기 있습니다. 일단 이게 지금 현재 상태입니다.
   [01:09:10] 네. 저 뭐지?
   [01:09:13] 컨텍스트.
   [01:09:15] 무슨 컨텍스트를 혹시?
   [01:09:18] 여기에 뭔가 proper를 쓰기 위해서
   [01:09:24] 뭐 proper가 하나 있었던 얘기가 있었던 것 같아요.
   [01:09:29] t가 적혀있는 그거.
   [01:09:30] 그거 슬라이드에..
   [01:09:33] 아.. 죄송합니다.
   [01:09:36] 한 가지만 더 했으면 좋을 거에요.
   [01:09:40] 얘 사실은 이게 아니라요.
   [01:09:43] 그냥 PINSTI이라는 variable 하나를 적도로 가려야 하는 깔끔하거든요.
   [01:09:51] PINSTRI.
   [01:09:52] 그러니까 지금 proper instruction.
   [01:09:55] 그러니까 지금 KProper의 subsort로 있잖아요.
   [01:10:01] subsort로, 지금 이렇게 list of computation, list of instruction이 K의 subsort인 거잖아요. 지금 K의 subsort로 list of instruction이 있는 거죠. 맞죠?
   [01:10:17] 네.
   [01:10:21] 이거 맞나요? 지금?
   [01:10:23] 아, 네.
   [01:10:24] 근데 사실 K에는 두 가지 subsort가 있단 말이에요. KProper하고 KResult요.
   [01:10:34] 지금 현재 문제는 list of instruction 둘 중에 하나로 구분되는 게 지금 없어.
   [01:10:41] 지금 사실은 모든 n로 구분돼야 되거든요. 그래서 학생이 사실 해야 되는 거는
   [01:10:47] KResult의 subsort인 list of instruction이 있어야 되고, KProper의 subsort인 list of instruction이 있어야 되는데.
   [01:10:56] 그럼 딱 보면 어떤 List of Instruction이
   [01:10:59] KResult에 subsort라는 건 뭐겠어요?
   [01:11:02] 첫 번째 애가
   [01:11:03] By definition KResult에 subsort라는 거는
   [01:11:06] 딱 이 cooling이나 이런 추가적인 게 있지 않나요?
   [01:11:09] Backform에서는 더 이상 heating이란을 할 수 있는 게 없는 거잖아요
   [01:11:14] 그래서 어떠한 List of Instruction이
   [01:11:17] KResult에 subsort라는 건 뭐예요?
   [01:11:20] 그 리스트의 head가 value면 KResult에 해당할 거죠. 그다음 리스트의 head가 KProper면 KProper의 subsort가 되는 거죠.
   [01:11:34] 그죠? 그래서 뭔가 proper-list하고 value-list,
   [01:11:44] 어떻게 얘기만 붙일까요?
   [01:11:50] 지금 제 생각에는 list.
   [01:11:52] 액이라고 적을게요.
   [01:11:55] instruction의 subsort로 ProperList하고 ValueList, 아니, ValueList는 아닌데 ValueList는 아닌데 뭐라고 해야 되지?
   [01:12:14] 학생이 헷갈릴까봐.
   [01:12:15] 리스트에 instruction이 있는데
   [01:12:22] 얘는 그냥
   [01:12:25] 그래서 KProper랑 KResult는 K의 subsort고, 이 list of instruction은 K의 subsort지만 list of instruction 자체는 KProper도 KResult도 아니잖아요.
   [01:12:35] 그다음에
   [01:12:36] 그냥 non-proper라고 적을게요.
   [01:12:37] non-proper 리스트.
   [01:12:40] 얘는 첫 번째 엘레멘트가 proper 아니라는 뜻이죠.
   [01:12:44] 그 다음에 KProper가 있고요.
   [01:12:49] KResult가 있고
   [01:12:58] k가 있고
   [01:13:01] 그래서 KProper는 KResult는 K의 subsort고
   [01:13:05] 이 리스트 오브 instruction은 K의 subsort지만
   [01:13:08] 리스트 오브 instruction 자체는 KProper도 KResult도 아니잖아요.
   [01:13:12] 네. 뭐.. 저.. 저.. 저.. 말이..
   [01:13:15] 그러니까 리스트.. 이게 sort structure고요.
   [01:13:18] 네.
   [01:13:19] List of Instruction은 K의 subsort잖아요.
   [01:13:22] 네네.
   [01:13:23] 근데 Prop나 Value의 subsort라고 할 수는 없죠.
   [01:13:26] Result의 subsort라고 할 수는 없죠.
   [01:13:27] 네.
   [01:13:28] 왜냐하면 List of Instruction 중에서
   [01:13:31] heating이 되는 애도 포함하고 heating이 될 수 없는 애도 포함하기 때문에.
   [01:13:34] 네.
   [01:13:35] 그래서 list of instruction에 두 개의 subsort가 있는데, proper list는 첫 번째 element가 proper이고, non-proper list는 첫 번째 element가 result인 거예요. 그럼 얘는 정확하게 disjoint하죠.
   [01:13:46] 그럼 얘는 정확하게 disjoint하죠.
   [01:13:48] 그다음에 proper list는 KProper의 subsort고, non-proper list는 KResult의 subsort인 거죠.
   [01:13:58] 이것만 정리하면 지금 얘가 다시 깔끔해지거든요, 참고로.
   [01:14:03] 그 다음에 이제...
   [01:14:18] 여보세요? 잠깐만요.
   [01:14:25] Q. 제가 적은.. 그거 보시겠어요? 최선?
   [01:14:38] 네. 확인하고 있습니다.
   [01:14:40] 그 다음에 그 definition 이런 느낌이 가야 되는 거죠.
   [01:14:45] 기존 리스트 컨스트럭터가 있을 테고
   [01:14:48] 기존 리스트 컨스트럭터는 전원 버릴 거잖아요.
   [01:14:52] 아 혹시 얘가 적 스탑 포지션인가요? 세미코럼 같은 거 있나요?
   [01:14:57] 세미코럼 같은 거 없습니다.
   [01:14:59] 적 스탑 포지션이죠.
   [01:15:07] 그래서 이런 느낌. 첫 번째 element가 proper면 proper 리스트고
   [01:15:10] 첫 번째 result가, 첫 번째 element가 리스트는 no proper 리스트고
   [01:15:16] 약간 no partial이라는 거는 proper 리스트는 proper의 센션이 아니라 리스트가 아니라
   [01:15:21] 첫 번째 엘레벨 잡아요.
   [01:15:22] 아 네.
   [01:15:25] 그렇게 해서 하면
   [01:15:27] 여기가 그냥 키 인스턴션 밀려면 되기 때문에
   [01:15:31] 뭔가 밀려면 밀려면 하나로만
   [01:15:35] 그게 굉장히 다른 거죠.
   [01:15:42] 그것만 추가로 하면 좋지 않을까.
   [01:15:44] 이거 학생이 다른 거 열심히 하고 있는데
   [01:15:46] 헷갈리게 할까 봐 얘기 안 했었거든요. 지금까지는.
   [01:15:49] 네.
   [01:15:51] 한번 생각.. 한번 봐보겠습니다
   [01:15:55] 네
   [01:15:56] 그 그것까지 하고
   [01:15:58] 방금 해서 피자 놓치고 이러면
   [01:16:01] baseline은 좀 된 것 같은데?
   [01:16:03] 네, 저도 그렇게 생각합니다.
   [01:16:05] 더 있나요? 그최도?
   [01:16:08] 아니요, 이제 이슈...
   [01:16:09] 아, 이제 끝났습니다. 오늘 내용은.
   [01:16:12] 오케이, 그러면 지금 많은 거 다 하면
   [01:16:13] 우리가 한 정의만으로도 저기...
   [01:16:16] 빠른 거잖아요.
   [01:16:17] 네.
   [01:16:19] 근데 뒤에 불편한 거 더 있다고 해서 본 것 같은데, 그건 뭐죠?
   [01:16:22] 아, 그게 이건...
   [01:16:23] 이거 identify focus 얘기였습니다.
   [01:16:25] 이거 proper 쓰는 거.
   [01:16:27] 네.
   [01:16:32] 끝났습니다.
   [01:16:33] 네, 그것까지 하면 더 빠르다니까? 아니면
   [01:16:35] 그래서 이미
   [01:16:37] 이미 뭐죠?
   [01:16:38] 인터프레터가 빠르다는 얘기
   [01:16:39] 이것까지 한다는 건가요?
   [01:16:41] 아, 네. 이것까지 하면
   [01:16:42] 인터프레터랑 비슷할 것 같습니다.

   [01:16:43] baseline 프로파일링과 condition failure

   [01:16:46] 아, 지금은
   [01:16:47] 제가 보기에는 여전히 그러면
   [01:16:48] 이슈가 있을 것 같습니다.
   [01:16:49] 아니, 그니까 오늘 말한 거를 다 적용하면
   [01:16:52] 인터프레터랑 비슷할 것 같습니다
   [01:16:54] 근데 왜 그러냐면
   [01:16:55] 제가 여전히 그때 얘기했던
   [01:16:58] 그런 컨디션 페이저라든지
   [01:17:01] 스톱된 게 있는지
   [01:17:02] 한국의 필요는 있어요?
   [01:17:03] 이런 줄 알아요?
   [01:17:03] 아 한번 하고
   [01:17:05] 다시 확인을 해보겠는데
   [01:17:06] 일단 제가 다시 확인을 해봤는데
   [01:17:08] 프로토타입으로 대충 해보고
   [01:17:10] 없기는 없었습니다
   [01:17:13] 아 그래요?
   [01:17:14] 왜냐면 제가 인지한 거
   [01:17:15] 유성영이랑 얘기했을 때
   [01:17:17] 네
   [01:17:19] 그걸로 더 빨라야 되는 거
   [01:17:20] 이렇게 제대로 했을 때.
   [01:17:23] 카이스트 학생이 애교파악을 하고 있었던 거고
   [01:17:27] 그렇게 했을 때 더 빠르다고 했었거든요.
   [01:17:32] 제 생각에는 우리 방법을 제대로 하면 더 빨라져요.
   [01:17:36] 제가 또 놓친 게 있는지
   [01:17:38] baseline을 마무리하기 전에 다시 한번 확인해 보겠습니다.
   [01:17:42] 그래서 그걸 한번 해보시고
   [01:17:43] 그 다음에 이제 그러면 baseline이 된 거고요.
   [01:17:46] 그 다음은 사실 한 가지 더 있긴 하죠.
   [01:17:49] 프로파일링을 통한 low-level optimization을 여기까지 더할 수 있을 것 같아요.
   [01:17:52] 여기까지 오비어선트 클리어팅이 존재하는데요.
   [01:17:56] 네.
   [01:17:58] 네. 좋습니다.
   [01:18:00] 근데 아마 뭐가 없을 것 같긴 합니다. 왜냐하면 이게 제가 막 프로파일 이런 걸로 한 게 아니라 진짜 한 스텝 한 스텝 따라가면서 노트에 쓰면서 봤거든요.
   [01:18:13] 아 그래요? 네. 근데 약간 큰 프로그램 봤을 때 컨디션, 근데 아 오히려 한 스텝 한 스텝 봤을 때 오히려 컨디션 갔을 때 따라갔어요? 컨디션까지?
   [01:18:24] 네.
   [01:18:26] 아 뭐 condition failure이 있기는 했는데
   [01:18:30] 그..
   [01:18:30] 네 그러니까 제 말은 그 condition failure이 발생한
   [01:18:32] 그 모든 케이스를 한번 다 얘기하고 싶어서 한 번.
   [01:18:34] 아 그거는 이제 한번 제가 다시 제대로 봐보겠습니다.
   [01:18:38] 네. 왜냐하면 제 생각에는
   [01:18:39] 모든 condition failure을 대부분 다 없앨 수 있거든요.
   [01:18:44] 그 혹시 생각나는 condition failure이 있어요?
   [01:18:46] Step-pure. identifyStepPure라는 앤데요.
   [01:18:50] 잠시.. 혹시 한 30초만 기다려주실 수 있나요?
   [01:18:53] 네
   [01:19:12] 어떤 애들이냐면요
   [01:19:15] 이런 애들입니다
   [01:19:18] 그러니까
   [01:19:19] 어...
   [01:19:23] 이거, 이거를 보여드려야 될 것 같은데...
   [01:19:32] 이제...
   [01:19:37] 그 Step-pure...
   [01:19:39] 그니까 Step-pure에서 heating을 진행할 때
   [01:19:41] 그 이 instruction이
   [01:19:43] 이 퓨어의 포커스의 후보인지 보는 건데요
   [01:19:49] Step-pure를 적용할 수 있는 NG 보는 건데요
   [01:19:55] Step-pure는 룰이 하나밖에 없지 않았어요? 그렇죠. 아, Step-pure 하위 룰을 혹시 말씀하시는 건가요? 네네. 알겠습니다. 굉장히 많습니다.
   [01:20:06] 아 그래요? 아 그 딱히 예제로 보여주면 한정밖에 없어서. 아 네네. 이게 지금 여기 아래에 있는 변환기가 생성한 건데 이게 다 Step-pure 관련입니다. 아 맞네.
   [01:20:15] 뭐 하여튼 이거를 페일 하긴 하는 건데
   [01:20:20] 이거가 그래서 프로파일링에는 좀 많이 뜨더라고요
   [01:20:24] 그래서 제가 이거를 손으로 다 지워보고 실험을 해보긴 했는데
   [01:20:28] 뭐..
   [01:20:28] 근데 이게..
   [01:20:29] 한 5%?
   [01:20:30] 5%밖에 안..
   [01:20:32] 네?
   [01:20:32] 예를 들어서 퓨하고 스텝은 다른 거잖아요?
   [01:20:35] 네네네
   [01:20:35] Step-pure하고 스텝은 같은 거가 다른 건가?
   [01:20:37] 아니 그러니까..
   [01:20:40] 예를 들어서..
   [01:20:43] 어.. 예를 들어서 step
   [01:20:48] 3, 2, add가 있으면은
   [01:20:50] 이거를 이제 step pure에다가 넘겨가지고
   [01:20:55] 얘가 이제 step pure가 진짜 계산을 하고
   [01:21:00] 이제 5를 뱉는 거죠
   [01:21:03] 아 잠깐만요
   [01:21:04] step pure..
   [01:21:05] SpecTec에 step pure를 보여주시겠어요?
   [01:21:07] 좀 헷갈리면서
   [01:21:07] 아 네 잠시만요
   [01:21:09] 왜냐하면 SpecTec에 step도 있고 step pure도 있어서 좀 헷갈리네요
   [01:21:13] 뭐지?
   [01:21:14] 아 어... 일단 일단 이거를 보시면 됩니다.
   [01:21:18] 그러니까 Step 아래에 퓨어라는 뜻이고요.
   [01:21:21] 예.
   [01:21:22] 근데 이 Step-pure로 시작된 룰이 많아요? Step 아니었어요?
   [01:21:28] 아니요 아니요. 다 그러니까 Step으로 시작이 되고 Step-pure로 넘깁니다.
   [01:21:32] 어 실제 스펙트 코드를 다시 보여드리면
   [01:21:36] 여기...
   [01:21:40] 이렇게 정의가 돼 있고
   [01:21:42] 그리고 여기 아래에 Step-pure가 다 이렇게 정해져 있죠.
   [01:21:46] 이런 식으로.
   [01:21:48] 엄청 많습니다.
   [01:21:50] 아 근데 예를 들어서 애들을 실제로 시행하는 Step-pure였어요? 스텝이 아니라요?
   [01:21:54] 네. Step-pure랑 Step-read 이렇게 두 개입니다.
   [01:21:58] 아 그래요?
   [01:21:59] 네.
   [01:22:00] 좀 이상한 게 있네?
   [01:22:02] 왜 그냥 Step을 안 한다고?
   [01:22:04] 아 그러면...
   [01:22:04] 이게, 그러니까, Step-pure는 그 앞에 있는 스토어를 안 읽어도 되고요.
   [01:22:10] 그 다음에 Step-read는 스토어를 읽어야 돼가지고 앞에 있는 Z를.
   [01:22:15] 그래가지고 이렇게 하는 것 같습니다.
   [01:22:17] 아, 잠깐만요.
   [01:22:19] 지금 이 Step, 룬을 보면 Step-pure는
   [01:22:25] 프레임이 필요 없는거죠? 프레임이 필요 없는거고?
   [01:22:30] 네네.
   [01:22:33] 그러면 사실 여기는 약간 좀 오키미디가 가는 파트가 있겠네요. 다시 한번 위로 올려보시겠어요?
   [01:22:40] 아 이거 말씀하시는거에요. 모드 코드요.
   [01:22:44] 아 뭐..
   [01:22:45] 그냥 기본.. 잠깐만요.
   [01:22:47] 그냥 기본적으로 이제 얘는..
   [01:22:49] 오케이 이 파트에.. 잠깐만요.
   [01:22:52] 잠깐만요.
   [01:22:53] 뭐..
   [01:22:54] 1분만 이따 볼게요. 잠시만요. 화살이 좀 더..
   [01:22:56] 아 네 알겠습니다.
   [01:22:57] [뚜렷한 발화 없음, 01:24:50까지]
   [01:24:50] 네, 교수님. 결국 포인트는 [Step-pure·Step-read로 들림] 이런 애는 그냥 instruction을 구분하는 거네요. 네. 그런 의미에서 사실 이제 만약에 이거 optimizer에서 한다면 [Step-pure·Step-read로 들림]는 그냥 없는 거네요. 그죠? 원칙적으로는. 없다는 게 어떤 의미인지 알 수 있을까요? 없다는 게 굳이 구현할 필요가 없는 step인 거죠.
   [01:25:14] instruction이 Step 2에 해당되면 벤직호트하고 변체로 구현했을 거지.
   [01:25:20] 지금 좀 heating/cooling을 반복하지는 않았겠네요.
   [01:25:24] 여기가 우리가 전에 얘기했던 partial evaluation 포인트인거죠.

   [01:25:24] Technique B와 Step-pure의 partial evaluation

   [01:25:27] 그러니까 지금 모든 스텝 룰,
   [01:25:30] 퓨어 파트를 partial evaluation 해버리면 개념적으로
   [01:25:34] Step-pure는 Step-read는 heating/cooling 룰 자체를 할 필요가 없거든요.
   [01:25:39] 그러지 않게 작성해서 답답하도.
   [01:25:41] 네 근데 baseline에서 그걸 해도 되나요?
   [01:25:44] 아니 그 제 말은 제가 다시 한번 얘기할게요.
   [01:25:46] partial evaluation도 이상한 걸 하는 게 아니라
   [01:25:50] 얘는 주어진 모드 룰들이 있어요.
   [01:25:53] 네.
   [01:25:55] 모든 룰들이 Equivalent한 모드를 만드는 거예요. 그래서 제가 얘기한 모든 스텝은 펀더멘탈한 퀄리티 이상 보정된 테크닉만 얘기하고 있는 거예요. 학생한테.
   [01:26:07] 그래서 Partial Evaluation이라는 것은 뭔가 ad hoc한 그런 테크닉이 아니라 Equivalent는 obvious computation을 실행해서 Equivalent 룰로 얻는 거고,
   [01:26:19] 학생이 이미 손으로 partial evaluation을 조금씩 했잖아요.
   [01:26:23] substitution을 한 다음에 룰컨디션을 지웠다면 지운 것 자체가
   [01:26:26] 룰컨디션을 partial evaluation을 한 다음에 지운 것입니다.
   [01:26:28] 투르니까. 오프스니까.
   [01:26:31] 퍼스라면 룰 자체를 지워도 되고.
   [01:26:36] 그래서 제 생각에는 이 baseline이 끝난 다음에 다음 스텝은
   [01:26:39] partial evaluation으로
   [01:26:41] partial evaluation 라이프 테크닉으로
   [01:26:45] 굉장히 개선될 수 있는 테크닉 계열을 탐색하는 거고요.
   [01:26:50] 전 처음에는 heating/cooling도 그 뭐지? 아까 컨텍스트 그거 있잖아요.
   [01:26:55] 그것도 거기에 해당된다고 생각했었는데
   [01:26:57] 저희가 얘기했던 Technique B를 얘기해요. Technique B.
   [01:27:02] A에나 B였네요.
   [01:27:03] Technique B.
   [01:27:05] 네, Technique B 계열이고요. 참고로.
   [01:27:08] Technique B 계열이 사실 partial evaluation 계열이거든요. 근데 지금 보니까 heating, context에, 저번에 학생이 얘기했던 technique은 [B/D 발음 불확실]가 필요 없고, 사실은. 아, 그렇죠? 근데 [B/D 발음 불확실]가 필요하면 좋아지는 게 당연히 있고, 정확히 이 pure가 딱 그거라는 생각이 드는 겁니다. 아, 그럼 한번 hint를 줘서 제가 설계를 해 볼까요? 그러니까 기본적으로 partial evaluation이 무엇인지만 보시면 되는 거고요.
   [01:27:40] 그러니까 지금 그 Step 룰이 있을 때
   [01:27:45] Step라고 Step 퓨를 같이 볼까요?
   [01:27:47] 제 생각에 Step-pure는
   [01:27:50] 뭘 같이 보셔야 하시죠?
   [01:27:52] Step-pure는 이 Partial Evaluation이 가능하다는 얘기죠.
   [01:27:55] 그러니까 Step-pure를 생각하는 요 룰이요. Step에 퓨어는.
   [01:27:59] Step 슬래시 퓨어요. 한번 가보시겠어요?
   [01:28:01] 이거 말씀하시는 건가요?
   [01:28:05] 네, 그러니까 Step-pure는 identifyFocusPure를 한 다음에 밖으로 빼내는데, 얘는 룰이 어떤 형태일 때고, 그죠?
   [01:28:17] 그래서 기본적으로 론 디테일이 있는 것도 아니니까
   [01:28:28] 뭐냐, 사실은 일단 학생에게 이런 걸 해보면 되는 건데
   [01:28:37] 그냥 REW 한 다음에
   [01:28:40] 이 Step-pure hit을 실행하...
   [01:28:43] stepRule까지 실행하지 말고
   [01:28:44] Step-pure hit까지 하면...
   [01:28:50] 실행되는 거?
   [01:28:54] 어...
   [01:28:56] 그러니까 Z는 말하면
   [01:28:59] 개념적으로 Step-pure의 hitting 클루를 제거하는 거.
   [01:29:02] Step-pure의 hitting 클루를 제거하고
   [01:29:05] 기존의 룰들을, 기억하실지 모르겠지만 전에, 자유성어 사용이 정의했던 룰 형태 기억나요?
   [01:29:17] Equation으로 했었죠.
   [01:29:19] 아 그랬나요? Add 같은 룰에도 프레임이 붙어 있었잖아요.
   [01:29:26] 그 Add 같은 룰도 Frame 한 다음에 Value1, Value2 Add면 Frame 한 다음에 C, V1, V2가 되고
   [01:29:46] 이런 식으로 병행했었잖아요.
   [01:29:48] 이거 말씀하시는 건가요? 이거 혹시?
   [01:29:51] 네네네. 여기 있네요. Add.
   [01:29:53] 그러니까 말하면 스텝 룩이라 하더라도 스텝표인 애들도 사실 얘가 다 있는 거잖아요.
   [01:29:55] 스태프표인 애들도 사실 다 있는거잖아요. 근데 얘가 사실 어떤거에 좀 솔직히 얘기하면 사실 실제 스펙트에서는 얘를 히킹한 다음에 개발을 얻고 얘를 cooling해서 이런 폰이 되는거잖아요. 맞죠? 바꿔 말하면, Partial Evaluation Step-pure를 하면 이 룰이 나오는 거죠.
   [01:30:27] 음...
   [01:30:28] 네, 이해됐습니다.
   [01:30:30] 그래서 이제 아까 전에 그 스텝 쇼, 스텝 쇼 한 번 봐보시겠어요?
   [01:30:40] 아까… 이겁니다. [일부 불확실]
   [01:30:51] 아, 그렇구나.
   [01:30:53] SpecTec rule이에요.
   [01:30:56] 아 SpecTec rule이요.
   [01:31:02] Step-pure가 하는 거는 그냥
   [01:31:06] 사실 트랜스폰 레벨의 상태가 날 것 같긴 한데
   [01:31:11] 그냥
   [01:31:14] 모든 퓨어룸이 이렇게
   [01:31:17] 이 지가 붙어 있었으면
   [01:31:22] 이 퓨어는 그냥 이 지 만 삭제해주고 하는 거잖아요.
   [01:31:26] 네.
   [01:31:30] 그래서 제가 보기에 이거를
   [01:31:33] 뭐 처리하는 것들을 하면 좀 낫지 않을까 그런 생각이 들긴 한데
   [01:31:37] 뭐 보세요.
   [01:31:38] 그럼 제가 생각해 보겠습니다.
   [01:31:40] 뭐 그냥 다음 단계인 거죠. 뭐 피셔린 건 아니긴 한데
   [01:31:43] 네.
   [01:31:44] 그래서 지금 오케이 제가 룰condition failure에 하나는 Step-pure Step-read 걸렸는데
   [01:31:49] 네 근데 뭐 시간이 엄청 크진 않습니다 한 5%
   [01:31:53] 아 그래요? 네
   [01:31:55] 그래서 제가 도대체 왜 이렇게 시간이 큰가 좀 클로드한테 물어봤는데 다 믿으면 안되겠지만 일단 클로드 말로는 그...
   [01:32:08] 허선이 많이 알려주실게요.
   [01:32:09] 그 여기... 이... 그니까 저희 드라이버가 이렇게 실제로 실행을 하는데 이 컨피그를 여기에 맨 처음에 이그재그로 넣고 그 다음에 Step을 실행해서 결과를 받고 그 다음에 이그재그로 넘기는데
   [01:32:24] 여기에 이제 rewrite condition이 있어가지고 느리다 이렇게 얘기를 하긴 하더라고요.
   [01:32:29] 그거랑 그냥 헛소리에요.
   [01:32:30] 아 알겠.
   [01:32:31] 왜냐면 세 가지 팩트가 섞여 있는 건데
   [01:32:34] 일반적으로 모드의 FH나 이런 거 보면
   [01:32:38] 논문 같은데 보면 rewrite condition이 느리다.
   [01:32:41] 상대적으로.
   [01:32:42] 컨디션이 느리다.
   [01:32:44] 메모품이 되는데 그런 것들.
   [01:32:46] 그 날리즌이 섞여 있고요.
   [01:32:47] 네.
   [01:32:48] 그런 날리즌이 그냥 무질성적으로 적용한 겁니다.
   [01:32:50] 참고로.
   [01:32:52] 그런 뭐라고 해야 되지? 굉장히 인터넷에 정보들이 많지 않은 그런 데에서는 클라우드나 애니플로 도움이 안 되는 거에요.
   [01:33:04] 그것 때문이 아니고요. 컨디션 세익이 많아서. 그러니까 그것도 얘를 룰로 안 하면 더 줄어들지 않겠지. 그건 사실인데.
   [01:33:16] 그것 자체로 늘어지는 거는 아까 학생이 얘기했던
   [01:33:19] Step-pure Step Read 그거 할 수 있죠?
   [01:33:23] 그거는 더 적어요, 솔직히 얘기하면.
   [01:33:25] 진짜 0.5% 정도.
   [01:33:28] 그래서 그것 때문에 그런 거는 아니고
   [01:33:32] 바꿔 말하면 뭐냐면
   [01:33:34] Step을 진짜 Deterministic 하면 퍼포먼스가 똑같아요.
   [01:33:38] Step이 Deterministic 하지 않으면 퍼포먼스가 늘고.
   [01:33:41] 그래서 이제 뭐 오케이.
   [01:33:43] 일만의 약간의 참인 경우는 있긴 한데
   [01:33:48] 우리가 이미 다 얘기를 한 거라서
   [01:33:50] 얘가 느려지는 경우는
   [01:33:52] 스텝 C가 룬디터미스티에서 결과가 여러 개일 때야.
   [01:33:55] 결과가 여러 가지거나, 패스가 여러 가지. 그럴 때는 속도가 느려지고, Step, ctxt-rc, ctxt-rc, 컴퓨터의 경로를 하려면요. 퍼포먼스와 똑같아요.
   [01:34:09] 그래서 이제 다행히 1WC, 이런 걸 없애야 된다고 사람들이 많이 하는 거는 많은 경우에 경로가 여러 개라서 거의 무조건 느리게 만들어서 그런 거지.
   [01:34:19] 근데 우리 세팅에서는 그건 아니고요.
   [01:34:23] 그래서 우리 세팅에서 가장 중요한 건 뭐겠어요?
   [01:34:26] 스텝 C에서 시트로 가는 경로가 하나라도 되도록 만들기는 게 가장 중요하겠죠.
   [01:34:30] 네 맞습니다.
   [01:34:32] 근데 그거 학생이 대부분 됐다고 그러지 않았나?
   [01:34:34] 근데 여자면 그걸 한번 봤으면 좋겠다는 거구나.
   [01:34:36] 네 근데 아마 교재 말대로 그 룰페일 말고 그냥
   [01:34:40] 일반 condition failure이 아까 방금 말씀드린 스텝 프로 같은 게 좀 있는 거 같은데
   [01:34:47] 제가 그걸 이제 다시 조사, 전수조사 해가지고 좀 말씀드리겠습니다.
   [01:34:52] 네, 그 condition failure에서 피할 수 없는 게 있고 있는 게 있는데
   [01:34:57] 이제 피할 수 있는 것들 전부 다 피하면
   [01:35:00] 퍼포먼스가 훨씬 더 나아서 인터페이터가 빨라지긴 할 거예요.
   [01:35:03] 네, 알겠습니다.

   [01:35:08] P4-SpecTec와 실행 의미론

   [01:35:08] 물론 이제 지금 이게 이 방법론이 지금 P4 왔으면
   [01:35:13] 저게 불가능한 것 같다, 걱정했던 것 같은데 너무 달라가지고.
   [01:35:16] 저희 방법론이요?
   [01:35:18] 학생이 일단 P4와 Wasm 모양이 완전히 다르가지고
   [01:35:22] 아 그거는 이제 방법론 자체는 당연히 적용이 되고요. 제 생각에는
   [01:35:29] 그 이제 제가 말씀드린 건
   [01:35:31] 뭐 근데 학생이 룰이 type checking 룰가 있다고 그러지 않았어요? 전부 다?
   [01:35:35] 아니요? 저는 type checking 룰은 아예 고려 안하고 있어가지고
   [01:35:37] 아 예 맞습니다. 그래서 근데 제가 type checking 룰 몇 개를
   [01:35:43] equation으로 변환을 하는 게 있긴 있어가지고
   [01:35:47] 네 근데 P4-SpecTec는 전부 다 모든
   [01:35:51] 타이트 스페이티룰로 정해져 있나요?
   [01:35:54] 뭐 그렇게 확인했습니다, 저는. evaluation 얘기가 없어요? 아, type checking rule도 evaluation인가요? 네. 근데 화살표가 없어요? [일부 불확실] 화살표 자체가 없는 거예요? 아까 SpecTec을 한번 보여주시겠어요? SpecTec이요? 네, SpecTec입니다. 여기서 이제 이런 화살표가 있잖아요. 네네네. typing은 아예 없는 거예요? 예, 보면은, 제가 하나 보여 드리면. 타입? 어…
   [01:36:25] 타임 말고 execution이요?
   [01:36:27] 네네네
   [01:36:29] dynamic는 타임이네요?
   [01:36:31] 신텍스인데
   [01:36:35] 데프 데프
   [01:36:43] 스태티는 타임이 아니고
   [01:36:47] 아 그냥 타이나미? 오케이
   [01:36:51] 네.
   [01:36:55] 네. 다 이렇게 생겼습니다.
   [01:36:57] 근데 화살표가 어떤 모양이에요?
   [01:36:59] 이게 이거예요.
   [01:37:01] 그러니까 이...이거...이거예요.
   [01:37:05] 네. 왜 그렇게 한지는 모르겠어요. 저도.
   [01:37:07] 음...
   [01:37:09] 그러니까 제 생각에는
   [01:37:11] 좀 클래시칼한...
   [01:37:13] 원래 classical literature에는
   [01:37:15] 네.
   [01:37:17] 그...
   [01:37:19] 이런 식으로 많이 쓰거든요
   [01:37:26] 이런 식으로 많이 쓰는 건데
   [01:37:28] 근데
   [01:37:30] 얘가 어떻게 이베일루이션이 되는 거지?
   [01:37:32] 애드에 대한 내용이 있어 애드?
   [01:37:34] 그걸 봄 중에 해야 될 것 같아서 애드요
   [01:37:36] 제가 이걸 제대로 본 적이 없긴 한데
   [01:37:48] 어 여기...
   [01:37:56] 그러게요 잘 모르겠습니다 혹시
   [01:37:58] 제가 본 적이 없어서...
   [01:38:01] 뭐, 제가 보기에는 세 가지 이유가 있을 것 같은데, 그 중에 가장 큰 이유는 이거 같아요.
   [01:38:12] 그럼 P4 SpecTec의 semantics 자체가, P4의 semantics 자체가
   [01:38:17] 그러니까 지금,
   [01:38:21] 원래 SpecTec도 왔으면 semantics가 있었고,
   [01:38:24] 왔으면 semantics는 적을 언어를 제시한다 이런 식으로 한 거였었잖아요.
   [01:38:31] P4도 제가 대충 듣기로는 원래 semantics가 있었거든.
   [01:38:36] 페이퍼로 정의해야 semantics가.
   [01:38:39] 그게 이런 형태로 되어 있었을 수도 있어.
   [01:38:43] 그러니까 operational semantics 코드가 아니라
   [01:38:46] P4의 original 레퍼런스 semantics가
   [01:38:51] 이런 식으로 되어 있었을 수도 있죠.
   [01:38:53] 그게 그런 환경이 됐겠는데?
   [01:38:55] 그래서 제가 다 equation으로 하면 될 것 같다고 그래서 말씀을 드렸던 게.
   [01:39:03] 근데 문제는 이렇게 정의된 semantics는
   [01:39:07] model checking을 정리하기 특히 어려워요.
   [01:39:11] 아 그렇죠.
   [01:39:12] operational semantics가 아니라서.
   [01:39:14] 네.
   [01:39:16] 일단 옆에 잘 한번 가볼까?
   [01:39:18] 어..이.. 제가 지금 클로드한테 물어보면은
   [01:39:21] 이게 방금 봤던 이게 실행 규칙이고
   [01:39:25] 근데 K 프레임원도 formal semantics K.2K가 있는데요.
   [01:39:29] 되게 옛날에는 거의 10년 전에 한다는 거예요.
   [01:39:32] 여기.. 그러니까 실행 규칙이 이거 하나고
   [01:39:36] 그 다음에 여기서 뭐 이렇게 해가지고 definition을 써서 하는 그런 느낌인 것 같습니다.
   [01:39:41] 클로드말로는.
   [01:39:43] 근데 그거 말고
   [01:39:45] 그 원래 아 근데 약간 재밌는게
   [01:39:49] P4를 K semantics로 적는 웍들이 인터넷에 있네요.
   [01:39:53] 아 그거.
   [01:39:54] 누가 출판도 했네.
   [01:39:55] 검색하니까 바로 나오는데. 우리가 뭐 근데 사실 말씀도 그렇고, KProper도 그렇고 이미 다 못해 이런 건 누가 해놔가지고. 근데 회사라서 publication한테 신경 안 쓰실 거거든요. 하려면 할 수 있는데.
   [01:40:11] 뭐 안 돼서 못한 게 아니라서 검색한 게 바로 탑에 떠버린. 못해서 하는 게 아니라 안 했을 거 같은데.
   [01:40:24] 아마 이사오 교수님 학생들은 이걸 좀 참조했겠지.
   [01:40:28] 아 그리고래 교수님이 하셨구나.
   [01:40:32] 거기 학생들 전부 다 하나씩 가지고 하고 있었어요.
   [01:40:38] 근데
   [01:40:41] People by Language Specialization을 못 듣겠죠.
   [01:40:54] 아 근데 말로 돼 있지 포말서멘틱스로 돼 있진 않네
   [01:41:12] 얘가 인터넷에 존재하는 피퍼스페인 것 같거든요
   [01:41:18] 네
   [01:41:22] 그런데 이거 자체는 그냥
   [01:41:30] 청포만하게 말로 그냥 나열만 하고
   [01:41:33] 뭔가 스멘텍스를 정리하려고 한 것 같지는 않는데요?
   [01:41:36] 맞습니다. 다른 게
   [01:41:38] 그러네요. 그래서 스펙이 이번에 나온 건가 보네요.
   [01:41:43] 아, 끈적끈적이 알겠다.
   [01:41:45] 네.
   [01:41:47] 어 그 다음에
   [01:41:53] 이런 역사할 수도 있긴 한데
   [01:41:55] Runtime specification?
   [01:42:06] 다 말로 돼있는... 아...
   [01:42:08] [전사 불확실 구간, 01:42:55까지]
   [01:42:55] 아무튼 말 안 듣고 그랬는데
   [01:42:57] 그 학생이 결론적으로 잘못된 방향으로
   [01:43:00] 제가 그렇게 얘기하기 좀 애매하긴 하지만
   [01:43:04] 잘못된 방향으로 간 거 아니었데?
   [01:43:09] 애초에 레퍼런스맨틱스 없었고 왔은 거랑 다르게
   [01:43:13] 그래서 그냥 어떻게든 하기만 하면 됐던 거죠
   [01:43:16] 이 음악이 OOPSLA 냈더라고요 작년 거의
   [01:43:21] 근데 우슐라의 낸 것과 그 콘텐츠가 이제
   [01:43:28] 제가 좋아하는 방향인 거랑 완전히 다른 겁니다. 솔직히 말해.
   [01:43:32] 그 다음에 약간 더 어떤 확장에서
   [01:43:36] 이런 model checking 라인 것 업로치를 하기에 적합한 semantics인지만 완전히 다른 거죠.
   [01:43:42] 그래서 제가 보기에 현재 피퍼 semantics의 문제점은
   [01:43:45] 말씀과 다르게 model checking을 하기 힘들어.
   [01:43:48] 두 가지 약간 구분할게요.
   [01:43:50] model checking과 같은 형태의 다이나믹한 포멀 아나니시스 테크닉을 조용할 수 있다 보다.
   [01:43:57] 네? 하고
   [01:44:00] model checking과 같은 종류의 다이나믹한 포멀 테크닉이 있잖아요.
   [01:44:05] 조정할 수 있다, 없다 하고요. 그 다음에 language, semantic, 포멀하게 정해져서 구분을 할게요.
   [01:44:13] 그러니까 denotational, Semantics든 링 같은 데서 하기도 하고, 아니면 뭐,
   [01:44:18] 이제 뭐 빅스텝 라이트 오퍼레이션 semantics 등 간에
   [01:44:23] 그것만 돼 있어도 시간기 만드는 데는
   [01:44:25] 티비스탄 프로그램은 아무 문제 없거든요.
   [01:44:29] 그런 의미에서 지금 피포어 semantics는
   [01:44:32] 무대체킹 어퍼어치 조용하게 바람직하지가 않아.
   [01:44:37] 제가 아까 얘기한 거였죠.
   [01:44:38] 제가 좋아하는 스타일의 semantics님과
   [01:44:40] OOPSLA에서 발표했다는 완전 별도랑.
   [01:44:45] 제가 좋아하는 형태의 semantics는
   [01:44:48] 모델 체키면 분산 시스템 같은 것들이 손쉽게 확산 될 수도 있고 멀티스레딩에는
   [01:44:55] 그리고 퀴퍼는 멀티스레딩을 서포트하기에 진짜 어려울 것 같은데 전 semantics는
   [01:44:59] 저 형태는 나중에
   [01:45:01] 아마 그걸 고류를 인베드니까 고류를 안 할 것 같긴 한데 전혀
   [01:45:05] 전 semantics는 저 그대로라면 멀티스레딩을 서포트하기에 진짜로 했을 거예요
   [01:45:14] 왜냐하면 제 컨퍼런트가 되려면
   [01:45:16] 오퍼레이션팀 스메스테이크스는 반드시 스몰스테리어거든요.
   [01:45:20] 제 스메스테이크 스메틱스의 초창기 모티베이션을 하도
   [01:45:23] 컨퍼런시를 서포트하는 거기도 했고
   [01:45:27] 왜냐하면 아주 초창기 스메틱스는 다 빅스테리어인데
   [01:45:32] 그걸로는 컨퍼런스를 할 때 불가능해가지고
   [01:45:36] 스몰스템 나오고 유세대 글이로도 하죠.
   [01:45:40] 그래서 그런 한계가 있어서 people는 우리가 커버를 안 해야겠다.
   [01:45:44] 아 네.
   [01:45:46] 못해요. 더 열심히 했으면 우리가.
   [01:45:47] 아 그렇군요.
   [01:45:49] 근데 저희가 어차피 다양한 유셔무수에 물질하는 맹기지를 다 커버하는 목적이 아니었으니까.
   [01:45:55] 상관없긴 한데. 근데 뭐 P4Wass 말고 다른 맹기지를 Wass'과 같이 한다면 이게 다른 것도 되겠죠? 네, 그렇죠.
   [01:46:09] 한 가지 해볼 수 있는 건 이런 거죠. 제 생각에는 다른 건데 이거예요.
   [01:46:15] 이렇게 퓨처 논문 얘기를 해볼게요. 원래는 이런 걸 하고 싶었는데.
   [01:46:20] 지금 저희가 이제 당연히 논문을 쓴다면 내년 OOPSLA를 내던 월요일도 내던 반에.
   [01:46:26] 죄송합니다. 내년 OOPSLA라고 좋은 타겟이긴 하지만 최선상 잘 모르겠네요.
   [01:46:31] 네. 저는 그래서.
   [01:46:35] 그냥 왔음 자체를 했다고 한다기보다는 SpecTec을 했다고 하는 게 약간도 낫고
   [01:46:42] 그중에서 그것에 메이저가 말씀이라고 하는 게 나은 건데
   [01:46:47] 그 다음에 말씀 예제를 가지고 시험 작업을 내주는 거거든요.
   [01:46:53] 그런데 지금 People는
   [01:46:58] Big Static만 있고 Small Step이 없는 거잖아요.
   [01:47:04] 그죠? Big Step을
   [01:47:06] 그래서 With that King, I can't do that.
   [01:47:11] 그래서 한 가지 해볼 수 있는 건, 생각해볼 수 있는 거죠.
   [01:47:15] 클라우드 같은 애로, 코덱스나
   [01:47:18] 딱 다른 하나의 랭기지의 스탭 택을
   [01:47:21] 마슬마이크, 샘송이.
   [01:47:25] 스몰 랭기지죠. 스몰 랭기지에 대해서.
   [01:47:28] 이제 그 다음에 글씨멘틱스도 변환해가지고
   [01:47:30] 다 됐다, 이런 식으로 해서
   [01:47:33] 좋을 것 같습니다.
   [01:47:35] 하면, 피포를 쓰는 건 불가능하기 때문에 그런 건이고.
   [01:47:41] 차라리 그렇게 하면
   [01:47:46] 아니면 저희 P4K 인터넷에 제가 방금 한 거 있잖아요
   [01:47:50] 걔는 K 스타일로 되기 때문에
   [01:47:53] 오히려
   [01:47:55] 이 Wasm 스타일, 이 Wasm 스타일로 확인해도 쉬울 것 같긴 한데.
   [01:48:04] P4K 이거 있잖아요. arXiv 영화 있다는데.
   [01:48:15] 진짜 arXiv 영화 있나?
   [01:48:25] 근데 뭔가 좀 대충 돼 있고
   [01:48:30] 포장 얘기하다가 알고 있는 것 같긴 한데
   [01:48:34] 뭐 하여튼
   [01:48:39] 케이스 멘트스를 트랜스포마트 한 거 아냐
   [01:48:41] 뭐 하여튼 그런 식으로 하여튼
   [01:48:42] 내 것 같다는 생각은 되게 하네
   [01:48:44] 여튼 이건 다른 얘기지
   [01:48:46] 저 P4K는 arXiv에만 있는 것 같긴 합니다
   [01:48:49] 네 아니 보니깐 지금 컨텐츠가 없어
   [01:48:52] 논문은
   [01:48:54] 아.. 논문이 나오긴 하던데
   [01:48:58] arXiv에 있는 논문의 콘텐츠가 없더라고요
   [01:49:01] 아..네네
   [01:49:05] 그래서 기타보이를 가서 룰을 찍어보지 않으면 어떤 콘텐츠 알 수가 없거든요
   [01:49:09] 찍어볼까?
   [01:49:18] 근데 멀티스레드도 있는데 어떻게 했지?
   [01:49:20] 지금 저 멀티스레드로 서포트해요
   [01:49:23] 이석이석이석이석이석이석이석이요?
   [01:49:25] 와짐스펙택이요?
   [01:49:27] 아니요 키퍼스펙택이요
   [01:49:29] 저도 잘 모르겠습니다
   [01:49:33] 근데 그냥
   [01:49:38] 멀티스라이드가
   [01:49:43] 있어야 될 것 같긴 한데
   [01:49:47] 으
   [01:49:51] 으
   [01:50:02] 뭐 아니면 우리가 P4Semantics를 K를 transform에서 만든다는 생각만 해.
   [01:50:11] 오케이, 좀 생리하자. 여기 빠졌지? P4.
   [01:50:16] 어, P4 얘기하다가.
   [01:50:22] 아 그 전에 페이퍼 얘기 하기 전에 뭔가 피퍼 얘기가 나왔던 컨텍스트였었던 것 같은데
   [01:50:33] 없나? 일단 그게 중요하지는 않고요.
   [01:50:37] 그럼 일단은 잠깐 올게요 길게 얘기했는데 이 시간에 얘기했네?
   [01:50:43] 아 그거 얘기하자 말았구나.
   [01:50:47] 결론적으로 지금 여기서 컨디션 패러를 일리미이트 하는 게 가장 중요하고
   [01:50:53] 그리고 한번 더 보고
   [01:50:55] 그 다음에 추가적인 옵션을 할 수 있는 파트는
   [01:50:57] Partial Invaluation 계열이라는 거에요?
   [01:51:00] 네네
   [01:51:01] Partial Invaluation 계열은 내로윙을 하면 되는 건데
   [01:51:05] 사실 그러려면 equation으로 다 정의를 해야 되는 파트가 많거든요
   [01:51:09] 그래서 그런 의미에서 지금
   [01:51:11] 예를 들어서 아이디아티파이 포커스라든지 이런 애들 있잖아요
   [01:51:15] 룰로 정의를 하긴 했는데
   [01:51:22] 제가 트랩 때문인 건가요?
   [01:51:24] 트랩이 유일한 건가요?
   [01:51:25] 네 맞습니다.
   [01:51:26] 그래서 나중에 그때 저번에 교수님이랑
   [01:51:30] 디스커션을 살짝 했던 게
   [01:51:32] 트랩만 제 아이디어가 트랩만 룰로 하고
   [01:51:35] 나중에 테크닉 비해서 나머지 이케이션으로 하면 어떨까

   [01:51:35] identifyFocus의 determinism과 sort 분리

   [01:51:38] 뭐 이런 얘기도
   [01:51:40] 제 생각에는 아이덴틱 포커스를 둘러쏘게 된 게 나을 것 같은데
   [01:51:44] 음 룰 버전이랑 equation
   [01:51:47] 아니요 그게 아니라요
   [01:51:49] 디터미스틱한 애하고 제네럴한 애
   [01:51:53] identifyFocus가 있고요
   [01:51:55] 예를 들어서 identifyDeterministicFocus가 있다고 쓸게요. 두 개의 function이에요. 그래서 identifyFocus, deterministic focus은 deterministic focus에서 equational적이예요. 그냥 identifyFocus는 그렇게 되어 있는 거고.
   [01:52:15] 그래서 identifyFocus는 아이덴티파이 디터미니스트 포커스의 결과를 리턴하거나
   [01:52:20] 아니면 identifyFocus의 그 외에 따른 일로 리턴하거나 하는 거고
   [01:52:25] 그럼 트랩의 identifyFocus는 identifyFocus로 정해야 되고
   [01:52:28] 나머지는 전부 다 디터미니스트 포커스는
   [01:52:31] 뭐 그러니까 트랩 속겨서도 더 될 것 같은데
   [01:52:35] 뭐... 뭐 글쎄요
   [01:52:39] 그다음에 대부분은 아이덴티파이 디터미니스트 포커스를 바로 호출하는데
   [01:52:42] instruction이나 이런 애들은
   [01:52:46] 아니면 코드 레벨 소트 차이를 줄 수도 있어요.
   [01:52:50] 코드 레벨 소트 차이를.
   [01:52:53] 걔가 뭐냐면
   [01:52:55] 지금 예를 들어서 인스트랙션만 딱 보고
   [01:52:57] 소스 코드만 딱 보고
   [01:52:59] 얘가 디터미스트한 논트에서 알 수 있나요?
   [01:53:04] 소스 코드만 보고
   [01:53:05] Wasm 코드만 딱 보고
   [01:53:08] 얘는 디터미스트하다.
   [01:53:09] 얘는 논 디터미스트하다.
   [01:53:10] 알 수 있어요?
   [01:53:12] 저는 알 수 있을 것 같습니다. 제가 보면. 다른 사람은 잘 모르긴 한데...
   [01:53:17] 그러니까 예를 들어서 트랙... 아 물론 이제 얘가 컨설베이티브 하면 되는 거죠.
   [01:53:24] 아까 보면 디터미스틱하라고 하면 염수건 디터미스틱 해야 되지만
   [01:53:27] 네.
   [01:53:28] 포텐셜이 논디터미스틱하다라고 해서
   [01:53:32] 꼭 반드시 디터미스틱 하면 안 될 이유는 없는 거거든요.
   [01:53:36] 예를 들어서 코드에 트랙이 딱 있는데
   [01:53:39] 걔가 한 번도 실행이 안 될 수도 있잖아요.
   [01:53:41] 걔가 사실 디터미스틱하지만
   [01:53:43] 포텐셜 논디터미스틱한 거고
   [01:53:45] 이 코드에 트랙이 하나도 없어.
   [01:53:47] 그럼 디터미스틱한 거 예를 들어서.
   [01:53:49] 뭐 그런 식으로 할 수가 있나요?
   [01:53:51] 있을 것 같습니다.
   [01:53:54] 그러면 포텐셜 논디터미스틱한 애의 소트 자체를
   [01:53:59] 포텐셜 논디터미스틱 instruction하고
   [01:54:03] instruction의 소트 자체를요.
   [01:54:06] potential nondeterministic instruction 하고 deterministic instruction 이렇게 나누는 거예요.
   [01:54:13] 당연히 deterministic instruction은 potential nondeterministic instruction의 subsort이겠죠?
   [01:54:18] 아니면 그냥 기존의 instruction이 있고 deterministic instruction이 subsort이 있는 거예요.
   [01:54:24] 그래서 디터미스트 instruction은 걔 instruction의 subsort인데
   [01:54:30] 디터미스트 instruction은 디터미스트 게 아니고
   [01:54:33] 그냥 instruction은 포텐셜로 디터미스트 할 수 있는 거예요
   [01:54:37] 그러면 모든 디터미스트 instruction, 애드 같은 경우에는
   [01:54:41] 디터미스트 instruction, 쇼트의 subsort고
   [01:54:44] 그죠?
   [01:54:46] 다음에 포텐셜로 인스트럭이스틱 할 수 있는 애들이 뭐 트랩 같은 애들은
   [01:54:49] 걔는 그냥 instruction인데
   [01:54:51] 이렇게 나오는 거죠?
   [01:54:52] 그래서 identifyFocus가 argument로 Deterministic Instruction을 받으면
   [01:55:01] 아, 그 다음에 다 리스트 확정되고 다 똑같은 거죠?
   [01:55:04] 어떤지 잘 들었어요?
   [01:55:06] 그 다음에 Deterministic Instruction들의 리스트는 뭐예요?
   [01:55:11] 네
   [01:55:14] 네?
   [01:55:15] 최소한, 그러니까, 예를 들어서 Deterministic Instruction의 리스트
   [01:55:18] 첫 번째 Proper Instruction이 Deterministic인 거예요
   [01:55:22] 그 다음에 Potential Non-Determined Instruction은 그냥 나와주고 그죠?
   [01:55:27] 네
   [01:55:28] 아까 전에 KResult, K-Properting은 동일한 개념이에요
   [01:55:32] 첫 번째 Non-Result, 첫 번째 Proper Instruction이
   [01:55:37] deterministicic Instruction이면
   [01:55:41] 얘는 deterministicic Instruction에서 List이라고 정의를 하고
   [01:55:45] 아니면 그냥 Instruction
   [01:55:47] 그래서 아이덴티프의 포커스는
   [01:55:51] 만약에 argument가 아까 proper deterministic instruction argument로 가졌으면 그냥 deterministic이고, 그죠?
   [01:56:07] deterministic 호출하고 Result면 그렇게 되겠어요? 그냥 아무것도 안 알고, 그냥 Empty가 되고.
   [01:56:13] 그래서 IdentityFocus도 약간 sort로 구분을 하긴 해야 되는데. 뭐 하여튼.
   [01:56:17] 뭐 그리고 뭐예요?
   [01:56:20] identifyFocus의 도메인은
   [01:56:25] 그냥 instruction이 아니라 proper instruction이 되거든요.
   [01:56:31] 지금 도메인이, 소츠 도메인이 그냥 instruction이 된 것 같아서 맞죠?
   [01:56:36] 근데 아직 proper가 되거든요.
   [01:56:37] 왜냐하면 리저드가 들어가면 정의가 안 되잖아요.
   [01:56:40] 그렇죠.
   [01:56:41] 그래서 proper로 하는 게 맞고요.
   [01:56:43] 그래도 포커스는 참고로.
   [01:56:47] 뭐 하튼 전에. 그래서 디터미스틱 proper를 받으면
   [01:56:52] 디터미스틱을 받는 거고, 눈 디터미스틱을 받으면
   [01:56:56] 이런 식으로 하면 조금 그렇게 하면 어떤 장점이 있냐면
   [01:57:02] 아이덴티파이 디터미스틱 포커스 있잖아요.
   [01:57:07] 아니면 그냥 identifyFocus인데
   [01:57:09] 오퍼레이터 오르딩 할 수 있어요.
   [01:57:11] 오퍼레이터 오르딩 한다는 게 어떤 의미예요?
   [01:57:16] 잘 모르겠습니다.
   [01:57:17] 아 오퍼레이터 모르는지는 몰라요?
   [01:57:19] 네.
   [01:57:20] 아 그냥 뭐 이런 거죠.
   [01:57:22] 오퍼레이터를 정의하는데
   [01:57:27] 여기에 그냥
   [01:57:32] 이런 오퍼레이터가 지금 정의한 오퍼레이터일 거잖아요.
   [01:57:35] 아 네.
   [01:57:36] 물론 이 점점점으로 따는 것도 있겠지만
   [01:57:40] 근데 동일한 오퍼레이터를 하나 더 넣으면 이름으로.
   [01:57:43] 네.
   [01:57:46] 얘는 오버러지된 거고 그래서 두 번째 오퍼레이터는 같은 이름으로 쓰는 거죠.
   [01:57:55] 다르게 할 필요가 없는 거죠. Overloads에 Overloads, subsort로. 그 다음에 IdentityFocus에 Argument가, 저 인트로프션에 해당된 Argument가 Deterministic Instruction이면 Equation로 적고, 아니면 룰로 적으면 되는 거예요.
   [01:58:10] 아, 네. 그러면 아마 대부분의 IdentityFocus은 다 Equation이 되고, 대신에 SoT를 막 함께 해야 돼요. 이렇게 안 하면 Incorrect가 되는 거예요.
   [01:58:22] 섞으면 안 되거든요.
   [01:58:24] 얘가 메스메니카의 퀄리티가 하면 섞으면 안 되는데
   [01:58:29] 만약에 우리가 정확하게 Sort를 딱 정의를 해서 deterministicic Instructionist로
   [01:58:35] 정확히 Proper deterministicic Instructionist로 정의해서 Sort를
   [01:58:42] 그죠?
   [01:58:45] 그러면 걔는 정확하게 Equation을 정의할 수가 있는 거잖아요.
   [01:58:51] 그 다음에 이제 Sort가 그냥 Instruction인 경우는 뭐 룰러 하고 이런 식으로.
   [01:58:58] 그 E-up Sort로 하면 Identity Focus 대부분이 Equation을 바꿀 수가 있을 것 같은데요.
   [01:59:05] 네. 그럴 것 같습니다.
   [01:59:08] 네. 그럽니다. 실제로.
   [01:59:12] 뭐 이런 것도 해볼 수 있을 것 같고요.
   [01:59:15] 뭔가 Sort로 뭔가 하는 걸 많이 해본다.
   [01:59:20] 그다음에 우리가 애초에 이거 자체는 크게 문제가 안 되는 게
   [01:59:25] 애초에 이제 모드소트 정의하는 데에서
   [01:59:29] 이제 모드소트를 이제 annotation을 확장해야 되겠지, 이걸 하려면.
   [01:59:35] 지금은 annotation을 Syntax와 1개의 대응을 할 수가 있는데
   [01:59:38] 기존의 Syntax에도 annotation을 나눌 수가 있다.
   [01:59:43] 모드로 바꿀 때 annotation이 기존의 Syntax를 더 세분화시킬 수가 있다.
   [01:59:49] 왜냐하면 얘는 저기 왔음에는 그냥 걔만 있는데
   [01:59:57] 그냥 우리가 아 근데 이것 때문에 전월이 있는데
   [02:00:00] 아니면 왔음 스펙트에서 이 인스트로프션을 우리가 그냥 왔음 스펙트에서 수정
   [02:00:06] IskL을 집어넣는 거예요. 그건 좀 너무한가? 그래도 되나요? 전 잘 몰라가지고. 말하는 게 알 것 같긴 한데 글쎄요.
   [02:00:18] 그러면 확실하게 뭔가 좀 이점이 있을 것 같긴 한데 제 생각에는.
   [02:00:25] 그게 약간 올바른 방법 같긴 하거든요, 제가 직관적으로.
   [02:00:28] 네.
   [02:00:30] 하여튼.
   [02:00:32] 뭐 몇 가지 좀 초안의 과정이긴 해요.
   [02:00:35] 그러면은, 혹시 제가 좀 공부를 하고 싶은데
   [02:00:41] 혹시 좀 책 같은 거나 페이퍼 같은 거 추천해 주시잖아요.
   [02:00:46] 뭐에 대한 공부?
   [02:00:47] 이 Technique B 쪽, 파샬 이벨레이션 이런 쪽을 좀 공부하고 싶어서.
   [02:00:54] 아...
   [02:01:11] 제 생각에는 그건 좀 나중에 하는 게 맞을 것 같습니다.
   [02:01:14] 아 알겠습니다.
   [02:01:16] 나중에 따로... 왜냐하면...
   [02:01:19] 잠깐만요. 그나마 얘가 좀 쟤 나갈 것 같다고, 잠시만요.
   [02:01:23] 네.
   [02:01:24] I do.
   [02:01:24] [전사 불확실 구간, 02:03:03까지]
   [02:01:43] [뚜렷한 발화 없음, 02:03:00까지]
   [02:03:03] 네
   [02:03:04] 여기서 이제 narrowing이나 이런
   [02:03:11] variant, narrowing 이런 내용이 있는데
   [02:03:14] 뭐 이런적인 걸 세부적인 걸 다 DTL 가서 볼 필요는 없고
   [02:03:19] variant가 뭐 narrowing이 무엇인지
   [02:03:22] 대충 이런 느낌만 알면 나중에 그걸로 하는겁니다
   [02:03:29] 감사합니다
   [02:03:31] 오케이 그리고 또 혹시 뭐
   [02:03:36] 그러면 이제 baseline 오늘 디스커션한 내용으로 완성하고
   [02:03:42] 그 다음에 이제 Technique B 완성하고
   [02:03:45] 그 다음에 정적 분석기 완성하고 model checking 딱 이렇게 하면 끝나는 건가요?
   [02:03:50] 뭐 끝난다기보다는
   [02:03:53] 그렇게 생각해?
   [02:03:54] 그렇긴 하죠 지금.
   [02:03:55] 아..
   [02:03:56] 다만 이제 model checking을 실제로 해봐야 되는데
   [02:04:00] 아 하나 더 이틀이 있어요.

   [02:04:03] model checking 대상, CRDT와 벤치마크

   [02:04:03] 지금 우리가 model checking 도메인을 대체 뭘로 사용할 것인가?
   [02:04:08] 아직 multithreading은 여전히 없는 거 맞죠?
   [02:04:10] 네. 올해는...
   [02:04:12] 그렇다면 결론적으로 우리가 해야 될 거는 그 Wasm으로 구현된 분산 애플리케이션이어야 될 것 같은데.
   [02:04:20] 네 그래서 교수님 이거는 제가 저번주에 말씀드렸던
   [02:04:24] 그래서 찾은 게 CRDT입니다
   [02:04:30] CRDT 혹시 아시나요?
   [02:04:33] 그 함양이 너무 많을 수가 있어가지고
   [02:04:35] 그...
   [02:04:36] 뭐죠?
   [02:04:37] conflict-free replicated data type이라고
   [02:04:43] 그 이제 Google Docs 같은 거 이제 수정을 하면은
   [02:04:47] 뭐 이제 서버 A랑...
   [02:04:48] 근데 그거를 Wasm으로 만든 게 있다는 건가?
   [02:04:51] 네 있습니다 Wasm으로 컴파일된 게
   [02:04:54] 그래요?
   [02:04:55] 네 이게 웹...
   [02:04:56] 그게 Wasm으로 컴파일된 게가 뭐예요? 어떤 건지?
   [02:04:59] 그러니까 이게 웹에서
   [02:05:02] 그 이제 노트 같은 거 쓸 때 두 기기가 막 동기화되거나
   [02:05:08] 네 뭐 대충 그건 알겠는데
   [02:05:10] 그 말은 Wasm으로 구현된 게 뭐냐는 거죠
   [02:05:12] 아 그...
   [02:05:13] 왜냐면 전체 커다란 뭐 애플리케이션 레벨을 우리가 원인시키는 수는 없을 필요 없고
   [02:05:18] 어떤 특정한 알고리즘이나
   [02:05:20] 네 알고리즘
   [02:05:21] 서브셋이나 이런 것들만 할 수가 있어요
   [02:05:23] CRDT 라이브러리를
   [02:05:25] 라이브러리가 되어 있습니다
   [02:05:28] 라이브러리를
   [02:05:28] 그 라이브러리의 일부만 할 수가 있어요
   [02:05:31] 아 네 뭐 그렇죠
   [02:05:34] 네 뭐 그러니까 지금
   [02:05:37] 그래서 제가 뭐 대략 좀 보긴 했는데
   [02:05:41] 그
   [02:05:44] 오 네
   [02:05:46] 어... 그 뭐 PR에 있던 법은...
   [02:05:50] 그러니까 사실은 너무 이제 광범위와 달려가기 말고
   [02:05:53] 애매모어미하고 있는데
   [02:05:55] evaluation은 대충 세 가지 장기가 있다고 보거든요. 첫 번째 evaluation은 standard benchmark 레이어라고 하는 것은, 얘가 잘 선택된 작은 예제들을 가지고 하는 거라서, 기존의 풀률도 다 다룰 수가 있는, 모아론의,
   [02:06:18] SV-COMP, 예를 들어서 SV-COMP 같은 데 쓰이는 데 나온 benchmark가, 이런 것들이 유명한 거죠. 이 benchmark가 일단 있고요.
   [02:06:30] 두 번째 레이어 벤치마크는 challenging benchmark예요.
   [02:06:34] 얘처럼 작은 문제를 다 선택해 놓은 거긴 한데
   [02:06:37] 기존에 존재하는 쪽들은 거의 못 따르는 거.
   [02:06:41] 대충 우리 연구실에서 한 거로 치면
   [02:06:43] 대충 우리 연구실에서 한 거로 치면 STM model checking benchmark들이 그런 거예요.
   [02:06:52] 세 번째는 진짜로 [수식어 불확실] case study. 얘는 case study 자체를 다루는 게 굉장히 challenge이고, 보통 그 자체가 논문 contribution이 될 수도 있고, 심지어 그 테스트 하나만 다뤄도.
   [02:07:08] 그래서 이거는 세 번째처럼 느낌이 들어가서 하는 말이 있네요.
   [02:07:10] 아 그렇군요.
   [02:07:12] 너무 어려운 거 아닌가?
   [02:07:14] 저희가 하는 건 standard benchmark에 대한 것부터 일단 뭐하러 해야 되거든요.
   [02:07:19] 작은 model checking 문제들이고, 다운투들도 해본 그런 것들이 있고.
   [02:07:26] 그래서 우리가 하는 건 기존에 이런
   [02:07:30] distributed system 벤치마크가 있는데
   [02:07:33] 걔네들 Wasm으로 바꾼 다음에 해봤다.
   [02:07:37] 우리 테크닉이 얼마나 효과적인지 모르게 해서.
   [02:07:40] 그랬더니 괜찮은 퍼포먼스가 나왔다. 이런 느낌?
   [02:07:43] 그건 아마 없지 않을까 싶긴 한데 한번 찾아보겠습니다.
   [02:07:48] Wasm으로 만들어 놓은 거 얘기하는 게 아니에요 저는.
   [02:07:49] 아 C 그냥 이런 러스트 이런 거.
   [02:07:52] 신제 러스트가 아니라 신제는 그냥 프로메을 하던
   [02:07:57] model checking 벤츠가거든요.
   [02:07:58] 백플리에이션.
   [02:08:00] 기존에 우리가 주장할 수 있는 model checking 벤치마크가 있고
   [02:08:07] 걔들을 왔음으로 변환해서 우리가 왔음 model checking 벤치마크를 만들었다.
   [02:08:13] 그래서 그 다음에 왔음 model checking 벤치마크에 대해서 뭔가 해당이 나왔던 이런 느낌이 좀 필요할 것 같긴 한데.
   [02:08:22] 네 그 다음에 이런 케이스터디를 하면 되게 좋은 거죠.
   [02:08:28] 근데 제가 보기에는 너무나 이제 어려워요.
   [02:08:32] 중간 스텝 없이 하는 거죠.
   [02:08:33] 아 그렇군요. 맛있습니다.
   [02:08:37] 왜냐하면 스탠드가 벌써 벤치마크를 하기 위해서에도
   [02:08:42] 저랑 얘기했듯이 어떻게 해야 되냐면
   [02:08:45] 분산 시스템 모델을 하고자 하는 거잖아요.
   [02:08:49] 그러면 이제 기본적으로 일종의 메세지 패싱, 턴패스를 구현해야 되잖아요.
   [02:08:54] 그 Wasm 코드가 있고, Wasm 프로그램에
   [02:08:58] 메세지를 스탠드하는 인스트럭셔가, 리스바 인스트럭셔가 있는 Wasm 프로그램이냐고 있죠.
   [02:09:05] Wasm 프로그램이 있는데 걔가 분산 시스템 Wasm 프로그램이면

   [02:09:05] Wasm 분산 시스템의 object wrapper

   [02:09:09] 다른 애한테 뭘 보낼 수가 있어야 되고, 뭘 받을 수가 있어야 되잖아요.
   [02:09:13] 걔는 Wasm에 존재하는 뭔가 커뮤니케이션 instruction이 있으면 되었으면 되는 게 하나 있나요, 혹시?
   [02:09:22] 그러니까 뭔가 커뮤니케이션 관련된 instruction들이 존재하는 제정으로 들어가 있어요.
   [02:09:26] 아니면 그냥 API 형태로 우리가 정의하던, 아니면 Wasm에 기존의 커뮤니케이션 API가 존재한다면
   [02:09:34] function콜로서. 그러면 그 function콜 코드를 우리가 하는 게 아니라
   [02:09:41] 우리의 Semantics가 object wrapper에서 돌아가는데
   [02:09:45] 대충 어떤 느낌인지는 한번 보셔서 아셨죠?
   [02:09:48] 저희가 한번 더 싶은 거는 이거예요
   [02:09:51] 여기서 input buffer가 있고
   [02:09:55] output buffer가 있고, 그 다음에 Proc이 있고, 여기에 Wasm Configuration이 들어가는 거고요.
   [02:10:06] 그 다음에 얘는 List of Message, Messages.
   [02:10:14] 이런 오브젝트들이 Multisets로 있는 세팅인 거죠.
   [02:10:19] 어떤 말인지 알 수 있어요?
   [02:10:21] 그래서 각 오브젝트들은 자기 내부에 있는 왓성코드를 실행해요.
   [02:10:28] 그러다가 read 하면 여기에 있는 첫 번째를 read를 하는 거고
   [02:10:34] 얘가 empty를 기다리고 있고요. 그저 내리면서.
   [02:10:38] 그 다음 write 하면 output buffer로 보내고
   [02:10:40] 그러면 이 output buffer에 있는 메시지에 있는 메시지 있잖아요.
   [02:10:44] 컴퓨터에서 밖에 생긴 메시지.
   [02:10:47] 디자인의 알림 디스플리 시스템인 거 보셨죠?
   [02:10:51] 거기 보면 오브젝트 오디엔티비 커뮤니케이션이 한 번 나와 있었어요.
   [02:10:54] 그것처럼 아웃포포인트가 메시지로 가고 전달되고
   [02:10:59] 다른 오브젝트가 실에 가서 인포포인트 리드하고 이런 거 있잖아요.
   [02:11:04] 지금 이런 거를 생각하고 있는 거거든요, 저는.
   [02:11:08] Wasm 애플리케이션을 돌리는 오브젝트들의 멀티셀.
   [02:11:16] 오브젝트들의 configuration.
   [02:11:18] 그리고 얘는 분산 시스템의 애플리케이션이 되는 거죠.
   [02:11:22] 그죠?
   [02:11:23] 분산 시스템의 각 노드로 이런 오브젝트로 표현이 되고
   [02:11:27] 인포법화, 부퍼법을 가진.
   [02:11:30] 그 다음에 이 오브젝트에 맞춘 프로그램은
   [02:11:33] SpecTec, semantics, 도는데
   [02:11:36] 약간 커뮤니케이션이나 스페셜라이징
   [02:11:40] function이 있어야 되거든요.
   [02:11:43] 그 function은 혹시 이재수 학생이 한 PNC 노무 보신 적 있어요?
   [02:11:48] 아니요. 그건 안 봤습니다.
   [02:11:50] 뭐 그것처럼 하면 되는데
   [02:11:52] 거기서 PNC 프로그램을 돌리는데 이런 object wrapper에서
   [02:11:58] 거기에서 스페셜라이즈된 function들이 몇 가지, operation들이 몇 가지 있거든요.
   [02:12:05] 그 Operations은 input buffer에 있는 애들은 읽고, output buffer에 있는, 이렇게 하는 건데
   [02:12:15] 걔가 있고요.
   [02:12:17] 그다음에 그러면 학생이 실관적으로 봤을 때
   [02:12:21] 아까 학생이 얘기했던 뭐… 하여튼 뭐…
   [02:12:26] 전할 수 있잖아요. 그죠?
   [02:12:27] 아 참고로 스토어도 있어야 돼요. 스토어도.
   [02:12:29] 아 네네.
   [02:12:32] 프로 아니면 프로의 페이 컴퓨터가… 페이가 아닌데?
   [02:12:35] 아 스토어가 프레임에 들어있는 거 봐. 그럼 이거 하라면 되고요. 하여튼.
   [02:12:42] 그래서…
   [02:12:48] 네. 이거죠.
   [02:12:57] 그래서 분산 시스템 모델이 뭐, 아스턴 프로그램에 대한.
   [02:13:02] 근데 얘를 지금 학생이 baseline을 완성한 다음에
   [02:13:06] object wrapper만, 이제 학생이 에세이 있을 논문을 살짝 보면
   [02:13:09] 거기서 이제 physical state을 다 날리고
   [02:13:14] 거기서 서브셋만 하면 되거든요.
   [02:13:16] 이세상생이 한 게 정확하게 이 오브젝트 때 이런 버퍼 있고요.
   [02:13:22] 추가적으로 physical state가 있어요. 이세상생이 한 게, physical state.
   [02:13:28] 근데 그냥 physical state 필요 없잖아요.
   [02:13:31] 그래서 이세상생이 쓰는 그 SAS 있잖아요. 스테트랜스 컨퍼런스.
   [02:13:35] 알겠습니다.
   [02:13:36] 그 부분 한번 보시면 될 것 같고요.
   [02:13:38] 알겠습니다.
   [02:13:40] 저 사이 거기서 한 대로 할 거거든요.
   [02:13:42] 아 네.
   [02:13:46] 자 근데 이렇게 하고 나면 partial order reduction이 필요해.
   [02:13:50] 근데 사실 partial order reduction은 이제스 학생이 한 거를 좀 가져와서 학생만 하면 돼요.
   [02:13:55] 왜냐면 이미 대충 해놨을 텐데.
   [02:13:57] 근데 약간 좀 차이점은 이제스 학생이 한 거는 real-time partial 우도리드업첨이어서
   [02:14:03] 이제 우리께 훨씬 더 뭐라고 해야 되지?
   [02:14:07] 여기서 약간 연구가 있는 거고요. 참고로.
   [02:14:14] 그러면 이제 말씀으로 짠 분산 애플리케이션에 대해서 model checking이 일단 완성되었고 그게 사실 제가 생각하면 1단계에 계셨어요.
   [02:14:29] 1단계. 자영수 학생과 옛날에 얘기했을 때. 자영수 학생이 석사 때 당근 제가 많은 것까지 했으면 좋겠다.
   [02:14:40] 그렇죠. 그렇긴 한데. 근데 엄청 비현실적인 건 아닌 게 말씀만 하면
   [02:14:50] 방금 말한 래퍼 파트는 이사석 학생이 한 파트를 좀 수업을 하면 되는 거 같아요.
   [02:14:58] 거기서 뭘 더 나아가야 되나요? 논문을 쓸려면?
   [02:15:02] 아니 그냥 가져가서는 해도 되는데
   [02:15:04] 애초에 문제가 다르니까 더 나아가서 뭘 수업을 해야 되겠지.
   [02:15:08] 왜냐하면 이전 학생이 한 거는 리얼타임 시스템이었어요.
   [02:15:16] 그다음에 랭기지도 왔습니다.
   [02:15:18] 피해 있었고.
   [02:15:22] 그렇긴 한데 제 생각에는 기본적으로 거의 똑같다고 보고.
   [02:15:29] 대신에 제가 여기서 좀 하고 싶은 거는
   [02:15:33] partial order reduction에 대해서 뭔가 조금 더
   [02:15:36] 혹시 Principles of Model Checking의 partial order reduction 파트 보셨나요?
   [02:15:39] 아직 안 봤습니다. 보려고요.
   [02:15:41] 그 파트로 한번 보시면 좋을 것 같고, 그럼 준비해야 될 테니까.
   [02:15:44] 이제는 ample set 기반 partial order reduction을 표현해놨기 때문에.
   [02:15:52] 알겠습니다.
   [02:15:54] 그다음에 JLAMP 논문도 있고요. 예전에 JLAMP 논문 있잖아요. 그것도 좀 참조해 봐. 그게 좀 더 자세히 돼 있기 때문에 partial order reduction 세부를 보려면 그거를 보면 돼요.
   [02:16:05] [전사 불확실 구간, 02:16:10까지]

   [02:16:10] invisible transition reduction과 coherence

   [02:16:10] 알겠습니다. 뭐, 근데, 근데? 하여튼 model checking을 하려면, 왜 아까 그 deterministic instruction을 구분하는 게 필요하냐면,
   [02:16:25] 모든 Deterministic Instruction에 Invisible Transition Reduction을 해야 돼요.
   [02:16:29] 그게 뭔지 아세요?
   [02:16:30] 음.. 네.
   [02:16:33] 모르겠어요. 한번 찾아보세요.
   [02:16:36] 그 Invisible Transition Reduction을 한다는 걸 기본적으로 equation을 바꾸는 거예요.
   [02:16:40] 아, 네네.
   [02:16:41] 그 다음에 이제 coherence가 만족하는지 체크를 하는 거고.
   [02:16:45] coherence가 만족해야 해요.
   [02:16:47] By definition, Deterministic 하기 때문에
   [02:16:49] 일단은 code fragment 자체는 confluent 했다고 가정한 거고
   [02:16:55] confluent는 됐고
   [02:16:57] terminating은 nonterminating 프로그램은 넣으면 안 되니까
   [02:17:01] 얘는 기본적으로 fuel만 눌러 하면 해결되는 문제인 거 하더라고요
   [02:17:05] 나중에 봤더니
   [02:17:09] terminating은 사실 해결되고
   [02:17:13] 그 다음에
   [02:17:15] coherence만 체크를 하면 되는데
   [02:17:18] 그것도 사실 솔직히 해결할 수 있는 방안이 있고요. 전부는.
   [02:17:26] 하여튼 그거에서 invisible transition을 하고 나면
   [02:17:29] 제 생각에 우선 빨라요. 안 느려요.
   [02:17:35] 왜냐하면 이제 interleaving이 불편한 거 없거든요.

   [02:17:40] 전체 논문의 기여와 적용 범위

   [02:17:40] 자, 그래서 제가 다시 처음부터 정리해서 얘기할게요. Wasm 애플리케이션 model checking을 만들려면, 아까 같은 object wrapper에 Wasm 프로그램을 돌리는 infrastructure를 약간 정리하고요. 1번.
   [02:17:55] 2번은 invisible transition reduction을 deterministic instruction에 대해서 적용을 하고요. 여기까지 하면 돌릴 수 있어요. 근데 여기서 보면 partial order reduction이 필요한, 의미가 있는 문제들이 발생할 테고요, benchmark에 따라서.
   [02:18:16] 3번은 partial order reduction을 정의하는데 사실 얘도 straightforward해요. 그래서 이 세 가지를 사실 main contribution으로 주장하면 안 돼요. 너무나 많이 해 놔서. [일부 불확실] 방금 제가 말한 거는 기존의 technique을 적용하는 거지. Novel contribution은 아니에요. 그렇긴 하지만, 이렇게 이걸 하고 봤더니 Wasm에 대해서, 학생의 novel contribution은 SpecTec translation이잖아요, 그죠? 네.
   [02:18:49] 그래서 SpecTec으로
   [02:18:52] 근데 우리가 이름을 붙일 필요가 있을 것 같긴 해요
   [02:18:56] SpecTec-X는 아니잖아요
   [02:18:57] SpecTec-X에는 틀드가 없을 것 같을 때
   [02:19:00] 이거 없죠, SpecTec-X에?
   [02:19:02] 어, 네
   [02:19:04] 그러니까 저희는 SpecTec-X가 아니에요
   [02:19:05] 저희는 이제 왓스브 SpecTec 계승하는
   [02:19:08] 뭔가 transition-based SpecTec 이런 식으로 좀 붙여야 할 것 같은데
   [02:19:13] SpecTec에 우리가 좀 포커스를 맞추는 서브셋은 transition-based SpecTec에 대해서
   [02:19:20] 커버를 하는 거고 그래서 Wasm이 대표적으로 transition-based SpecTec으로 정리된 스타일이고
   [02:19:27] 그 다음에 다른 랭기지는 우리가 그냥 만들고 클러드 써가지고
   [02:19:33] 왜냐하면 유성규 선생님은 transition-based SpecTec을 더 이상 개발할 상관없으신 것 같으니까
   [02:19:38] 우리가 또 뭐 결과를 잘 만드는 상세가 바뀌어서 써도 되겠네. 사실 수준은 됐고요.
   [02:19:46] 그래서 transition-based SpecTec에 이름 붙이고, 모르겠어요.
   [02:19:51] 그 다음에 이제 그걸로 비슷한 스타일 랭시 몇 가지를 하고,
   [02:19:55] 그래서 트랜지 선배님한테 SpecTec 정의 된 모델 랭시지에 대해서
   [02:20:00] 프로그램 해가지고 이런 애플리케이션을 그럴 수가 있다.
   [02:20:04] 그래서 제가 흥미로운 페이스턴이 뭔지 알아요?
   [02:20:07] 아까 분산시스템 애플리케이션인데 분산시스템 노드가 이렇게 있는데 예를 들어서 얘는 Wasm이에요.
   [02:20:16] 얘도 왔으면 좋고. 얘는 다른 랭귀지에요. 다른 랭귀지 뭐.
   [02:20:23] 감다 랭귀지. 얘는 뭐. 얘는 싸이의 랭귀지. 파이의 만국 싸이의 랭귀지.
   [02:20:34] 얘는 그냥 우리가 정의해야 토이 SpecTec 애플리케이션이고.
   [02:20:40] 그래서 이런 2종 언어들이 돈다.
   [02:20:45] 우리 프레임으로.
   [02:20:46] distributed system 애플리케이션.
   [02:20:50] 뭐 이런 거 하면 재밌지 않을까 싶기도 하고요.
   [02:20:52] 별로 어렵지도 않고.
   [02:20:53] 네.
   [02:20:54] 물론 저 파이나, 저 싸이나 람다를
   [02:20:57] 클로즈나 코덱서랑 넣어둔야 과정에.
   [02:21:00] 네.
   [02:21:04] 알겠습니다.
   [02:21:05] 그래서 standard benchmark 좀 찾고.
   [02:21:08] 네.
   [02:21:10] 그래도 근데 뭐... 요새 뭐 얘가 Wasm으로
   [02:21:14] 뭐 JavaScript으로 돼있던, C로 돼있던, Promela로 돼있던 간에
   [02:21:18] Promela로 벤치마크는 저희 솜정한테로 받으면 되거든요?
   [02:21:23] 솜정한테로 받아가지고
   [02:21:25] Promela로 Wasm으로 바꾼다든지 뭐 이런 식으로 해가지고
   [02:21:29] 아니면 강요양 씬도 가지고 있고 하여튼 뭐 이런 식으로 해서
   [02:21:33] Wasm 벤치마크를 만들고요.
   [02:21:37] 그 다음에 이제 이걸로 하고
   [02:21:40] 그 다음에 이런 case study 할 수 있으면 좋겠죠.
   [02:21:43] 하나 정도.
   [02:21:45] 뭐 대체 이런 느낌?
   [02:21:48] 저는 일단 뭔가 할게 되게 많네요 생각보다.
   [02:21:52] 근데 아까 얘기한 세 가지
   [02:21:55] baseline
   [02:21:57] model checking baseline을 만들기 세 가지 있잖아요.
   [02:22:00] Wasm baseline을 지금 확산하고 있는 건 거의 잘하고 있고요.
   [02:22:03] 네.
   [02:22:04] model checking baseline은 object wrapper 씌우고.
   [02:22:06] 네.
   [02:22:08] 근데 object wrapper에 씌운다는 것은 Wasm의 커뮤니케이션을 위한 API가 포함됐다는 걸 가정하는 거고요.
   [02:22:16] 네.
   [02:22:17] 그래서 제 생각에 스탠더더스는 굉장히 좋은데, Wasm 자체에 커뮤니케이션을 위한 라이브라리가 있다면,
   [02:22:24] 네.
   [02:22:25] 그러니까 커뮤니케이션이나 API가 왔음 자체에 존재한다면
   [02:22:30] 뭐 그것이 제일 나은데.
   [02:22:33] 뭐...
   [02:22:35] 뭐 그게 없다는 건 볼 수 없군.
   [02:22:38] 뭐 하여튼 그래서 그 왔음의 커뮤니케이션, API를 가정하고
   [02:22:42] 기존에 존재하는 걸 가져오도 우리가 그냥 하던가.
   [02:22:46] 그래서 그 아까 전에 정의한 object wrapper하고 같이 있는 데에
   [02:22:49] 제가 왔음의 시민트에서 정의하고요.
   [02:22:51] 리데스 학생이 한 것과 동일한 것 쓰면 되고요.
   [02:22:55] 그다음에 invisible transition reduction을 하고, partial order reduction을 하고. 딱 여기까지는 금방 끝날 수가 있는 거긴 하거든요. 그러면 다 하는 거고 사실은. 끝난 거고요. 그다음에 실험만 하면 되는 거죠. [일부 불확실]

   [02:23:20] 논문 가제와 제출 일정 논의

   [02:23:20] 알겠습니다. 일단은, 그래서 가제는 “Model Checking of Distributed Applications Written in Transition-Based SpecTec” 이러면 되는 거죠.
   [02:23:39] 알겠습니다.
   [02:23:43] 네. 일단 내년 OOPSLA를 쓰면 좋겠지만
   [02:23:47] 뭔가 촉박할 것 같고요, 개인적으로.
   [02:23:50] 아니 별로 안 추팍할 수도 있어.
   [02:23:51] 근데 그걸 모르지.
   [02:23:52] 라이팅에 시간이 걸릴 수도 있을 것 같아서.
   [02:23:55] 아, 라이팅. 라이팅은 요새 시험이 안 걸리더라고. 처음이요. 그래서... 아, 근데 하기엔 그거 좀 이야기하겠다. 처음부터 너무 AI 쓰는 건 좀 그렇구나. 네. 맞아요. 그 AI를 안 쓰고 라이팅을 시험 걸려요. 그래서 제가 아마 좀 현실적인 타겟이 안 내면 TACAS 정도 생각을 원하긴 합니다. 학생이 지금 몇 학기 지났나요? 한 학기 지났나요? 네.
   [02:24:25] 사실은 가장 좋은 건 학생한테
   [02:24:29] [QE로 들림]를 면제받는 거잖아.
   [02:24:31] 네 저도 그것 때문에.
   [02:24:33] 근데 내년 TACAS 하면 [QE로 들림]를 면제받는 거 안 될 거 같은데?
   [02:24:36] 내년 TACAS 3학기잖아요.
   [02:24:38] 네 맞습니다.
   [02:24:39] 그럼 봐야 돼. 그때 [QE로 들림]를 봐야지.
   [02:24:42] 근데 그러면 제가.
   [02:24:45] [QE로 들림]를 면제되는 거는
   [02:24:47] 사실 내년 4월에 두 개의 학회가 있긴 있어요.
   [02:24:51] OOPSLA도 있고 FM도 있거든요. 근데 둘러서 4월이야.
   [02:24:57] FM 2027. 사실 되게 좋은 학회지만 한국에서는 약간 좀 좌평가 되는 학회죠.
   [02:25:03] 사실 개인적으로는 OOPSLA에 필적한다고 보거든요.
   [02:25:07] OOPSLA가 약간 안 좋을 수도 있긴 한데 OOPSLA가 약간 쇠퇴한 학회라서 상대적으로.
   [02:25:11] 쇠퇴했다는 게 뭐냐면 뭐라고. academic prestige 10년에 약간 쇠퇴한 느낌이죠.
   [02:25:16] 규모가 큰 건 맞는데 너무 조금...
   [02:25:19] 잡탕?
   [02:25:22] 제가 방학 때...
   [02:25:25] FM이 있는데 그것도 4월이에요.
   [02:25:29] 그래서 약간 좀 그런데.
   [02:25:31] 그러면 SAS...
   [02:25:33] OOPSLA가 언제예요?
   [02:25:34] OOPSLA가 4월 7일입니다.
   [02:25:37] 6일인가 7일인가.
   [02:25:38] FM은 4월 15일 거라서 똑같네요.
   [02:25:41] SAS가 한 5월 초 정도?
   [02:25:46] 뭐 거기도 근데 정첩분석이 아니라서
   [02:25:51] 저기 개념적으로 정첩분석
   [02:25:55] 네. 널 수 있긴 하죠. 미세사 학생은 사실 거기 냈던 이유가 졸업요건 어쩔 수 없어서.
   [02:26:04] 아. 자, 이번 방학에 열심히 해보겠습니다. 네. 근데 뭐 그냥 봐두면 되죠. 안 보고 싶긴 해서. 네.
   [02:26:19] 아...
   [02:26:21] 그럼 그래요 그러면
   [02:26:22] 네
   [02:26:25] 오케이 여기까지 한번 이렇게 기대했는데
   [02:26:27] 네 감사합니다 교수님
   [02:26:29] 네
   [02:26:30] 감사합니다
   ```
