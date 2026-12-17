# Technique B Plan

0. Baseline 확인:
   - typecheck에 [memo]를 붙이거나 membership으로 바꾸기 (효과는 프로파일링으로 확인하기)
      - 효과가 없다면 왜 없는지 확인
   - 피보나치 30~100 결과 확인 -> 왜 숫자가 커질수록 우리 도구가 인터프리터보다 느려지는지 "이유를" 확인
   - 번역기가 Wasm 이름에 의존하지 않는지 난독화 테스트로 확인하기

1. 자동 PE: 조건 제거와 θ 분할
   1. 적용 조건 점검: 생성 코드가 Maude의 narrowing/variant 조건을 만족하는지 직접 돌려서 확인하고 표로 만들기
      - rule 왼쪽이 constructor term인가
      - 조건에 쓰인 equation이 FVP인가 (typecheck, size 등)
      - narrowing에 쓸 focus rule이 rl인가 (지금 67개가 crl)
      - AU 리스트에서 incomplete 경고가 나는가
      - narrowing 대상 rule이 topmost인가
   2. θ 분할 자동화 (ctxt-instrs-heat):
      hint(substitution_partition) 없이 k_heatcool_proper만 붙여 번역
      그 다음
      - rewrite 조건(identifyFocus)에 narrowing을 걸어 경우를 나눈다
      - guard에 variant를 걸어 θ1, θ2만 남긴다 (θ3은 자동으로 빠짐)
      - 그 결과를 지금 hint로 만든 heat-1, heat-2와 비교한다
      - 먼저 해결할 것: guard를 variant로 쓸 수 있는 형태로 내보내기 (_or_, _=/=_는 variant에 쓸 수 없음)
   3. 모든 rule의 조건 제거
      - 모든 crl에 같은 방법을 적용
      - rewrite 조건은 narrowing으로, equational 조건은 variant로 처리
      - sound하고 complete할 때만 적용하고, 안 되는 rule은 이유와 함께 그대로 두기
   4. 자동 unfolding
      - 여러 step narrowing으로 Step -> Step/ctxt-instrs -> Step/pure -> Step_pure을 rule 하나로 합침
      - 도구는 번역기 밖에 Maude 메타레벨 모듈로 만든다 (metaNarrowingApply, metaNarrowingSearch)
      - 번역기 안에서 정적 분석을 하지 않는다는 원칙과도 맞는다

2. ITR
   - Farzan–Meseguer 논문의 조건을 확인
   - 조건을 만족하는 결정적 rule만 equation으로 바꾸기
   - proof obligation은 narrowing으로 줄이기 (교수님 제안)

3. 증명과 writing (1차)
   - 번역 1단계(SpecTec → crl)와 2단계(heat/cool)의 correctness 증명 스케치를 쓴다
   - PE, unfolding, ITR이 결과를 보존한다는 근거를 정리한다
      - 근거는 stuttering bisimulation이고, "빠뜨린 경우가 없다"는 narrowing과 variant의 completeness가 뒷받침한다
   - hint마다 requirement와 guarantee를 표로 정리한다
   - 논문 3장(translation)과 4장(자동 최적화) 초안을 쓴다

4. POR과 model checking
   - object wrapper(in/out 버퍼, store)를 만든다 (SAS PLC 논문)
   - POR을 적용한다 (Principles of MC 8장, 교수님 JLAMP 논문)
   - 표준 분산 벤치마크를 Wasm으로 옮겨 model checking한다 
   - PE, ITR, POR이 상태 수와 시간을 얼마나 줄이는지 측정한다

5. writing (최종)
   - 측정 결과를 정리하고 논문을 완성
