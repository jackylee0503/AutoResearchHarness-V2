# GoT 확장 연구 계획 — 계산 가능한 grain of truth에서 오라클이 필요한 곳

작성 2026-12-09. **2026-12-11: 핵심 5칸 판정 완료 → 논문 집필 계획 [PAPER_PLAN.md](PAPER_PLAN.md).** 출발점: 프리프린트 Theorem 4 (`t3_finite_proof`). 이전 연구 요약은 [PRIOR.md](PRIOR.md), 문헌은 [literature/](literature/) (신규분은 [13](literature/13_오라클_경계_신규문헌_2026-12-09.md)).

## 1. 질문

오라클 없는 계산 가능 에이전트는 고정 보편 사전 아래에서 균일 ε-최적일 수 없다(Thm 4). 반사 오라클이 있으면 가능하다(LTF 2016, Wyeth 외 2025).
**그 사이 어디에서 갈리는가**를 보이는 것이 목표다. 방법은 Thm 4의 가정을 하나씩 빼 보고, 결론이 깨지는지 살아남는지를 정리로 확정하는 것이다.

## 2. 가정 분해표 (연구 전체의 지도)

| 가정 | 내용 | 과제 | 현재 상태 |
|---|---|---|---|
| H1 | 고정 접두 컴파일 (Def 2(ii)) | 1 | **CLOSED** — 표준(adjunction) UTM 정의에서 나옴 (`got-batch1` `P2=SOLVED`) + 보편 혼합 자기지배(1b) + End-to-End `ξ_lsc` 합성 정리(`UniversalLSCImpossibility.lean`) Lean 4 완증명·공리 3개 감사·`gate lock` 완료. *(결정론 위 임의 가중치 1c는 별도 OPEN)* |
| H2 | 상대 클래스 = 결정론 프로그램 | 2 | **CLOSED** — 조건부 l.s.c. 확률 상대 보편 혼합 `ξ_lsc`에서 불가능 유지 (`got-batch2` `P1+P2=SOLVED` + End-to-End 합성 정리 `UniversalLSCImpossibility.lean` + 비공허/날카로움 증명 완결, 공리 3개, `gate lock` 완료) *(결합 l.s.c.는 별도)* |
| H3 | (G1) 0-반격 + 종료 = 보수 0 | 5 | 추상 기계: 빼면 FALSE (종이). 유효 기계: OPEN |
| H4 | 믿음 = 반측도 (측도 아님) | 5 | **CLOSED** — 측도 사전에서도 모든 게임(0-보안 포함)에서 불가능: H4-a `measure_prior_impossibility` (`H4MeasureImpossibility.lean`; `got-batch6` `H4A` + `Task1b2.target`, 수리 1회 기록), paranoid PASS, `gate lock` + H4-b T2+ (`got-batch1`). 얇은 사전(H4-c)·일반 MM은 `Open Problems`. 기준: [H4_COMPLETION_CRITERIA_DRAFT.md](H4_COMPLETION_CRITERIA_DRAFT.md) |
| H5 | π의 행동 확률을 계산할 수 있음 (Def 1) | 4 | **PARTIAL (확정, 미리 정한 반증)** — **제1 파단점.** (A) 추상 충분성 `H5Abstract.abstract_impossibility`: 임의의 닫힌 클래스 𝒞에서 `DetEst_𝒞` 정책은 균일 불가능 (`H5AbstractImpossibility.lean`; `got-batch7` `H5AN` near-one + `got-batch5` `n2`), Task1b2·3A를 따름정리로 재유도 (`H5Corollaries.lean`), paranoid PASS, `gate lock`. (B1) `BRClosed → ¬DetEst` · (A′) 샘플러 붕괴: `got-batch5` P2·P3 Lean SOLVED. (B2) `∃O ∀δ∈[0,1)` 반박 (Lemma T, 재검토 PASS) → 가산 `S`에 대한 양성형만 성립. 기준: [H5_COMPLETION_CRITERIA_DRAFT.md](H5_COMPLETION_CRITERIA_DRAFT.md), 선행연구 [literature/17](literature/17_H4_H5_선행연구_2026-12-11.md) |
| H6 | 균일 최적성 (도달 가능한 모든 이력) | 3 | ex ante는 가능(Leike 5.13), Foster–Young 2003 가설 검정형은 오라클 없이 가능 |
| — | 에이전트 계산 수준 (튜링 오라클 X) | 3 | **CLOSED** — **임의의** 결정론적 오라클 `X : ℕ → Bool`에서 불가능 유지. End-to-End 합성 정리 `oracle_relativized_impossibility` + `oracle_x_non_vacuity_and_sharpness` (`OracleXImpossibility.lean`; `got-batch3` `P2=SOLVED` + 3A 전체 정리 `Task3A.lean`), 공리 3개, `lake comparator --paranoid` PASS, `gate lock` 완료 |

최종 결과물은 이 표의 모든 칸에 "필요 / 불필요 / OPEN + 반례 또는 증명"이 채워진 상태다.

## 3. 과제별 계획

각 항목은 **질문 → 타깃 진술 모양 → 예상 (추측, 확신도) → 수단 → 의존 관계** 순서다.

### 과제 4. Reflective oracle과의 관계 (진단, 먼저)
- **질문:** Thm 4의 증명을 LTF/Wyeth의 정의 아래로 옮기면 정확히 어느 단계가 끊기는가?
- **방법:** 증명에서 계산 가능성이나 의미론을 쓰는 지점을 모두 나열하고, 각 지점을 LTF의 클래스 M^O_refl 정의와 대조한다.
  - K가 π를 시뮬레이션: `exists_pure_selector`, `detect`, `b_min`, `certifiedSupport`
  - 래퍼: `prefixCompile`, `finiteMarkerCut`
  - 종료 = 0 처리: evidence, 반측도 결손
  - ρ의 계산 가능성
- **산출물:** 끊기는 단계 표와, 그 단계를 고정한 채 나머지를 오라클로 상대화하면 무엇이 남는지에 대한 종이 논증.
- **수단:** 종이 세션 1회 (A/B 두 모델 → 교차 공격). Lean은 쓰지 않는다.
- **의존:** 없음. 1, 3, 5의 방향을 정한다.

### 과제 1. Prefix-compilation 완화 — 문헌 확인 완료 (2026-12-09, [literature/14](literature/14_과제1_보편기계_정의_확인_2026-12-09.md))
- **확인 결과:** 표준 정의("universal by adjunction", WSH Def 2)에서 Def 2(ii)가 바로 나온다 [분석]. 그래서 Thm 4는 이미 모든 adjunction-보편 기계를 덮는다. **프리프린트의 "강한 구조 가정" 서술을 고쳐야 한다** (Definition 2 뒤 문단, §7).
- **타깃 (재정의):**
  - 1a: adjunction ⇒ Def 2. **Lean 형식화 완료 (`got-batch1`, `P2=SOLVED`, 2026-12-09).** 프리프린트 문구 수정만 남음.
  - 1b: 확률 환경 위 보편 혼합 / 보편 지배 사전에서 Thm 4. 자기 지배 ξ ≥ c·ξ∘f가 래퍼를 대신한다. 관건은 합성 환경이 l.s.c.인가 (~60%). **과제 2와 합친다.**
  - 1c: 결정론 프로그램 위 임의의 양수 가중치 사전, 사전별 마진: OPEN (~50/50). w_q 계열에서 단일 사전 반례부터 찾는다.
  - 1d: ε는 U에 대해 균일하지 않다 (LH-COLT Thm 7 + WSH Lemma 13의 게임판). 짧은 종이 논증으로 Remark 6을 보강한다 (~85%).
- **의존:** 1b는 과제 2와 같은 정리가 된다. 1c는 과제 4 결과와 무관하게 진행할 수 있다.

### 과제 2. Stochastic opponent
- **타깃:** 사전을 l.s.c. 연대기 반측도 혼합(ξ)으로 넓혀도 Thm 4가 성립한다(마진은 U, G에만 의존).
- **예상:** 성립 (~75%). K가 여전히 클래스 안에 있다.
- **관건:**
  - 래퍼를 ν ↦ ν∘f로 일반화하기.
  - 확률적 일관 성분의 가능도가 재생 트리에서 줄어드는 정도를 상계하기.
  - 클래스를 "조건부가 l.s.c."(LTF의 M)로 할지 "결합 l.s.c."로 할지 정하기 (LH15c Thm 6).
- **수단:** 종이 → Lean (작업량 가장 큼).
- **의존:** 과제 1의 인터페이스를 쓰면 중복이 줄어든다.

### 과제 3. 불가능성과 필요조건
- **타깃 A (상대화):** ∀ 튜링 오라클 X에 대해, X-계산 가능 정책은 X-상대화 보편 사전 아래에서 실패한다.
  - 예상 ~80%.
  - 성립하면 "계산력을 올리는 것만으로는 안 된다"는 필요조건이 된다.
  - Lean: Mathlib의 `RecursiveIn`/`TuringReducible`이 v4.36 Mathlib에 있는지 먼저 확인한다. 없으면 종이로 한다.
- **타깃 B (게임 조건):** MM 조건만으로 되는가. 4×2 반례가 현재 증명 전략을 깨므로, 새 전략을 찾거나 진짜 반례를 만든다.
- **타깃 C (최적성 개념 사다리):** ex ante(가능) ⊂ ? ⊂ 균일(불가능)인 중간 개념에서 경계를 찾는다. 예: π 자신의 측도로 거의 모든 이력.
- **역할:** 1, 2, 4, 5의 결과를 지도 하나로 묶는 정리 모음.

### 과제 5. Zero-counter와 measure-valued
- **(G1) 제거:** P_len 같은 유효 기계에서 보수가 모두 양수인 게임의 경우. 추상 기계 반례는 `(p,u) ↦ eval`이 공동으로 계산 불가능하다는 점을 쓰므로 그대로 옮겨지지 않는다.
- **측도판 (T2):** 측도 믿음 + 계산 가능 무작위 정책에서 δ와 무관한 ε를 얻는다. 또는 1/(1−δ) 손실이 피할 수 없다는 tight 반례를 만든다.
- **수단:** 종이 전용. Mathlib에 merging(Blackwell–Dubins)이 없다.
- **의존:** 과제 4의 결과(§4 가설 B)에 따라 이 과제가 중심이 될 수 있다.

## 4. 과제 4 진단 결과 (2026-12-09 세션, [sessions/task4-20261209-0052/synthesis.md](sessions/task4-20261209-0052/synthesis.md))

세션 전 가설은 H5(표본 vs 확률)와 B(측도 완성)였다. 결과는 아래와 같다. **[검증]**은 내가 Lean 소스로 직접 확인한 것, 나머지는 세션의 종이 논증이다.

1. **제1 파단점은 결정론적 Def 1 → `exists_pure_selector`다.**
   - Def 1이 결정론적 근사기를 주면 순수 선택자가 나온다. 반사 오라클 에이전트의 클래스는 Purity를 어긴다(Wyeth §8 대각화). 그래서 오라클로 상대화하면 K를 만들 수 없다.
   - 이 단계는 작은 δ 분기에서 이미 쓰인다. 래퍼나 종료 의미론보다 먼저 깨진다.
   - H5의 "확률 근사 자체가 불가능" 판은 틀렸다. 완성된 O-샘플러에서는 이진 탐색으로 확률 1 근사가 된다(O-estimability). 깨지는 것은 **결정론성**이다.
2. **가설 B(완성이 본질)는 단독 설명으로는 틀렸다.** 측도 사전으로 바꿔도 계산 가능 에이전트는 여전히 실패한다.
   - **양수 보안가치 정리 (T2+, 종이):** G가 `RewardableZeroCounterGame`이고, 모든 열에 대해 ≥ g > 0을 보장하는 혼합 q가 있다고 하자(매칭 페니, RPS 포함). 그러면 ∃ε_G > 0 ∀ 측도 사전 P (계산 가능 결정론 상대를 모두 양수 가중치로 포함) ∀δ ∀ 계산 가능 π에 대해, 도달 가능 이력에서 계산 가능 ρ가 ε_G 넘게 이긴다. **ε가 δ뿐 아니라 P와도 무관하다.**
   - 증명: 무감지 분기에서 래퍼 대신 상수 보안 정책 C_sec ≡ q를 비교자로 쓴다. 측도 아래에서는 매 라운드 기대 보수가 g 이상이므로 W ≥ g이고, π의 안전 연속 가치는 F_s < 2τ + 3a < g − τ이다.
   - [검증] `undetected_safe_value`, `detected_mixture_loss`, `small_discount_marker_gain`은 추상 `FiniteSemimeasurePrior` 위에서 진술돼 있다. UTM에 묶인 것은 `marker_tree_evidence_floor` 하나뿐이고, 그 증명이 쓰는 것은 "K가 양수 가중치 성분이다 + 증거는 단조 감소한다"뿐이다. 일반 사전판으로 다시 쓰는 것은 작은 작업이다 [분석].
   - 왜 P와 무관할 수 있는가 [분석]: dogmatic prior의 "지옥"이 게임에서는 존재할 수 없다. 상대가 무작위화하는 비교자를 g 아래로 누를 수 없기 때문이다. 반측도의 종료(= 보수 0)만이 보안가치를 우회하는 지옥이다. 그래서 반측도판 Thm 4는 U에 의존하고, 측도판은 의존하지 않는다.
3. **결론 (오라클이 필요한 이유):** 반사 오라클의 본질적 역할은 (i) 반측도를 O-estimable 측도로 완성하는 것과 (ii) **정확한 동률에서 무작위화해 Purity를 깨는 것**이다. 매칭 페니에서는 (ii)가 결정적이다. 측도 완성만으로는 계산 가능 에이전트를 구하지 못한다.
4. **지도의 중심 칸 갱신:**

| 믿음 | 에이전트 | 결과 |
|---|---|---|
| 반측도 | 계산 가능 | 불가능 (Thm 4, ε는 U에 의존) |
| 반측도 | 결정론적 튜링 오라클 X | 불가능 예상 (상대화, 98%, 종이) |
| 측도 | 계산 가능, 인내심, 양수 보안가치 | **불가능, ε는 δ·P와 무관 (T2+, Lean 형식화 완료 `got-batch1` `P1=SOLVED`)** |
| 측도 | 계산 가능, 인내심, 0-보안 (G1)–(G4) 또는 일반 MM | OPEN (잔여 T2) |
| 측도 (O로 완성) | O-계산 가능 | 가능 (LTF, Wyeth) |
| 비완성 반측도 | O-계산 가능 | ∃U^O 불가능 (정지 가젯, 종이 95%), ∀U^O OPEN |

5. **해결 안 된 점** (synthesis §5): 두 진단이 래퍼 자기지배와 "종료=0 BREAKS" 표기에서 엇갈린다. Target 2a의 `prefixCompile` 적합성은 미검산. τ 상수 조건은 μ/16으로 조여야 한다 (`small_discount_marker_gain`의 a ≤ μ/16384).

(세션 전 가설 원문: H5는 "O에 대해 상대화해도 Def 1이 성립할 가능성이 높다", B는 "오라클의 본질은 반측도 완성". 둘 다 위와 같이 수정됨.)

## 5. 순서 (2026-12-09 갱신 — Batch 분할 확정, 상세는 [BATCH1_TARGET_SPEC.md](BATCH1_TARGET_SPEC.md))

### Batch 1 (첫 실전 무인 루프 — ✅ 완료, 2026-12-09 `got-batch1`)
1. **T2+ 검증 → Lean (`P1=SOLVED`, 완료).**
   - (a) 새로움 확인: **완료** ([literature/15](literature/15_새로움_확인_T2plus_2026-12-09.md)). 선점 없음. 단 Nachbar 1997 Remark 7이 MP에 대해 증명 없이 주장 → "Remark 7의 증명 + 일반화 + δ·P 균일성 + 형식화"로 위치. 등급 4. 남은 위험: Nachbar 2005 출판본, Remark 7 피인용 추적.
   - (b) 무인 루프 실행 및 검증 완료 (`got-batch1`: `P1=SOLVED`, 164 calls / ~6h 39m, gate 위반 0건, `replay` 100% 일치). 상세는 [BATCH1_TARGET_SPEC.md](BATCH1_TARGET_SPEC.md) §5.
2. **과제 1a (adjunction ⇒ Def 2) (`P2=SOLVED`, 완료).**
   - 무인 루프 검증 완료 (`got-batch1`: `P2=SOLVED`, 13 calls / ~13m). `harness promote`로 Batch 1 증명 **20개 전체 `Library/got-batch1/` 승격 + `gate lock` 완료**. 프리프린트 문구 수정 남음.

### Batch 2 (✅ 완료 — 2026-12-10 `got-batch2`, H1·H2 완결 배치)
3. **과제 1b + 2 (`P1`: `Task1b2Statement` + `P2`: `LSCUniversalMixtureBridgeStatement`) — 둘 다 `SOLVED`!**
   - `P1` (`Task1b2Statement`): 42 calls / ~2h 35m (9,323s), `SOLVED`. `CoversComputablePureOpponents ∧ PreprocessorSelfDominating`을 만족하는 임의의 확률적 반측도 혼합 `P`에서의 균일 불가능성.
   - `P2` (`LSCUniversalMixtureBridgeStatement`): 5 calls / ~7.6m (458s), `SOLVED`. 모든 조건부 l.s.c. 확률 상대 반측도를 포괄하는 보편 혼합 `ξ_lsc`가 위 조건을 만족한다는 존재/연결 정리.
   - **검증 및 승격**: Split assembly `6/6` (100%), Gate `PASS=11 / FAIL=0 / VIOLATION=0`, `harness replay` 100% 일치(`events=53`). `harness promote`로 11개 모듈 전체 `Library/got-batch2/` 승격 완료.
   - **End-to-End 합성 (`CLOSED`)**: `Library/GrainOfTruth/Games/{Task1b2,LSCUniversalMixture,UniversalLSCImpossibility}.lean`에 `P1`+`P2` 합성 정리 `universal_lsc_stochastic_impossibility` 및 `universal_lsc_non_vacuity_and_sharpness` 작성 → `lake build` 무오류 완료(6,169 jobs), 공리 감사 `[propext, Classical.choice, Quot.sound]` 확인, `gate lock` 갱신 완료 (**§6.2 Batch 2 완료 정지조건 전부 충족**).

### Batch 3+ (현재 단계 — Batch 2 완료 후 진행)
4. 과제 3A 상대화 (결정론적 튜링 오라클 `X`): 종이 증명 먼저. Lean은 `ComputableIn` 기반 작업 비용을 보고 정한다.
   - **종이 증명 완료 (2026-12-10)**: [BATCH3_3A_PAPER_PROOF.md](BATCH3_3A_PAPER_PROOF.md). 상대화 원리(정리 R): Batch 2 증명은 계산가능성을 닫힘 C1–C5로만 쓰며 `ComputableIn (oracleSet X)`도 이를 만족. Mathlib에 `ComputableIn.comp/pair/nat_rec`이 없어 닫힘 계층(150–300줄)이 선행 과제.
   - **P1 `NonVacuity.lean` 강화**: 모든 `X`에서 두 가정 동시 만족 사전 + 확률 성분, `X`-계산 가능 정책 존재, 비계산 `X`의 엄격성, RPS 날카로움 (sorry 0, 표준 공리 3개, gate check `ok`).
   - **무인 루프 (`got-batch3`, 2026-12-10)**: `P2=SOLVED`, `P1=PARTIAL`(65 calls). PARTIAL은 청사진 분할 탓: `n11`(near-one 경우)의 증명이 분할 가정 `n ≥ 3`·밀집 가정을 실제로 쓰지 않아 모든 `n`을 이미 덮었는데, `n = 2` 칸이 따로 열린 채 남음. 같은 문제의 재실행 `got-batch3b`(토큰 측정용, 57 calls)도 `PARTIAL`.
   - **수동 조립 (`CLOSED`, 2026-12-11)**: `n11`에서 쓰지 않는 가정 두 개를 지우고 `n2`(유계 할인)와 합쳐 `Task3ARelativizedStatement` 전체 증명 ([lean/Task3A_target_manual.md](lean/Task3A_target_manual.md)) → `gate verify-root` PASS (paranoid·공리·NonVacuity 전부). `harness promote`로 `got-batch3` 9개 승격. `Library/GrainOfTruth/Games/{Task3A,Task3AUniversalMixture,Task3ANonVacuity,Task3AMixtureNonVacuity,OracleXImpossibility}.lean`에 End-to-End 합성 정리 `oracle_relativized_impossibility`(∀ X, P2 ∘ P1)와 `oracle_x_non_vacuity_and_sharpness` 작성 → `lake build Library` 무오류(6,298 jobs), 공리 `[propext, Classical.choice, Quot.sound]`, 합성 정리 두 개 `lake comparator --paranoid` PASS(커널 5종), `gate lock --library` 완료 (**§6.2 Batch 3 정지조건 충족**).
   - **하네스 버그 (수정됨)**: 러너가 루트 노드까지 `gate verify-leaf`로 검사해 `NonVacuity.lean`이 무인 실행에서 한 번도 검사되지 않았음 (Batch 2·3·3b 게이트 기록의 `non_vacuity`가 전부 `null`). 루트는 이제 `verify-root --side target|negation`으로 검사.
5. 잔여 T2 (0-보안, 일반 MM), 1c, Target 2b (`∀ U^O`), 과제 3C: Batch 2·3 이후 종이 탐색(잔여 T2는 종이 전용).

## 6. 그대로 이어 쓰는 규칙 및 완료 정지조건 (약한 Corollary 차단 게이트)

### 6.1 공통 거부 조건 (하나라도 걸리면 `CLOSED` / `SOLVED` 선언 금지)
에이전트가 임의로 문제를 약화시키거나 쉬운 특수 경우만 풀고 "완료"라 주장하는 것을 막기 위해, 모든 `Target.lean` 잠금과 최종 완료 판정은 아래 5가지를 **모두** 통과해야 한다.

1. **특수 게임 축소 금지:** 2×2 MP나 3×3 RPS 같은 단일 고정 게임에서만 증명하고 일반 정리 완료로 선언 금지 (`∀ (m n) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)` 등 목표 클래스 전체 양화 필수).
2. **제거할 가정 되살리기 금지:** 해당 칸이 빼려는 가정(예: 결정론 상대, 고정 UTM, 측도 제한, 유한 상태 상대)을 몰래 다시 넣거나, `ε`를 `δ` 뒤에 양화해 약화(`∀ δ, ∃ ε(δ)`)하는 것 금지. *(단, tight 반례로 `1/(1-δ)` 의존성을 반증하는 경우만 예외.)*
3. **비공허성 + 날카로움 필수 (`NonVacuity.lean`, `sorry` 0개):**
   - 가정된 구조체/조건을 만족하는 **진짜 비자명 인스턴스** 존재를 Lean으로 `sorry` 없이 증명해야 한다 (예: H2는 결정론이 아닌 진짜 확률 상대 `0 < moveMass < 1` 포함 필수; 3A는 비계산적 오라클 `X`에서도 비공허 필수).
   - 계산가능성(`π.Computable` / `X`-계산 가능)을 빼면 정확 베이즈 최적 정책이 존재함(sharpness)을 함께 증명해야 한다.
4. **균일 최적성 유지 (BANNED-01~04):** 도달 가능한 모든 이력(`0 < π.historyMass h ∧ 0 < G.evidence P h`), 정규화 가치(`G.normalizedValue`), 계산 가능 무작위 정책(`π.Computable`) 포함. ex ante / on-path로 약화 금지 (과제 3C의 사다리 비교 자체만 예외).
5. **End-to-End 합성 정리 필수:** 추상 인터페이스 정리만 풀고 끝내지 말고, 실제 문헌 객체(예: `ξ_lsc`)에 적용한 **최종 합성 `theorem`**이 Lean 4 `--paranoid`를 통과해야 해당 칸을 `CLOSED`로 승격한다.

### 6.2 최종 문제별 완료 정지조건 (Milestone Stop Criteria)

| 마일스톤 | `CLOSED` 판정 필수 조건 (미달 시 `PARTIAL` 또는 `OPEN` 유지) |
|---|---|
| **Batch 2 (H1·H2 완결)** | `P1` (`Task1b2Statement`) `--paranoid` PASS **AND** `P2` (`LSCUniversalMixtureBridgeStatement`: **모든** l.s.c. 확률 상대 포괄) `--paranoid` PASS **AND** 두 정리를 합성한 `ξ_lsc` 최종 불가능성 정리 Lean 통과. `P1`만 풀리면 `H2 = PARTIAL`로만 기록. |
| **Batch 3 (3A: 튜링 오라클 `X`)** | **임의의(arbitrary) 결정론적 오라클 `X : ℕ → Bool`**에 대해 `∀ X` 균일 불가능성 증명(특정 오라클 1개나 계산 가능 `X`만 다루는 약한 버전 즉시 기각). Mathlib `ComputableIn` 인프라가 부족함이 실측된 경우에만 Red Team 교차검증 `PASS`(갭 0건) 종이 증명으로 대체. |
| **H5 (Purity = 정확한 파단점)** | 풍부한 사전(`CoversPure_𝒞 ∧ SelfDom_𝒞`) 아래 **(A)** 추상 충분성: 닫힌 𝒞 + `Purity_𝒞` ⇒ 균일 불가능, Task1b2·3A를 따름정리로 재유도 (Lean). **(B1)** 임의 메커니즘: `BRClosed(Π,P) → ¬Purity_𝒞(Π)` (Lean). **(A′)** 거의 확실히 멈추는 계산 가능 샘플러 ⇒ `Policy.Computable` (Lean). **(B2)** 반사 오라클이 Purity 외 모든 가정 + BR-닫힘을 같은 강도로 만족 (종이 + 레드팀 PASS 갭 0건). 전부 충족 시 `CLOSED`, B2 없으면 `PARTIAL`. 빈약한 클래스·최적성 개념 변경·Purity 외 가정 파괴로 보인 가능성은 기각. 이력별 최적성 변환 실패 시 `PARTIAL`. |
| **H4 (믿음 = 반측도)** | **(H4-a)** `IsMeasureKernel`인 성분만 갖고 `CoversComputablePureOpponents ∧ PreprocessorSelfDominating`를 만족하는 측도 사전 존재(`1 < n`이면 확률 성분 포함) Lean `--paranoid` PASS + `Task1b2.target`과 합성 **AND (H4-b)** T2+ (`got-batch1` P1, 완료). 0-보안 게임의 얇은 사전(H4-c)과 일반 MM은 `Open Problems`. 상세 [H4_COMPLETION_CRITERIA_DRAFT.md](H4_COMPLETION_CRITERIA_DRAFT.md). |
| **Batch 4 (잔여 T2 / 1c / 2b / 3C)** | 각 항목은 **(a) 일반 정리 증명** 또는 **(b) 명시적 반례(게임 + 정책 + `ε`-최적성 증명)** 둘 중 하나로 닫혀야 함. 스케치·추측·특수 예시만 있으면 `OPEN` 유지. |
| **전체 연구 최종 정지조건 (논문 집필 진입)** | §2 표의 **핵심 5칸 (`H1`, `H2`, `H4`, `H5`, `오라클 X`)이 전부 위 게이트를 통과해 `CLOSED`이거나, 기준 문서가 미리 정한 반증으로 `PARTIAL`이 확정된 칸**(현재 H5: H5-A·B1·A′ Lean + B2 반증 R1, 2026-12-11 사용자 확정; 반증은 본문 결과로 싣는다) + 모든 Lean 정리 `lake comparator --paranoid` `VIOLATION=0` + `harness replay` 100% 일치. 잔여 칸(`H3`, `H6`, 0-보안/일반 MM)은 닫힌 것만 본문에 넣고 미해결분은 `Open Problems`로 명시 후 **정지(무한 확장 금지)**. |

### 6.3 참조 제약
- 진술 설계 제약: [literature/08](literature/08_다음_타깃_브리프.md) §4.
- 금지 꼼수 BANNED-01~04: [PRIOR.md](PRIOR.md) §6, 원문은 이전 저장소 `LAB_NOTE.md` §2.
- 새로움 주장 금지 목록: [PRIOR.md](PRIOR.md) §5.
- 타깃을 잠그기 전에 각각 선점 문헌을 다시 확인한다 ([13](literature/13_오라클_경계_신규문헌_2026-12-09.md) 끝).

## 7. 결정 기록

- 2026-12-09: 사용자가 과제 5개(prefix-compilation 완화, stochastic opponent, 불가능성·필요조건, reflective oracle 관계, zero-counter·measure-valued)를 정함. 가정 분해 틀과 4→1→2→3→5 순서를 채택함.
- 2026-12-09: H5 가설을 약화하고 가설 B(측도 완성)를 주 가설로 둠. 과제 4에서 확인한다.
- 2026-12-09: 과제 4 진단 결과 가설 B는 단독 설명으로 기각. 제1 파단점은 결정론적 Def 1(Purity). 측도판 T2+(양수 보안가치, ε가 δ·P와 무관)가 종이에서 참으로 나와 최우선 타깃이 됨.
- 2026-12-09: 첫 실전 무인 루프는 Batch 1(T2+ + 과제 1a)로 먼저 진행하고, 나머지 3개(1b+2, 3A, 잔여 T2/Target 2b)는 Batch 1 완료 후 Batch 2+로 진행하기로 확정([BATCH1_TARGET_SPEC.md](BATCH1_TARGET_SPEC.md)).
- 2026-12-09 (저녁): Harness v2.1 리팩토링(`4f6dceb`, `14b4094` — Lean 정의 자동 주입, 병렬 스케치 + `REVISE` 루프, 단순 리프 Fast-track, 2-풀 graceful degrade, `gemini-4-neon-medium`, SVG DAG 대시보드) 적용 후 Batch 1 (`got-batch1`) `P1`+`P2` 전부 `SOLVED` 및 `Library/got-batch1/` 20개 파일 승격·잠금 완료.
- 2026-12-10 (새벽/아침): Batch 2 (`got-batch2`, `P1=Task1b2Statement` + `P2=LSCUniversalMixtureBridgeStatement`) 무인 루프 완료 — `P1`/`P2` 전부 `SOLVED`, Split assembly 6/6 (100%), Gate `PASS=11 / FAIL=0 / VIOLATION=0`, `harness replay` 100% 일치(`events=53`). `Library/got-batch2/` 11개 파일 승격 + `gate lock` 완료. 상세 현황은 [CURRENT_STATUS.md](../../context/CURRENT_STATUS.md).
- 2026-12-10: 3A는 종이 증명 후 잠그기로 순서 확정. 종이 증명 작성, P1 NonVacuity가 §6.1-3(가정 만족 가능성) 미달이라 재작성, informal 가이드 정정 후 `got-batch3` 재잠금.
- 2026-12-10: H5 완료 기준 확정. Q1 = Purity를 깨는 임의 메커니즘으로 일반화(Purity ⊥ BR-닫힘 양립 불가 정식화), Q2 = 증인(반사 오라클) 부분은 종이 + 레드팀으로 닫기 허용, Q3 = 이력별 최적성 변환 실패 시 `PARTIAL`.
- 2026-12-11: 3A(오라클 X) `CLOSED`. `got-batch3` `n11` + `n2` 수동 조립 후 End-to-End 합성 정리 Library 편입·`--paranoid`·`gate lock`. 핵심 5칸 중 `H1`·`H2`·`오라클 X` 닫힘, `H4`(0-보안·일반 MM)·`H5`(`PARTIAL` 예정) 남음.
- 2026-12-11: 게이트가 `structure`/`inductive`/`class`를 받게 수정(harness-gate `8d9c626`), 하네스 루트 검사를 `verify-root`로 변경. `got-batch5` (H5-A·B1·A′) 잠금·무인 실행 시작. Lemma T 재검토 PASS. H4 완료 기준 초안과 H5 최종 정지조건 처리안 작성(사용자 확정 대기).
- 2026-12-11: 사용자가 권고안 전부 채택. H5 기준 l.50(DetEst 양화 분리)·l.55(PARTIAL 문구)·결정 4(존재 증명이면 충분) 확정. H4 `CLOSED` = H4-a ∧ H4-b. 최종 정지조건에 "미리 정한 반증으로 확정된 `PARTIAL`" 허용. H4-a는 `got-batch6`(`H4A`)으로 `got-batch5`와 병렬 실행.
- 2026-12-11: `got-batch6` H4A SOLVED(결과 파일은 병렬 실행 사고로 손상 → 수동 수리 후 게이트 PASS), `measure_prior_impossibility` paranoid PASS·`gate lock` → **H4 `CLOSED`**. `got-batch5`: H5-B1·A′ SOLVED, H5-A PARTIAL. 하네스 `266cc77`(게이트 바이트 고정, `lean_proj` 런 잠금). 이후 배치는 순차 실행.
- 2026-12-11: `got-batch7` (`H5AN`, near-one만 분리, 혼합 정책 처리 경로를 안내문에 명시) 1회 SOLVED (4 calls, 12m). `abstract_impossibility` 조립 + Task1b2·3A 따름정리, paranoid PASS, `gate lock` → **H5 `PARTIAL` 확정**. 핵심 5칸 모두 판정 완료, 최종 감사(replay 7개 런 전부 일치, Library paranoid 전수 재검사) 진행.
- 2026-12-11: 최종 정지조건 도달(핵심 5칸: `H1`·`H2`·`H4`·`오라클 X` `CLOSED`, `H5` 확정 `PARTIAL`; replay 7개 런 일치). 논문 집필 계획 [PAPER_PLAN.md](PAPER_PLAN.md) 작성. 권고: 새 논문, arXiv 우선, 하네스는 Formalization 절과 부록에.
