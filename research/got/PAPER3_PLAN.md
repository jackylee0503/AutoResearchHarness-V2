# Paper 3 연구 계획 & 완료 정지조건 — "Putting Reflective Oracles on Trial"

작성: 2026-12-11. 선행 문헌 검토: [literature/18](literature/18_Paper3_반사오라클_선행연구_2026-12-11.md).
출발점:
- **Paper 1** (`paper1_preprint.pdf`, 100% Lean): 고정 접두 컴파일 보편 사전 아래 최초의 균일 불가능성 (`t3_finite_proof`).
- **Paper 2** (`paper2_preprint.pdf`, 100% Lean): 가정 분해 지도 (`H1`, `H2`, `H4`, `Oracle X`, `H5-A/B1/A′`) — `DetEst_𝒞`가 공통 충분 메커니즘이며 `BRClosed`와 양립 불가.
- **Paper 3 (본 계획):** LTF(2016)·Wyeth et al.(2025)이 제시한 **반사 오라클(Reflective Oracle) 해법의 구조적 취약성과 숨은 특권 가정**을 정식 정리와 Lean 4(`--paranoid`)로 해부한다.

---

## 1. 핵심 질문

반사 오라클 해법이 Grain of Truth를 회복하기 위해 몰래 요구하는 세 가지 특권 가정:
1. **특권 P1 (공유 오라클):** 모든 플레이어가 정확히 동일한 비계산적 반사 오라클 $O$를 공유한다 ($O_1 = O_2$).
2. **특권 P2 (할인율 가산성 & 오프서포트 구조):** 할인율 $\delta$가 추정 가능한 가산 집합에 속한다.
3. **특권 P3 (측도 완성 & 측도 0 정확 동률):** 오라클이 사전을 측도 완성($\bar{\lambda}^O_T$)해 주며, 오직 정확한 등호 $p = q$에서만 랜덤화한다(근사 오차 $\eta = 0$).

**목표:** 이 세 특권을 하나씩 뺐을 때 반사 오라클 해법이 어디서 어떻게 붕괴하는지를 **Lean 4 `--paranoid` (공리 3개, `sorry` 0, `NonVacuity` 완비)**로 확정한다.

---

## 2. 3대 기둥 & 현재 상태

| 기둥 | 타깃 | 핵심 주장 | 현재 상태 |
|---|---|---|---|
| **기둥 1: 오라클 불일치 ($O_1 \ne O_2$)** | `P3-1A` (정량 GoT 붕괴 $\varepsilon < 1/2$, $\delta$-무관) + `P3-1B` (매칭 페니 $\gamma < 1/2$ Nash 붕괴) + `O₁ ≠ O₂` 따름정리 | 임의의 측도 사전 $P_1$($\xi^{O_1}$)과 $\pi_1$에 대해, 단기 착취자 $\pi_2$는 $P_1$에 지배될 수 없으며(날카로운 $\varepsilon < 1/2$, 명시적 라운드 상계) Wyeth App. C로 $O_2 \ne O_1$을 구성해 GoT·Nash 동시 붕괴. | **CLOSED!** (`got-batch10` `SOLVED` 10분 원샷, `OracleMismatchImpossibility.lean`, `gate` 6/6 `--paranoid` PASS, `replay` 일치!) |
| **기둥 2: 할인율 가산성 이분법** | `P3-2A` (일반 사전 반례) + `P3-2B` (2×2 매칭 페니 측도 사전 가산성) | **(2A)** 6×10 게임·일반 반측도 사전에서는 오프서포트 처벌로 단일 $\pi$가 비가산 구간 $[15/16, 1)$ 전체에서 정확 최적. **(2B)** 2×2 매칭 페니(오프서포트 봉쇄) + 측도 사전(`IsMeasureKernel`)에서는 단일 정책/가산 클래스가 정확 최적인 $\delta \in [0, 1)$는 **가산 개뿐**. | **CLOSED (2A + 2B 모두 완료!)** (`OffSupportDiscountCounterexample.lean` + `MatchingPenniesDiscountCountability.lean`, `gate` 6/6 `--paranoid` PASS!) |
| **기둥 3: 측도 완성 & 근사 비견고성** | `P3-3A` (`Target 2b`: 비완성 반측도 $U^O$) + `P3-3B` ($\eta$-근사 오라클 붕괴) | **(3A)** 측도 완성 없는 일반 $O$-반측도 $U^O$에서는 반사 오라클 에이전트도 정지 가젯에 당해 균일 불가능. **(3B)** 정확한 등호 $p = q$ 대신 오차 $\eta > 0$를 갖는 근사 오라클의 취약성/붕괴. | **OPEN** |

*(선택 확장 — 기둥 4: `H6` / `Task 3C` 중간 최적성 사다리 `ex ante ⊂ π-a.e. ⊂ uniform`. 핵심 3기둥 완료 후 시간/분량을 보고 편입 또는 Open Problems로 명시.)*

---

## 3. 완료 정지조건 & 약한 Corollary 차단 규칙

Paper 2 `PLAN.md §6`의 모든 거부 규칙(단일 자명 인스턴스 축소 금지, 공허 가정 금지, `NonVacuity.lean` `sorry` 0 필수, End-to-End 합성 정리 필수, `--paranoid` `VIOLATION=0`, `harness replay` 100% 일치)을 그대로 계승하며, Paper 3 전용 거부 규칙을 추가한다.

### 3.1 Paper 3 전용 거부 규칙 (하나라도 걸리면 `CLOSED` 선언 금지)
1. **기둥 1 ($O_1 \ne O_2$) 가짜 대각화 금지:**
   - $O_1$을 특정 오라클 1개로 고정하거나, $O_2$가 반사 오라클 공리(Wyeth Def. 7)를 만족함을 증명하지 않고 임의의 함수로 두면 즉시 기각. 반드시 **임의의(arbitrary) `ReflectiveOracle` $O_1$**에 대해 반사 오라클 공리를 만족하는 $O_2$의 존재를 증명해야 함.
2. **기둥 2B (2×2 매칭 페니 Lemma T) 약화 금지:**
   - 순수 정책만 다루거나 $\delta$를 유한 구간으로 제한하면 기각. 모든 정책 $\pi$(혼합 포함)와 $[0, 1)$ 전체에 대해 `(OptimalDiscounts ...).Countable`을 증명해야 함.
   - `NonVacuity.lean`에서 (i) 2×2 매칭 페니에서 가정을 만족하는 실제 `IsMeasurePrior` 존재 + (ii) 가정을 빼면 $[0, 1)$ 전체가 최적인 날카로움(sharpness)을 `sorry` 0으로 증명해야 함.
3. **기둥 3A (`Target 2b`) 약화 금지:**
   - `∃ U^O`만 닫히면 `PARTIAL`로 기록하고 `∀ U^O`로 과장 금지. `∀ U^O`는 반례가 나오면 그 반례 자체를 결과로 기록하고 닫는다.
4. **기둥 3B ($\eta$-근사 오라클) Paper 2 재포장 금지:**
   - 결정론적 근사 오라클만 다루는 것은 Paper 2 `OracleX`의 따름정리이므로 기둥 3B `CLOSED`로 인정 금지. 확률적 $\eta$-근사 오라클(또는 유한 시간 근사)에 대한 비자명 정리가 필요.

### 3.2 마일스톤별 `CLOSED` 판정 기준

| 마일스톤 | `CLOSED` 필수 조건 | 미달 시 |
|---|---|---|
| **기둥 1 (`O₁ ≠ O₂`)** | 공리적 `ReflectiveOracle` 인터페이스(NonVacuity로 존재/비자명성 증명) 아래, **임의의** $O_1$에 대해 (1A) $\xi^{O_1}$ GoT 붕괴 + (1B) 매칭 페니에서 예측/최적성 붕괴를 주는 $O_2$ 존재 — Lean 4 `--paranoid` PASS. | 1A만 완료 시 `PARTIAL` |
| **기둥 2 (할인율 이분법)** | **(2A)** `got-batch8` `¬ LemmaTStatement` Library 승격·paranoid PASS **AND (2B)** 2×2 매칭 페니 + 측도 사전에서 `(OptimalDiscounts G P π).Countable` 및 가산 $\Pi$ 불가 — Lean 4 `--paranoid` PASS. | 2B가 반증되면 그 반증까지 기록해 이분법 재정의 |
| **기둥 3 (완성 & 근사)** | **(3A)** 비완성 반측도 $U^O$에서의 불가능성($\exists U^O$ Lean PASS, $\forall U^O$ 판정) **OR (3B)** 확률적 $\eta$-근사 오라클 붕괴 정리 — Lean 4 `--paranoid` PASS. | 종이+레드팀 PASS만 있으면 `PARTIAL` |
| **Paper 3 최종 정지조건 (집필 진입)** | **기둥 1, 기둥 2, 기둥 3 중 최소 2개 `CLOSED` + 나머지 1개 `CLOSED` 또는 `PARTIAL` 확정** + 모든 Lean 정리 `lake comparator --paranoid` `VIOLATION=0` + `VerifyPaper3.lean` 클린 클론 빌드 & 3공리 확인 + `harness replay` 100% 일치. | 미해결분은 `Open Problems`로 명시 후 정지 |

---

## 4. 실행 순서 (종이 먼저 → Lean 잠금 → 하네스)

1. **`got-batch8` 승격 (기둥 2A `CLOSED` 확정):** `LEMMAT.neg`를 `Library/GrainOfTruth/Games/OffSupportDiscountCounterexample.lean`으로 승격 + `Verify` + `gate lock --library`.
2. **기둥 2B (`got-batch9` 후보 — 2×2 매칭 페니 수정판 Lemma T):**
   - 먼저 종이 레드팀 1회로 `m = n = 2` + `IsMeasurePrior`에서 `got-batch8`류 반례가 진짜 막히는지 확인 (특히 순수 정책 $\pi$의 경우와 혼합 정책 $\pi$의 경우 모두 체크!).
   - 통과 시 `got-batch9` 잠금 → 무인 하네스 실행.
3. **기둥 1 (`got-batch10` 후보 — $O_1 \ne O_2$ 오라클 불일치):**
   - 종이 세션으로 공리적 `ReflectiveOracle` 인터페이스 + Wyeth App. C 부분집합 확장 공리 설계 → 레드팀 검증 → Lean 잠금 → 무인 하네스 실행.
4. **기둥 3 (`got-batch11` 후보 — `Target 2b` & $\eta$-근사 오라클):**
   - 종이 세션 → 레드팀 → Lean 잠금 → 무인 하네스 실행.
5. **최종 감사 & Paper 3 집필:** 클린 클론 `VerifyPaper3.lean` + `amsart` 집필 + Opus High 레드팀.
