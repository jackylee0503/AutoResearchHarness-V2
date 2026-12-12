# Paper 3 · 0 원장 (Freeze the contract)

상태: **v0.2, 2026-12-12** (레드팀 1차 #1, #2, #9–#14 반영). 심사 전 작업 문서다. 지시문 §0 산출물이며, 근거는 [PAPER3_DIRECTIVE.md](../PAPER3_DIRECTIVE.md)이다.

## 0. 출처 고정

| 항목 | 값 |
|---|---|
| 논문 | Wyeth, Hutter, Leike, Taylor, *Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games*, arXiv:2508.16245 |
| 판 | **v1** (2025-08-22 09:24:55 UTC). 2026-12-12 기준 유일한 판이다. 저널판 없음. |
| 로컬 사본 | `research/got/literature/whlt2025_v1/whlt_2508.16245v1.pdf`, sha256 `3e8b8d4c7dec48e8c5c6b7f75703e825a4cd7c3565c61e0edbc05b5232dec290` (저작권 문제로 git 제외) |
| 이하 "WHLT §x / Def n / Thm n" | 모두 v1 번호 |

## 1. 게임 계약 (지시문 §0, 고정)

- **게임:** 반복 2×2 매칭 페니. 행(Player 1) 보수는 1[a=b], 열 보수는 1−1[a=b]. WHLT §7 "Matching pennies example"의 agent 1/2와 같다.
- **관측:** 공개 히스토리, 각자 독립 사적 난수.
  - 정정 #14: "완전 감시 e^i_t = a^{≠i}_t"는 WHLT §7 Kalai–Lehrer 단락에서 온 것이다. WHLT의 MP 예제는 E = {0,1} 보수만 관측한다("observations are vacuous"). 2×2 MP에서는 a = b xor (1−r) (r은 **행의** 보수; C_t 자기 좌표의 열 보수 r′ = 1−r로는 a = b xor r′)이므로 두 관측은 **정보상 동치**이지 동일하지 않다.
  - 따라서 C_t는 질의 전에 자기 열과 보수에서 행 행동을 복원한다.
- **보수:** 정규화 기하 수익 V = (1−δ)Σ_{j≥0} δ^j r_{t+j}, δ는 계산가능 유리수.
  - WHLT Def 16에서 γ_i = δ^i로 두면 **0 < δ < 1에서만** 같아진다. 이때 Γ_t = δ^t/(1−δ)이고 estimable이다.
  - 정정 #2: δ = 0이면 Γ_t = 0이고, WHLT Thm 18은 "any action is equally good"이라 아무 제약도 주지 않는다.
  - 따라서 **WHLT에 기대는 A1·A3 진술은 0 < δ < 1**로 한정한다. δ = 0은 순수 Lean 보조정리(DETCAP)에서만 쓴다.
- **히스토리 5종** (h는 공동 행동열 (a_1,b_1)…(a_n,b_n)):
  1. **valid:** 행동열이 임의이고 **보상이 일관**인 히스토리. Lean `History`는 보상을 포함하므로 valid = reward-consistent이다(정정 #1). 행동열만 보면 MP에서 모든 열이 valid다.
  2. **positive-evidence (플레이어 i 기준):** 플레이어 i의 예측 측도 ζ_i가 상대 행동열에 양의 질량을 준다. **ζ는 모든 유한 문자열에 양의 질량을 준다. 이것은 인용이 아니라 유도다(#11).** 완전지지 π₀ ∈ P^O_refl(예: 균일)에 대해 ζ ≥ w_{π₀}π₀ > 0이기 때문이다. 원문 Alg 1 단락은 "클래스 안에 모든 유한 문자열에 양의 확률을 주는 계산가능 측도가 있다"는 말이다. 따라서 ζ를 쓰는 한 positive-evidence = valid다. 임의의 측도 사전에서는 다를 수 있다.
  3. **own-support:** π_i(a_t|h_{<t}) > 0 for all t.
  4. **joint-support:** 참 공동 분포 σ^π(h) > 0.
  5. **a.s. 히스토리:** σ^π-거의 확실한 사건 위의 무한열. 지시문이 말하는 "almost surely"는 항상 σ^π 기준이다.
- **연속 후회 (자기 좌표):** reg_i(h) := sup_ρ V_i^{true}(ρ; h) − V_i^{true}(π_i; h). 참 연속가치는 참 상대 전략 아래에서 계산한다. 결합 후회는 reg_1 + reg_2다.
- **ε-최적 (우리 정의, WHLT에 없음):** π가 예측 환경 ν 아래 **전역 ε-최적** ⇔ 모든 positive-evidence h에서 V*_ν(h) − V^π_ν(h) ≤ ε. **온패스 ε-최적**은 own-support h로 제한한 것이다. WHLT는 ε=0(Def 17)만 다룬다.

## 2. WHLT 정의 전사 (v1, 그대로)

| # | WHLT | 내용 (요지, 기호는 원문) | 비고 |
|---|---|---|---|
| D1 | §4 "Sampling from a pTM", 식 (1) | λ_T(α\|x) = pTM T가 입력 x에서 α(만)를 출력할 확률. λ_T(x) = Π λ_T(x_t\|x_{<t})는 **반측도**다. | **raw halting sampler** |
| D2 | §4 "Oracle access" | λ^O_T(α\|x) = 오라클 O에 접근하는 T가 α를 반환할 확률 | raw, O 상대 |
| D3 | **Def 7 / Def 32** (step 반사 오라클) | O: T × A^* × (ℚ∩[0,1]) × A → [0,1]이 반사적 ⇔ ∀T,x ∃{q_α}: Σq_α = 1, λ^O_T(α\|x) ≤ q_α ≤ 1 − Σ_{β≠α} λ^O_T(β\|x), **p < q_α ⇒ O_α(T,x,p) = 1, p > q_α ⇒ O_α(T,x,p) = 0** | 무작위화는 **p = q_α 정확히 한 점**에서만. FTC15의 "step" 정의. |
| D3′ | App E | LTF16 일반 정의(이진만): [λ^O_T(1\|x), 1 − λ^O_T(0\|x)] **구간 전체**에서 임의 무작위화. 완성 = E[p^*] (binary search 극한의 기댓값) | 계약에서 **사용 안 함** |
| D4 | §4 "λ̄" 단락 | **완성** λ̄^O_T(α\|x) := q_{α,T,x}. (O,T)의 함수이지 반측도의 함수가 아니다(같은 λ_T라도 다른 T면 다르게 완성될 수 있음). | **completed distribution** |
| D5 | Thm 8 | λ̄^O_T는 O-estimable 측도다. T에서 계산적으로 만들 수 있는 이진탐색 기계 B_T가 있다. | 증명 스케치 수준 |
| D6 | Thm 9 | O-estimable ⇒ O-sampled. λ̄^O_T = λ^O_{S(B_T)}이고 S(B_T)는 확률 1로 정지한다. | **a.s. sampler**. raw → completed → a.s. 변환이 이것이다. |
| D7 | Lemma 10 | estimable 측도 ν(오라클 없이)는 **모든 반사 O에서** ν = λ̄^O_T가 되는 단일 T를 갖는다. | O-독립 성분 |
| D8 | Thm 11 = LTF16 Thm 6 | 극한계산가능 **이진** 반사 오라클 존재 (LTF16 일반 정의) | |
| D9 | **Thm 43** (App D) | 극한계산가능 **step** 반사 오라클 존재(임의 유한 알파벳). 증명: k-부분 오라클 DAG 탐색 + 백트래킹. Lemma 40은 App C 존재성에 의존한다. | B에서 쓸 극한계산가능성의 출처 |
| D10 | Def 12 | 다인 게임 σ: (A^n × E^n)^* × A^n → Δ(E^n). σ^π는 동시 행동 곱으로 정의. | |
| D11 | Def 14 | π가 **rO-computable** ⇔ ∃T ∀a_{<t},e_{<t},a: π(a\|æ_{<t}) = λ^O_T(a\|æ_{<t}). 클래스 P^O_refl는 {λ̄^O_T}로 효과적으로 열거된다. | **모든** 히스토리에서 같아야 하므로 "zero-own-mass 히스토리에서도 π를 나타냄"이 정의에 포함된다. |
| D12 | Def 16 | V^π_ν(h_{<t}) = Γ_t^{-1} lim_T Σ γ_i r_i Π π ν. Bellman 식 성립. | 정규화 가치 |
| D13 | Def 17 | 최적 π*_ν ∈ argmax_π V^π_ν. "다른 히스토리에서의 최대화는 충돌하지 않는다." π*_ν(·\|h)는 argmax_a V*_ν(ha)에 지지된다. | 히스토리별 최적 |
| D14 | **Thm 18** 구성 | T_{αβ}로 λ^O(α\|æ) = ½[V*(æα) − V*(æβ) + 1]을 만든다. **π(α\|æ) = 1 iff O(T_{αβ}, æ, 1/2) → 1**. 오라클을 1회 호출하고 정지한다. 동률(V* 같음)일 때만 O-의존 무작위화. | **모든 히스토리에서 정확 최적**이다. 근거는 Thm 18의 히스토리별 argmax 구성과 Def 17의 "maximizing … for different histories is not in conflict"이며, ζ > 0이므로 ν는 모든 히스토리에서 정의된다(#12). Thm 19 증명 끝의 "probability zero" 문장은 Nash 경우에 대한 것이라 보조 근거로만 쓴다. 전략은 proper이고 a.s. 정지한다. |
| D15 | Thm 15 | σ, σ^π, σ_i^π의 조건부는 O-estimable. | |
| D16 | Alg 1 / **Thm 20** | 가중치 w_π > 0 **l.s.c.**(결함 허용). Q는 Kleene 재귀로 자기 설명을 얻는다. **ζ := λ̄^O_Q**, ζ(a_{≤t}\|\|e_{≤t}) ≥ w_π π(a_{≤t}\|\|e_{≤t}) ∀π ∈ P^O_refl. | 지배 상수 = w_π, **히스토리 무관 고정**. ζ는 베이즈 혼합 자체가 아니라 그것을 지배하는 측도다. |
| D17 | §7 "A grain of truth" | 플레이어 i의 신념: π^i_j = ζ (j≠i), π^i_i = π_i. 예측 환경 σ_i^{π^i}. 베이즈 플레이어: π_i = π*_{σ_i^{π^i}} (Thm 18로 rO-computable). App G: σ_i는 π_i에 의존하지 않는다. | **"사후"는 ζ(·\|h) 조건부**다. 성분별 사후 가중치는 WHLT에서 정의되지 않는다. |
| D18 | **Thm 21** | 계산가능 무한반복 게임, π^i_j = ζ, π_i = π*_{σ_i^{π^i}}(모두 베이지안, 같은 O)이면: ∀ε>0, **σ^π-a.s. ∃t_ε ∀t≥t_ε, σ^π가 ε-Nash 히스토리 분포를 ε-like로 플레이** (KL93a Def 1–2, Thm 2). | B0의 (O,O) 양성 정리이자 수렴 양식 |
| D19 | §8 | Nachbar: P^O_refl는 **purity**를 위반한다. 대각 정책 a = 1 − flip(O_1(T_t, æ, 1/2)). FY01: "oracle has enough influence … values of two actions … can be made exactly equal" (정성적). | **A1 최근접 선행명제** |
| D20 | App C "Reflectivity on subsets" | 닫힌 기계 집합 𝒜(𝒜 밖은 질의 안 함)에서 반사적인 O′는, 𝒜 질의에서 O′와 일치하는 전역 반사 O로 확장된다. 비정지 T 하나면 임의 측도를 완성으로 만들 수 있다 → "모든 측도는 적절한 O에서 rO-computable". 존재 증명은 Ky Fan–Kakutani(Thm 33)라 **비효과적**이다. | Lean `covers_measure2`의 출처. **극한계산가능성은 보존되지 않는다.** |

## 3. 변환 정리 (지시문: "Prove any conversion used")

- **C1 (raw → completed):** λ̄^O_T ≥ λ^O_T 성분별 (D3 하한). WHLT Def 7에서 바로 나온다.
- **C2 (completed → a.s. sampler):** Thm 9. λ̄^O_T = λ^O_{S(B_T)}, S(B_T)는 확률 1로 정지한다. WHLT 증명은 스케치이고, 우리 용도로는 **이진탐색이 질의 값이 q와 같을 때 확률적으로 행동해도 극한이 맞다**는 부분(Thm 8 증명)을 다시 확인해야 한다. **[미검증]**
- **C3 (proper 기계의 완성 = 자기 자신):** λ^O_T가 측도면 Σ_α λ^O_T(α\|x) = 1이므로 D3의 구간이 한 점이 되어 q_α = λ^O_T(α\|x)다. **정의에서 바로 나오며 일반 정의(D3′)에서도 성립한다.** A1/A3에서 쓰는 유일한 변환이 이것이다.

## 4. 객체 라벨 (지시문: external / under O / under O′ / completion-only)

| 객체 | A1 | A3 | B1 | 근거 |
|---|---|---|---|---|
| 게임 보수 | external (계산가능) | 같음 | 같음 | |
| ζ (예측 지배 측도) | under O | under O | 플레이어마다 under O 또는 under O_n | D16 |
| π (행 전략) | **under O**, proper | under O | A₁^O | D11, D14 |
| C_t (임계 상대) | **under O**: O_1(T_π, h, t)를 1회 호출, proper | C_{1/2} under O | — | 아래 §5 |
| C_t^s (접두 하드코딩) | under O, proper | — | — | |
| 기준선 Lean의 상대 커널 (Thm 4.4 `randBellmanPolicy`, 5.1 `stageExploiter`) | **external** (임의 커널) | — | — | `covers_measure2`로 **completion-only**로만 표현됨 |
| 기준선 Thm 4.4의 O* | completion-only, **비효과적** (D20) | — | B1 실격 사유 ("arbitrary external kernel") | |

## 5. 위 계약에서 C_t 검증 (A1 Q1 부분)

- **정의:** 열 기계 C_t(h) := O_1(T_π, h, t)를 1회 호출해서 답이 1이면 열 0, 0이면 열 1을 낸다. T_π는 λ^O_{T_π} = π(proper)인 기계다(D11).
- **부호:** C3에 따라 q_1 = p(h) := π(1\|h). D3에 따라:
  - p > t ⇒ 답 1 ⇒ 열 0 ⇒ 행 일치 확률 1−p < 1−t.
  - p < t ⇒ 답 0 ⇒ 열 1 ⇒ 일치 확률 p < t.
  - p = t ⇒ O가 정한 확률로 무작위화.
  - 비동률에서 단계 보수 < max(t, 1−t) = c. ✓
- **완성:** C_t는 항상 1회 호출 후 정지하므로 proper이고, λ̄ = λ (C3). 질의 대상 T_π도 proper이므로 **동률은 정확히 p = t 한 점**이다. ✓
- **zero-own-mass 히스토리:** D11에 따라 λ^O_{T_π}(·\|h) = π(·\|h)가 모든 h에서 성립하므로 C_t는 π가 도달하지 않는 h에서도 π의 확률을 질의한다. ✓
- **지배:** C_t, C_t^s ∈ P^O_refl ⇒ ζ ≥ w_{C_t^s} C_t^s (D16).
  - C_t^s는 s의 열 행동을 결정론적으로 재생하고 그 뒤 C_t를 돌린다.
  - 정정 #10, 절대형으로 쓴다: Thm 20을 상대 좌표(열 = 행동)에서 적용하면 ζ(u) ≥ w_{C_t^s}·C_t^s(u)이다. **"영역에서 p ≠ t"라는 귀류 가정 아래** 영역의 opp_s-일관 u에서 C_t^s(u) = 1이므로 **evidence(u) ≥ w_s := w_{C_t^s}**이다. 이것이 DETCAP의 (H3)이며, 조건부화는 필요 없다.
  - w_s는 **π(⟨T_π⟩), t, s에 의존**한다. 가중치를 2^{−ℓ}로 고정하면 w_s ≥ 2^{−(ℓ(⟨T_π⟩) + ℓ(t) + ℓ_enc(s) + O(1))}이다.
  - 2^{−ℓ}는 프로젝트의 선택이다. WHLT는 전략별로 임의의 l.s.c. w_π만 요구한다.
- **결론:** 지시문 A1 경로의 Q1 부분(부호, 완성, zero-mass, 조건부 지배)은 WHLT v1 정의 아래 **성립**한다. 남은 것은 Q2의 상한 붕괴 보조정리다(PAPER3_PLAN §0.2(ii)).
- **A3 정정 (#9):** 처음 지적한 "동률 구간" 위험은 과장이었다.
  - Def 14의 T는 모든 히스토리에서 λ^O_T = π(측도)이므로 자동으로 proper다.
  - 결함 T라도 그 **완성**이 π라면 임계값은 q = π이다(완성의 정의).
  - 따라서 "완성이 검사 확률을 바꾸는" 공격은 성립하지 않는다.

## 6. 가정 추적 (지시문: limit-computable O / computable weights / effective discount tails)

| 진술 | 극한계산가능 O | 가중치 | Γ_t estimable | 비고 |
|---|---|---|---|---|
| A1 | 불필요 (임의 반사 O) | w_s > 0만 필요 (l.s.c. 허용) | 비공허성(π 존재, Thm 18)에만 필요 | |
| A3 | 불필요 | w_{C_{1/2}} > 0 | 비공허성에만 | KL 연쇄는 ζ ≥ w·C_{1/2} 결합 지배만 쓴다 |
| B0/B1 | **필요** (D9, App D) | 고정 2^{−ℓ} | 필요 | O_n의 극한계산가능성도 개별로 필요 |
| 기준선 Thm 4.4 | O*는 비효과적 (D20) | — | — | B1 기준으로는 자격 미달 |

## 7. Lean 원장 (기준선, 분리 보관)

- `ReflectiveOracleSystemGen` (MetaGoTRegress.lean l.66)과 `ReflectiveOracleSystem` (OracleMismatchImpossibility.lean)은 **모든 필드가 가정**이다. 특히 `covers_measure2`는 D20을 **비효과적으로** 추상화한 것이다.
  - 인스턴스는 batch10 `concreteSystem` 하나뿐이고, Oracle = 커널 목록, IsReflective = "전부 측도"다. **반사성 내용이 없는 장난감**이라 지시문 기준 "non-vacuous instance"를 충족하지 못한다.
  - `Gen` 판은 인스턴스가 아예 없다.
  - 판정: 기준선 7개 정리는 "**completion-only 추상 결과**"로 분리 표기한다.
- **새 층의 필요조건:**
  - Query → [0,1] 오라클.
  - D3 step 반사성(동률점에서만 자유).
  - 기계 의미론, 또는 그 대체물로서 "프로그램 대수": `threshold T t`, `hardcode s T`, `bayesOpt`와 각각의 의미 법칙.
  - 보편 지배 (D16).
- **비공허 인스턴스 위험:** π(=bayesOpt)와 C_t(π)가 서로의 미래 확률에 의존하므로, 비자명 인스턴스는 **진짜 반사 고정점**을 요구한다. Mathlib에는 Kakutani / Ky Fan / Brouwer 고정점이 **없다**(확인: lean_proj Mathlib grep, 2026-12-12).
  - 선택지 (a): RO 존재를 외부 정리로 인용 → **조건부 형식화**로 표기 (지시문 허용).
  - 선택지 (b): Ky Fan 형식화 (대형 프로젝트).
  - 선택지 (c): App D의 k-부분 오라클을 쓰는 유한 조합 접근 → 연구 필요.
  - **권장: (a)로 진행하고 (c)를 Q1 부차 과제로 둔다.**

## 8. 열린 항목

0. (레드팀 1차 판정 REVISE → v0.2 반영. 남은 지적 없음.)

1. C2(이진탐색이 동률점에서 확률적으로 행동해도 극한이 맞음)를 우리 증명에 쓰는지 확인한다. A1/A3는 C3만 쓰므로 현재는 **불필요**다.
2. 프로그램 열거와 2^{−ℓ} 인코딩을 고정해 w_s의 상수를 확정한다.
3. 타입 오라클(App C "Types")은 MP처럼 두 플레이어 행동집합이 같으면({0,1}) 불필요하다. 보수 관측은 결정론이라 완성 대상이 아니다.
