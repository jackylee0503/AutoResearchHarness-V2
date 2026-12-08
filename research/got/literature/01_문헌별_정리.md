# 01. 문헌별 정리

각 항목은 **진술 → 접근 방법 → 결과/의의 → 이 과제와의 차이** 순서. 확인 수준 표기는 [README](README.md) 참조.

---

## 1. Kalai & Lehrer (1993), "Rational Learning Leads to Nash Equilibrium", *Econometrica* 61(5):1019–1045

확인 수준: **[간접]** — 원문 PDF 접근 실패. 초록(RePEc)과, 이 논문을 인용하는 Wyeth et al. (2025), Nachbar (1997/2005)를 통해 확인.

**진술 (확인된 범위)**
- 초록(Levine archive WP 판): "If both players' beliefs contain a grain of truth (each assigns some positive probability to the strategy chosen by the opponent), then they will eventually (a) accurately predict the future play of the game and (b) play a Nash equilibrium of the repeated game."
- Wyeth et al. (2025) Theorem 21은 "[KL93a, Thm. 2]"를 인용해 다음 형태로 쓴다: 실제 경로 측도가 믿음에 절대연속(σ^π ≪ σ^{π_i})이면, 모든 ε>0에 대해 σ^π-거의 확실히 어떤 t_ε 이후 플레이가 ε-Nash 균형의 이력 분포를 "plays ε-like" 한다. "ε-like"는 [KL93a, Def. 2], "ε-close"는 [KL93a, Def. 1]에 정의되어 있다고 Wyeth가 설명한다.
- Nachbar (1997 WP) Proposition 3의 증명은 "grain of truth → Conventional Prediction"의 근거로 "KL, Theorem 3"을 인용한다.
- 정리 번호(Thm 2 vs Thm 3)는 서로 다른 진술(수렴 vs 예측)을 가리키는 것으로 보이며, **원문 대조는 [미확인]**.

**접근 방법**: 절대연속성 → Blackwell–Dubins 식 merging(믿음의 조건부 예측이 실제 분포에 합쳐짐) → 각자 최적화하므로 예측이 정확해지면 주관적 균형 → ε-Nash.

**이 과제와의 차이**: 계산 가능성 조건이 전혀 없음. grain of truth(절대연속)를 **가정**하고 결론을 낸다. 그런 클래스가 존재하는지는 다루지 않음.

---

## 2. Nachbar (1997), "Prediction, Optimization, and Learning in Repeated Games", *Econometrica* 65(2):275–309

확인 수준: **[원문확인]** — 출판본(JSTOR 사본, http://www.dklevine.com/archive/refs4576.pdf, OCR 품질)과 1996-02 WP를 모두 읽음. 아래 서술의 골격은 WP 기준이다. **출판본과의 차이는 이 절 끝의 "출판본 차이" 표에 정리했다**(자세한 내용은 [06 로그](06_Nachbar_출판본_CS검증_로그.md) 참조).

**핵심 정의**
- *Conventional set* Σ̂₁×Σ̂₂: 각 플레이어 믿음의 지지(support)로 생각하는 전략 집합.
- *Neutral*(§3.1): 보수와 무관 · 대칭(Player/Action Symmetry) · 사소한 변형(행동 이름 바꾸기 g: A→A)에 닫힘 · 단조 · **"Ψ permits pure strategies"**(혼합 전략이 conventional이면 그 지지 안의 어떤 순수 전략도 conventional).
- *Conventional Prediction*(Def. 5): conventional 프로필 아래에서 연속 경로를 예측하도록 학습.
- *Conventional Optimization*(Def. 6): BR₁(σ¹₂) ∩ Σ̂₁ ≠ ∅.
- *Conventional Uniform ε Optimization*(Def. 7): 모든 ε>0에 대해 BR^ε₁ ∩ Σ̂₁ ≠ ∅.
- *Assumption M*: max_{a₁} u₁(a₁, ã₂(a₁)) < m₁(minmax). 매칭 페니, 가위바위보, Battle of the Sexes에서 성립.

**주 정리 (WP 판, "Theorem", 번호 없음)**
> G를 어느 플레이어도 약우월 전략이 없는 스테이지 게임이라 하고 #A₁ ≤ #A₂라 하자.
> 1. 어떤 δ̄∈(0,1]이 있어서, 모든 δ∈(0,δ̄)와 모든 neutral한 Σ̂₁×Σ̂₂에 대해, Player 1에게 Conventional Prediction과 Conventional Optimization을 동시에 만족시키는 믿음 σ¹₂는 없다.
> 2. Assumption M이 추가로 성립하면 모든 δ∈(0,1)에 대해 같은 결론.

**이 과제에 직접 관련된 명제 — 계산 가능 전략 클래스**
- **Proposition 4**: 지불은 유리수, δ는 유리수로 둔다. Σ̂₁×Σ̂₂ = S^T₁×S^T₂(결정론적 Turing-구현 가능 순수 전략 전체)이고 믿음 σ¹₂가 Σ̂₂ 전체에 가중치를 준다고 하자. 그러면 (1) 어떤 δ̄에 대해 유리수 δ∈(0,δ̄)에서 Conventional Uniform ε Optimization이 실패하고, (2) Assumption M이면 모든 유리수 δ∈(0,1)에서 실패한다.
  → 해석: **상대의 모든 계산 가능 결정론 전략에 grain을 주면, ε이 작을 때 계산 가능한 uniform ε-최적 응답이 없다.**
- **Proposition 5**: Σ^T_i = *randomizing* Turing machine으로 구현 가능한 전략 집합. 동전 편향 p(ξ)는 유리수이고, 기계는 유한 개의 난수 상태를 가진다(부록 증명). 약우월 행동이 없고 #A₁ ≤ #A₂이면, 어떤 δ̄∈[0,1)이 있어서 모든 유리수 δ∈[0,δ̄)와 Σ^T₂ 전체에 가중치를 주는 모든 믿음에 대해 Conventional Uniform ε Optimization이 Player 1에게 실패한다.
- **Remark 7**: 믿음이 Turing-계산 가능하다면(확률과 프로그램 쌍을 열거하는 TM이 있다면) 모든 ε>0에 대해 uniform ε-최적 응답을 TM으로 구현할 수 있다(사후확률을 유한 근사하고, 할인을 이용해 잘라낸 게임에서 최적화). 문제는 **S^T₂ 전체에 가중치를 주는 믿음이 계산 가능하지 않다**는 데 있다. 전역(total) 재귀함수의 집합이 재귀적으로 열거 가능하지 않다는 대각선 논증의 변형이다.
- **Remark 9**: Proposition 5가 인내심 있는(δ 큰) 플레이어로 얼마나 확장되는지는 미지. 단, 매칭 페니 같은 비일반적(non-generic) 게임에서는 확장된다고 말한다.
- **§3.4.2 (Boundedly rational)**: 플레이어가 TM이면 믿음은 계산 가능해야 하고, 그러면 모든 계산 가능 전략에 가중치를 줄 수 없다. 그러면 grain of truth가 깨진다.

**접근 방법**: 순수 전략 s₁마다 "매 기 s₁에게 최대한 손해를 주는" 상대 전략 s₂∈S̃₂(s₁)을 만든다(Prop. 2: neutrality가 이것이 conventional임을 보장). 예측을 학습하면 s₁이 최적이 아님을 알게 된다(Prop. 1). 혼합 전략은 "지지 안의 순수 전략"으로 환원한다(Lemma S, permits-pure-strategies).

**출판본 차이 ([원문확인], 쪽수는 출판본)**

| 항목 | 출판본 |
|---|---|
| Theorem (p.297) | δ 구간이 **[0,δ̄)**와 [0,1)로 바뀜(WP는 열린 구간). "#A₁≤#A₂" 삭제. "weakly dominant action" |
| **Prop 4** (p.299) | "There is a δ̄∈(0,1] **and an ε̄>0** such that, for any rational δ∈[0,δ̄), any ε∈[0,ε̄), and any belief σ²₁ that gives weight to all of S^T₂, Conventional Uniform ε Optimization fails for player 1." Assumption M이면 모든 유리수 δ∈[0,1) |
| **Prop 5** (p.301) | "There is a δ̄∈[0,1) **and an ε̄>0** such that, for any rational δ∈[0,δ̄), any ε∈[0,ε̄), and any belief that gives weight to all of Σ^T₂, Conventional Uniform ε Optimization fails for player 1." 난수 TM 정의(유리수 편향)는 동일(부록 p.306) |
| Remark 번호 | WP Remark 7 → **출판본 Remark 5**(p.300), WP Remark 9 → **출판본 Remark 7**(p.302, 매칭 페니 확장 언급, 증명 없음) |
| Neutrality (Def. 4) | 성질 3이 "simple changes"로 바뀌고 행동 프로필 전단사 불변성이 추가됨. 성질 4가 "monotone"에서 "consistent"로 바뀜. **성질 5(permits pure strategies)는 동일** |

**이 과제와의 차이**
- 믿음은 전략 위의 **확률측도**(정규화됨)이고, 믿음 자체의 계산 가능성은 요구하지 않음.
- 이 과제의 (C3)+(C4)는 "모든 계산 가능 π₋ᵢ가 유도하는 환경에 양의 가중치"이므로 "Σ^T₂ 전체에 가중치"와 **사실상 같은 조건**이다.
- 차이점: (i) 과제는 확률이 계산 가능한 실수인 정책을 허용하고 Nachbar는 유리수 편향 동전만 허용한다. (ii) 과제는 l.s.c. 반측도 혼합을 쓴다. (iii) Nachbar의 최적성은 uniform ε(도달 가능한 모든 이력에서 ε-최적)이다.

---

## 3. Nachbar (2005), "Beliefs in Repeated Games", *Econometrica* 73(2):459–480

확인 수준: **[WP확인]** + 출판본 정의는 **[간접]**. 2003-09 WP(ISER DP 597) 전문은 읽었다. **출판본 전문은 확보하지 못했고**(Wiley/JSTOR 접근 불가), 출판본 정의는 Norman (2022 preprint, GEB 136) Def. 2–3과 Zambrano (2005) pp.33–34의 재진술로 확인했다. 자세한 경위는 [06 로그](06_Nachbar_출판본_CS검증_로그.md).

**출판본 정의 (2차 문헌 기준, [간접])**
- **CS (caution and symmetry)**: Σ̂₁ **안의** 임의의 순수 전략 g₁과 임의의 γ₁₂: A₁→A₂에 대해, Σ̂₂ 안의 순수 g₂가 존재해서 (g₁,g₂) 경로 위 밀도 1 시점에서 g₂(h) = γ₁₂(g₁(h)). 반대 방향도 같다.
- **P (pure strategies)**: ν>0이 존재해서 모든 fᵢ∈Σ̂ᵢ에 대해 순수 gᵢ∈Σ̂ᵢ가 있고, gᵢ(h)=aᵢ이면 fᵢ(h)(aᵢ)>ν. Leike와 Wyeth는 이것을 "Purity"라 부른다.
- **CSP = CS ∧ P.**
- WP와의 차이: WP는 P를 CS의 조건 (1)로 포함했고, **조건 (2)의 g₁을 S₁(모든 순수 전략)에서 잡았다.** 출판본은 Σ̂₁ 안으로 좁혔다. 계산 가능 클래스에서는 이 차이가 결정적이다(아래 03 §3.2).

**핵심 정의 (WP 판 번호)**
- Def. 1 *uniform ε best response*: β₂의 임의의 축약형 σ^{β₂}와 (σ*₁, σ^{β₂}) 아래 도달 가능한 모든 h에서 V₁(σ*₁ₕ, σ^{β₂}ₕ) + ε ≥ max_{σ₁} V₁(σ₁, σ^{β₂}ₕ).
- Def. 3 *weakly learns to predict*: 밀도 1인 시점 집합에서 한 기 앞 예측 오차 < η.
- Def. 4 *learnable*, Def. 5 *(ε) consistent*: 각자 Σ̂ᵢ 안에 uniform ε best response가 존재.
- Def. 6 **CS**: (1) **Purity**: ξ∈(0,1)이 존재해 모든 σᵢ∈Σ̂ᵢ에 대해 순수 sᵢ∈Σ̂ᵢ가 있어 sᵢ(h)=aᵢ이면 σᵢ(h)(aᵢ)>ξ. (2) 임의의 행동 사상 γ₁₂: A₁→A₂에 대해 s₂(h)=γ₁₂(s₁(h))를 (s₁,s₂)의 경로에서 밀도 1로 만족하는 순수 s₂∈Σ̂₂가 존재. (WP 원문은 **s₁∈S₁**이다. 추출 텍스트가 다른 곳에서 hat을 보존하므로 추출 오류가 아니다. 출판본은 Σ̂₁ 안으로 좁혔다. 위 "출판본 정의" 참조.)
- Def. 8 *symmetric*, Def. 9 NWD(No Weak Dominance), Def. 10 **MM**: 순수 행동 maxmin Mᵢ < minmax mᵢ.

**Theorem 1 (WP)**
> 믿음 β₁, β₂를 고정하고 Σ̂⊂Σ를 임의로 잡자.
> 1. NWD이면 어떤 δ̄∈(0,1]이 있어 모든 δ∈[0,δ̄)에서: Σ̂가 learnable이고 CS를 만족하면 Σ̂는 consistent가 아니다.
> 2. MM이면 **모든 δ∈[0,1)**에서: Σ̂가 learnable이고 CS와 symmetric을 만족하면 Σ̂는 consistent가 아니다.

- Theorem 2: learnable + evil twin property ⇒ not consistent (정의 정리).
- Theorem 3: CS ⇒ evil twin property (핵심 기술 결과).
- 각주 4: "Proposition 5 in Nachbar (1997) showed, using a computability argument, that the inconsistency arises if the Σ̂ᵢ comprise the behavior strategies that can be implemented by Turing machines with access to randomization devices. Proposition 5 in Nachbar (1997) was restricted to δ close to zero."

**접근 방법**: evil twin. σ₁마다, σ₂로 경로를 예측하게 되면 σ₁이 최적이 아님을 깨닫게 만드는 σ₂를 짝지운다. CS가 이 짝이 믿음의 지지 안에 있음을 보장한다.

**의의 (Wyeth et al. 2025 §8의 해석, [원문확인])**: 반사 오라클 클래스 P^O_refl은 **Purity**를 어기기 때문에 이 정리를 피한다. 대각 정책 π(æ_{<t}) = 1 − flip(O(T_t, æ_{<t}, 1/2))는 어떤 결정론적 반사-오라클-계산 가능 정책이 고른 행동에도 매 기 높은 확률을 주지 않는다.

---

## 4. Foster & Young (2001), "On the impossibility of predicting the behavior of rational agents", *PNAS* 98(22):12848–12853

확인 수준: **[간접]** — PNAS 페이지 403. Santa Fe WP 초록과 Wyeth et al. (2025) §8의 서술로만 확인.

- 초록: "there are games in which it is impossible for perfectly rational players to learn to predict the future behavior of their opponents (even approximately) no matter what learning rule they use." 또 "in almost every time period, someone predicts that his opponent has a non-negligible probability of choosing one action, when in fact the opponent is certain to choose a different action."
- Wyeth (2025) §8의 요약: 보수를 연속 밀도 ν에서 뽑은 작은 실수로 섭동하면, ν-거의 모든 실현에서 플레이어는 서로를 예측하지 못하고 Nash로 수렴하지 않는다. 논리는 이렇다. 매칭 페니에서 합리적 에이전트는 두 행동의 (주관적) 가치가 **정확히 같을 때만** 무작위화하는데, 이는 ν-확률 0이다. 그래서 무작위화하지 않고, 결정론적이면 상대가 착취할 수 있다.
- 정리 번호, 정확한 가정(게임 클래스, 섭동 형태) **[미확인]**.

**Wyeth et al.가 이 결과를 피하는 방법 ([원문확인])**: (1) P^O_refl은 가산이고 각 원소에 양의 사전확률이 있어 실수 섭동이 불가능하다. (2) 비정지 TM의 λ_T를 측도로 완성할 때 오라클이 자유도를 가지므로, 혼합 πQ의 값을 오라클이 조정해 두 행동의 가치를 **정확히 같게** 만들 수 있다.

---

## 5. Leike & Hutter (2015), "On the Computability of AIXI", UAI 2015, arXiv:1510.05572

확인 수준: **[원문확인]** (arXiv v1 PDF 텍스트).

**표 1 (산술 계층 상의 위치, 최적 | ε-최적; DC=일반 할인, LT=유한 수명)**

| | Optimal | ε-optimal |
|---|---|---|
| Iterative AINU DC | Δ⁰₄, Σ⁰₃-hard | Δ⁰₃, Π⁰₂-hard |
| Iterative AINU LT | Δ⁰₃, Π⁰₂-hard | Δ⁰₂, Σ⁰₁-hard |
| Iterative AIXI DC | Δ⁰₄, Π⁰₂-hard | Δ⁰₃, Π⁰₂-hard |
| Iterative AIXI LT | Δ⁰₃, Σ⁰₁-hard | Δ⁰₂, Σ⁰₁-hard |
| Iterative AIMU DC/LT | Δ⁰₂ | Δ⁰₁ |
| Recursive AINU DC/LT | Δ⁰₃, Π⁰₂-hard | Δ⁰₂, Σ⁰₁-hard |
| Recursive AIXI DC/LT | Δ⁰₃, Σ⁰₁-hard | Δ⁰₂, Σ⁰₁-hard |
| Recursive AIMU DC/LT | Δ⁰₂ | Δ⁰₁ |

표 캡션: AIXI의 hardness는 **특정 UTM**에 대한 것이고, AINU의 hardness는 **특정 환경 ν**에 대한 것이다.

**주요 정리 (번호·진술 원문 대조)**
- Lemma 7: LSCCCS ν에 대해 V*_ν는 Π⁰₂-계산 가능하다. γ=γ_LTm이면 Δ⁰₂.
- Theorem 8: V*_ν가 Δ⁰ₙ이면 Δ⁰ₙ₊₁인 최적 정책이 존재한다. (**argmax 동률 판정이 등호 검사여서 한 단계 올라감.**)
- Theorem 11: V*_ν가 Δ⁰ₙ이면 Δ⁰ₙ인 ε-최적 정책이 존재한다. (증명: ε/2-격자와 행동 간 고정 순서 ≻로 동률을 깨서 **등호 검사를 피함**.)
- Corollary 13: μ가 **측도**이고 γ가 계산 가능하면 AIMU는 limit computable(Δ⁰₂)이고, **ε-최적 AIMU는 계산 가능(Δ⁰₁)**이다. 근거는 "Any lower semicomputable measure is computable [LV08, Lem. 4.5.1]"과 유효 지평선 m_eff에서의 절단.
- **Theorem 14 (No AIXI is computable)**: AIXI_LT와 AIXI_DC는 **어떤 UTM에 대해서도** 계산 가능하지 않다.
  - 증명: π*_ξ가 계산 가능하다고 가정하고, π*_ξ를 따르는 동안 보상 0, 이탈하면 이후 영원히 보상 1을 주는 결정론적 환경 μ를 만든다. μ는 π*_ξ가 계산 가능하므로 계산 가능하고, 따라서 ξ 안에 w_μ>0로 들어 있다. on-policy 예측 수렴 [Hut05, Thm 5.36]에 의해 V*_ξ(æ_{<t}) → V^{π*}_μ = 0이므로, 충분히 큰 t에서 V*_ξ < w_μ다. 그런데 이탈 정책은 선형성 [Hut05, Thm 5.31]에 의해 V_ξ ≥ w_μ·1이다. 모순.
  - **동률이 아니라 적대적 환경 대각선화 + on-policy 학습**이 원인이다.
- Theorem 15/16: AINU_DC는 Σ⁰₃-hard(Γ_t>0일 때), AINU_LT는 Π⁰₂-hard (특정 ν). 이 절에서 "A={α,β}, α favored in ties"로 고정한다. 동률 처리 규칙이 하계를 만든다.
- Theorem 17/18: 특정 UTM U′과 ε>0에 대해 ε-최적 AIXI_LT는 Σ⁰₁-hard이고, ε-최적 AIXI_DC는 Π⁰₂-hard.
- Corollary 22: **재귀형(recursive)** AINU/AIXI는 Δ⁰₃이고, ε-최적 재귀형 AIXI는 limit computable이다.
- 토론(§5): "We considered ε-optimality in order to avoid having to break argmax ties." ε(t)→0을 계산 가능한 속도로 줄여도 계산 가능성 결과가 유지된다.

**프롬프트 서술과의 대조**: 프롬프트는 "최적 AIXI는 limit computable도 아님. 원인 중 하나는 동률 판정"이라고 쓴다. 정확히는 다음과 같다.
- (a) 초록은 "AIXI is not limit computable"이라고 말하지만, 표상 하계가 Δ⁰₂를 배제하는 것은 **반복형** AIXI_DC(Π⁰₂-hard, 특정 UTM)다. **재귀형 AIXI**의 하계는 Σ⁰₁-hard뿐이라 limit computable 여부는 이 논문에서 결정되지 않는다(**[분석]**: 표에서 읽은 것).
- (b) 서론에서 limit computable이 아닌 원인으로 (1) 동률과 (2) 무한 지평선 반복형 가치의 "영원히 생존" 조건화를 꼽는다. 이 점에서 프롬프트의 "원인 중 하나"는 맞다.
- (c) **"계산 불가능"(Δ⁰₁ 아님)의 원인은 동률이 아니라 Theorem 14의 적대 환경 대각선화다.** 이 과제의 "계산 가능" 열에서 중요한 구분이다.

---

## 6. Leike & Hutter (2015), "Bad Universal Priors and Notions of Optimality", COLT 2015, arXiv:1510.04931

확인 수준: **[원문확인]**.

- Theorem 6 (Indifference Prior): 어떤 m에 대해 Γ_{m+1}=0이면, 모든 정책이 ξ′-최적인 보편 혼합 ξ′이 존재한다.
- **Theorem 7 (Dogmatic Prior)**: 임의의 계산 가능 정책 π, 보편 혼합 ξ, ε>0에 대해 보편 혼합 ξ′이 존재해서, π와 일관되고 V^π_ξ(h)>ε인 모든 이력 h에서 π(h)가 **유일한** ξ′-최적 행동이다.
  - 증명: π에서 이탈하면 "지옥"(이후 보상 0)으로 보내되, 관측은 ξ대로 생성하는 환경 ν에 큰 가중치를 준다. π 위에서는 ν와 ξ를 구별할 수 없어 사후 가중치가 줄지 않는다.
- Corollary 8: ε>0과 계산 가능한 π에 대해, 어떤 ξ′-최적 정책도 모든 ν에서 π와 가치 차이가 ε 미만인 ξ′이 존재한다.
- Corollary 9: 유한 수명이면 모든 정책이 어떤 AIXI다.
- Theorem 11: 계산 가능 정책들의 Legg–Hutter 지능 값 집합은 조밀하다.
- Theorem 17 (Hutter 2005 Thm 5.32): ξ-최적 정책은 M^{CCS}_{LSC}에서 Pareto 최적이다.
- Theorem 18 (Pareto Optimality is Trivial): M ⊇ M^{CCS}_{LSC}이면 **모든** 정책이 Pareto 최적이다.

**이 과제와의 관계**: 이 결과가 (C4)가 필요한 이유다. **사전분포를 고르면 임의의 계산 가능 정책을 (거의) Bayes-최적으로 만들 수 있다.** 이 정리는 보편 혼합(모든 l.s.c. 반측도를 지배하는 혼합)을 유지한 채로 이렇게 만든다. 따라서 "w가 모든 원소를 곱셈적으로 지배"하는 조건만으로는 dogmatic prior를 막지 못한다는 점에 주의해야 한다(**[분석]**). Theorem 7의 ξ′도 보편 혼합이므로 지배 조건을 만족한다. 또 Theorem 7은 "π(h)가 **유일한** 최적 행동"이라 동률이 없다. 따라서 dogmatic prior 아래에서는 Bayes-최적 정책이 **계산 가능한 π 그 자체**가 된다(V^π_ξ(h)>ε인 이력에서). 이 칸의 "가능" 쪽 구성의 출발점이 될 수 있고, 동시에 (C4)를 어떻게 정식화해야 하는지에 대한 경고이기도 하다.

또 LTF16 Example 27은 이 정리를 이용해, 미지 환경에서 Bayes 에이전트가 매칭 페니에서 (ααβ)^∞와 α^∞를 영원히 반복하는(Nash가 아닌) 경우를 만든다.

---

## 7. Fallenstein, Taylor & Christiano (2015), "Reflective Oracles: A Foundation for Classical Game Theory", arXiv:1508.04145 (LORI-V 판의 확장판)

확인 수준: **[원문확인]** (arXiv HTML v1. 부록 B의 증명 세부는 요약만 확인).

- Def. 2.1 (query): (M, p). p는 [0,1]의 유리수이고, M^O()는 거의 확실히 정지해 {0,1}을 출력하는 확률적 오라클 기계다.
- **Def. 2.2 (reflective)**: P(M^O()=1) > p ⇒ P(O(M,p)=1)=1, P(M^O()=1) < p ⇒ P(O(M,p)=0)=1. **등호일 때 제약이 없어서 오라클이 무작위로 답할 수 있다.**
- Theorem 2.3: (i) 반사 오라클이 존재한다. (ii) 임의의 O와 질의 집합 R에 대해, R 밖에서는 O와 같고 R 위에서 반사적인 O′이 존재한다. 증명은 무한차원 Kakutani(Fan 1952)를 쓴다.
- Theorem 3.1: O가 {(E, 1/2)}에서 반사적인 것과 A^O() := O(E, 1/2)가 효용 최대화 행동을 고르는 것은 동치다(E는 두 행동 효용 차이를 확률로 인코딩).
- **Theorem 4.1**: 오라클 O가 정하는 n인 정규형 게임에서 s_i := P(A_i^O()=1)인 혼합 프로필이 Nash 균형인 것과 O가 {(E_1,1/2),…,(E_n,1/2)}에서 반사적인 것은 동치다.
- 서론: 결정론적 TM끼리 서로를 예측하는 매칭 페니에서는 어느 순수 선택도 일관되지 않는다. halting oracle로도 해결되지 않는다(oracle 기계는 다른 oracle 기계를 예측하지 못함).
- 계산 가능성 정리는 이 논문에 **없음**(limit-computable 반사 오라클은 LTF16 Theorem 6).

**접근 방법**: 동률(등호)에서의 무작위화 자유도를 오라클 정의에 넣고, 고정점 정리로 존재를 보인다. 무작위화가 필수인 이유는 매칭 페니의 유일한 균형이 혼합이기 때문이다.

---

## 8. Leike, Taylor & Fallenstein (2016), "A Formal Solution to the Grain of Truth Problem", UAI 2016, arXiv:1609.05058

확인 수준: **[원문확인]** (arXiv v1 PDF 텍스트. UAI 인쇄본 번호는 미대조).

- Def. 2 (Reflective Oracle): 질의 (T, x, p)에 대해 λ^O_T(1|x) > p ⇒ O=1, λ^O_T(0|x) > 1−p ⇒ O=0. 임계 경우와 비정지 질량에서는 무작위화를 허용한다.
- **Theorem 6**: limit computable한 반사 오라클이 존재한다. (k-partial oracle 열을 유한 분기 트리에서 백트래킹하며 탐색.)
- Corollary 7: 반사 오라클은 halting oracle이 아니다. 이어서 "A similar argument can also be used to show that reflective oracles are not computable."(증명 없이 서술)
- M^O_refl: 반사 오라클 확률 TM으로 계산되는 반측도를 O로 측도로 완성한 λ̄^O_T들의 가산 클래스. 사전 w는 l.s.c.이고, 예시 2^{−K(T)}는 반분포(semidistribution)인데 "This turns out to be unimportant"라고 각주에서 말한다.
- Proposition 20 (Bayes is in the Class): ξ̄ ∈ M^O_refl이고 ξ̄는 클래스의 모든 ν를 지배한다.
- Lemma 21 (on-policy value convergence, Hut05 Thm 5.36).
- **Theorem 22**: 모든 ν∈M^O_refl에 대해 반사-오라클-계산 가능한 ν-최적 (확률적) 정책이 존재한다. "deterministic optimal policies … are typically not reflective-oracle-computable."
  - 증명: λ^O_T(1|æ) = (V*(α) − V*(β) + 1)/2인 T를 만들고 O(T, æ, 1/2)로 행동을 고른다. **동률이면 오라클이 무작위화하며, 어느 행동이든 최적이다.**
- **Corollary 24 (Solution to the Grain of Truth Problem)**: 모든 l.s.c. 사전 w에 대해 Bayes-최적 π*_ξ는 반사-오라클-계산 가능하다.
- Theorem 25: 반사-오라클-계산 가능 다중 에이전트 환경에서 최적 정책들이 존재하며 반사-오라클-계산 가능하다(부분게임 완전 Nash). Corollary 26: 계산 가능 환경이면 limit computable하다.
- Example 27: 앞의 dogmatic prior 매칭 페니 반례.
- **Theorem 28**: σ와 π₁..πₙ이 반사-오라클-계산 가능하고 M^O_refl에서 평균적으로 점근 최적이면, πᵢ가 ε-best response일 확률이 1로 수렴한다(**확률 수렴**, a.s. 아님).
- Corollary 29: limit computable 정책들이 존재해 모든 계산 가능 다중 에이전트 환경에서 같은 결론이 성립한다(Thompson sampling, [LLOH16 Thm 4]).
- Nachbar·Foster–Young은 서론에서 인용만 할 뿐, **어느 조건을 어겨서 피하는지 명시적으로 논증하지 않음**(그 논증은 Wyeth 2025 §8에서 처음 나온다).
- limit computability는 "important because it allows our result to be computationally approximated"라는 **설계 목표**로만 제시되며, 필요조건으로 증명되지 않았다(프롬프트 서술과 일치).

---

## 9. Wyeth, Hutter, Leike & Taylor (2025), "Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games", arXiv:2508.16245

확인 수준: **[원문확인]** (arXiv v1 PDF 전문 텍스트, 42쪽, 2025-08-22 제출).

**문제 정식화**
- Def. 3 (Grain of truth property): ∀i, ∀π_{≠i}∈P^{n−1}, ∀σ∈G에 대해 σ^π_i ≪ ξ_i 이고 **π*_{ξ_i} ∈ P** (어떤 Bayes-최적 전략).
- Def. 4 (Strong grain of truth): w_i(ν)>0, σ^π_i ∈ M이고 π*_{ξ_i} ∈ P. 이것은 dσ/dξ ≤ w(σ)^{−1}을 함축한다. 실제로는 π*를 Thompson sampling 정책 π_TS로 바꾼 판본이 필요하다.
- §3 예시: 반복 PD에서 grim-trigger 계열 {g_t}는 strong grain을 만족하지만 G가 단일 게임이다.

**반사 오라클 쪽**
- Theorem 6: 반측도가 l.s.c. 조건부를 가지는 것과 어떤 pTM T에 대해 ν=λ_T인 것은 동치다(오라클 없음).
- Def. 7: 비이진 알파벳 반사 오라클.
- Theorem 11 = LTF16 Thm 6 (limit-computable 반사 오라클). Theorem 43: 비이진 판.
- Theorem 15: 게임과 전략의 pTM으로부터 주관 환경 σ_i의 O-estimable 조건부를 계산하는 알고리즘이 존재한다.
- **Theorem 18 (oracle-computable optimal strategy)**: 조건부가 O-estimable인 ν와 estimable Γ_t에 대해 rO-계산 가능 최적 전략이 존재한다. 본문은 이렇게 쓴다. "It would be natural to guess that since the values for each action are O-estimable, one can simply compute them to sufficient precision and choose the best. **However, this does not deal with ties between action values.** Instead we need to take advantage of O access again." 동률이면 오라클이 무작위화한다.
- Theorem 19: l.s.c. 조건부를 가진 모든 다인 게임에서 상호 최적 반응이 존재하고 반사-오라클-계산 가능하다(두 번째 재귀 정리 사용, 부분게임 완전).
- Theorem 20: P^O_refl에는 지배 원소 ζ가 있다. 가중치가 1로 합해질 필요는 없다("we don't actually need this").
- **Theorem 21**: 계산 가능 무한 반복 게임에서 π^i_j = ζ (i≠j), π_i = π*_{σ^π_i}이면, ε>0마다 σ^π-a.s. t_ε 이후 ε-Nash 균형의 이력 분포를 ε-like 한다([KL93a, Thm 2] 적용).
- §7 매칭 페니: 알려진 게임이면 Bayesian 플레이어가 반복 게임의 Nash로 수렴한다. γ가 0에 가까우면 대략 균등 무작위화가 된다.

**§8 Impossibility Results ([원문확인])**
- Nachbar 조건을 Learnability, Caution and Symmetry, **Purity**, Consistency의 네 가지로 정리한다(가정: 약우월 행동 없음, 순수 maxmin < minmax).
- P^O_refl은 **Purity를 어긴다**. 대각 정책 π(æ_{<t}) = 1 − flip(O₁(T_t, æ_{<t}, 1/2))는 결정론적 T_t와 길이 t−1 이력에서 다른 행동을 한다.
- Foster–Young 회피 논증: 앞의 4절에 정리함.

**§9 Asymptotic Optimality in Unknown Games**
- Def. 22: 평균 점근 최적. Def. 23: 타입 반사 오라클로 완성한 M^O_refl.
- Theorem 24 = LTF16 Thm 28.
- Theorem 25: σ가 O-estimable이고 π_{≠i}∈(P^O_refl)^{n−1}이면 σ^π_i∈M^O_refl.
- **Theorem 26**: estimable Γ_t와 **정규화되고 estimable한** 사전 w 위에서 π_TS는 rO-계산 가능하다.
- **"(Un)normalized weights w" 단락 (질문 4의 원천)**: l.s.c.(반측도) 가중치만 가정하면 샘플링이 실패할 수 있어 Thompson sampling의 행동이 과소정의된다. 원문은 이렇다. "it is natural to try to use the reflective oracle to somehow complete Thompson sampling. We could try to complete πTS's environment mixture ξ. Unfortunately this would not explicitly complete the weights which Thompson sampling needs access to … The reflective oracle could be used to directly complete each weight … but **it is unclear whether the individually completed weights would still sum to 1**." 각주 11: ξ를 Σw로 나눠 직접 정규화하는 것은 "is not even l.s.c."
- Theorem 27 = "[LTF16, Cor.20]"이라고 인용(arXiv LTF16에서는 Corollary 29. 인용 번호 불일치).
- **Theorem 28**: Δ₁ ⊂ M^O_refl ⊂ Δ₂. 모든 estimable 정규 환경을 포함하고(엄격 포함), limit-computable 조건부를 가진 측도 클래스에 포함된다. P^O_refl도 같다.

**§11 Conclusion / Future work ([원문확인])**
- "the (critical) assumption that all players use the same reflective oracle"의 정당화가 어렵다고 인정한다.
- Future work: 반사 오라클(과 P^O_refl)이 grain of truth 해들 가운데 얼마나 중심적이고 유일한지, grain of truth와 자기예측의 관계, 그리고 ∩_O P^O_refl에 estimable 측도 말고 다른 것이 있는지.
- **오라클 없는 완전 계산 가능 grain-of-truth 클래스의 존재/불가능은 다루지 않음** (프롬프트 서술과 일치).
- §3 "Note on computability": "The vast majority of strategies do not satisfy any reasonable computability standards." 계산 가능성은 "conceptual tool"이라고 본다.

---

## 10. Nachbar & Zame (1996), "Non-computable strategies and discounted repeated games", *Economic Theory* 8(1):103–122

확인 수준: **[간접]** — Springer 로그인 필요. RePEc 초록과 Dargaj & Simonsen (arXiv:2005.13921 / JET 2023)의 서술로 확인.

- 초록: "for a large class of discounted repeated games (including the repeated Prisoner's Dilemma) there exist strategies implementable by a Turing machine for which no best response is implementable by a Turing machine."
- Dargaj & Simonsen: 이 전략들은 부분게임 완전 균형이어야 한다는 조건이 붙고, 조건은 충분조건이며 저자들은 필요조건이 아니라고 추측했다. 구성에는 **재귀적으로 분리 불가능한 집합(recursively inseparable sets)**을 쓴다.
- 정확한 게임 클래스, δ 조건, 혼합 전략 허용 여부 **[미확인]**.

## 11. Knoblauch (1994), "Computable strategies for repeated prisoner's dilemma", *GEB* 7(3):381–389

확인 수준: **[간접]** (Dargaj & Simonsen 인용만).
- limit-of-means 보수에서, best response는 있지만 계산 가능한 best response는 없는 계산 가능 전략이 반복 PD에 존재한다. 그 전략이 Nash 균형인지는 요구되지 않았다/알려지지 않았다.

## 12. Fortnow & Whang (1994), "Optimality and domination in repeated games with bounded players", STOC '94, 741–749

확인 수준: **[간접]** (Dargaj & Simonsen 인용만).
- 반복 PD(limit-of-means)에서, 어떤 ε>0에 대해서도 계산 가능한 eventually-ε-optimal 응답이 없는 **다항시간 계산 가능** 전략이 존재한다. Knoblauch를 강화한 결과다.
- 할인 보수에 대한 결과 여부 **[미확인]**.

## 13. (추가 발견) Dargaj & Simonsen (2020/2023), arXiv:2005.13921, *JET* 213:105713

확인 수준: **[원문확인]** (arXiv v2 전문). **자세한 정독 노트는 [05_Dargaj_Simonsen_2023.md](05_Dargaj_Simonsen_2023.md).**
- Theorem 3.10: limit-of-means, 순수 전략에서 다음은 동치다. G가 P1에 대해 non-trivial(M₁ ≠ 순수 minmax) / best response가 없는 P2 전략이 존재 / best response가 없는 계산 가능 P2 전략이 존재 / BR은 있으나 계산 가능한 BR은 없는 계산 가능 s₂가 존재.
- Theorem 5.3: Nash 균형(또는 SPE)의 계산 가능 성분 s₂에 계산 가능 BR가 없는 경우가 존재하는 것과, |A₁|≥2이고 P1에게 엄격히 개인 합리적인 Nash 균형이 존재하는 것은 동치다. 이때 균형의 다른 성분 s₁은 계산 불가능하다.
- Theorem 4.3/4.4: 유리수 Folk 보수는 모든 성분이 계산 가능한 Nash/SPE로 달성된다.
- 매칭 페니와 가위바위보는 trivial이므로 이 메커니즘이 적용되지 않는다(Lemma 3.3).

## 14. 기타 관련 (한 줄씩, [간접])
- Canning (1992), "Rationality, Computability, and Nash Equilibrium", *Econometrica* 60(4):877–888: 모든 정의역에서 합리적인 단일 알고리즘은 없다. 풀 수 있는 게임의 부분집합에서는 합리성이 가능하다.
- Anderlini & Sabourian (1995), "Cooperation and Effective Computability", *Econometrica* 63(6):1337–1369: 비할인 반복 공통이익 게임에서 계산 가능 전략과 계산 가능 떨림 아래 파레토 효율 보수만 살아남는다.
- Binmore (1987) "Modeling Rational Players I": 초록상 계산 가능성 언급은 확인 못 함 **[미확인]**.
- Ben-Porath (1990), *GEB* 2(1):1–12: 혼합 전략 반복 게임에서 best-response 오토마톤 계산 복잡도 **[미확인]**.
