<!-- synthesis · claude_code · 2026-12-10 22:55 -->

# H5-B2 2라운드 종합 보고서 (synthesizer)

이 보고서는 두 분석과 각각의 공격문을 대조해 판정한 것입니다. 재검증으로 확인한 원문은 `H5_COMPLETION_CRITERIA.md` l.1–70과 `lean_FiniteGames.lean` l.105–204 두 곳뿐입니다. 그 밖의 [verified] 인용은 두 분석 본문이 붙인 출처를 그대로 옮겼고, 이번에 다시 열어 보지는 않았습니다. 파일은 하나도 수정하지 않았습니다.

---

## 0. 결론 표

| 항목 | 판정 | 두 분석 일치 여부 | 확신도 |
|---|---|---|---|
| **R1: ∃O ∀δ∈[0,1)** | **반증**. 범위: 모든 `RewardableZeroCounterGame`, 단 prior가 ξ^O처럼 a.s.-정지 확률적 O-표본기를 정확한 법칙으로 덮는 경우 | 반증이라는 결론은 일치. **범위는 불일치**: A는 "∀G 읽기에서만 반증, rpsGame과 ∃G는 미정", B는 "모든 G에서 반증". 이 보고서는 B 쪽 범위(Lemma T)를 채택 | 80% |
| R1의 더 강한 부분 결과 (G_□) | G_□에서는 제한 없는 정책이라도 서로 다른 두 할인율에서 동시에 최적일 수 없음. 즉 \|D_π\|≤1 | A만 제시. 결론 자체에 필요하지는 않음 | 75% |
| 증명된 가장 강한 양의 형태 | **임의의 가산 S⊆[0,1)에 대해 ∃O ∀δ∈S** (모든 게임에서 동시에). 따라서 ∀δ∃O도 성립 | 일치 | 80% |
| 음의 형태 | 고정된 O마다 Δ(Π_O)는 가산. 따라서 비가산 집합, 공빈약(comeager) 집합, 양측도 집합 어느 것도 하나의 O로 덮을 수 없음 | 일치 | 80% |
| 고정 O의 정확한 범위 | D_O = (미리 정한 정밀도로) O-추정 가능한 δ = 결정론적 출력 O-이름을 갖는 δ | 표현만 다르고 같은 것으로 보임. 둘 다 스케치 수준 | 65% |
| R2.1 Lemma A / C_B | **PASS** | 일치 | 90% |
| R2.2 Lemma B 독립성 | **PASS** (fresh flip 의미론을 모델 가정으로 명시해야 함) | 일치 | 88% |
| R2.3 모든 δ에서 ¬DetEst | **PASS** | 일치 | 88% |
| R2.4 normalizedValue = Wyeth 정규화 가치 | **PASS** (zero-evidence, δ=0 관례를 명시해야 함) | 일치 | 88% |
| R2.5 prefix-scan selector | **PASS**. Lemma T로 더 강해짐: 동률이 δ에 민감함 | 일치 | 85% |
| R2.6 정책 쪽 가정 | **GAP**. 기준 표(l.50) 문구 문제이고, 수학 문제는 아님 | 일치 | 85% |
| **H5-B2** | **CLOSED 불가 → H5 = `PARTIAL`** (고정 결정 2에 따름) | 일치 | 80% |

---

## 1. R1 판정

### 1.1 채택할 논증: Lemma T (B 분석, 원 출처는 B에 대한 공격문)

**설정.** [inference] D_π를 다음 집합으로 둔다: π가 0<historyMass, 0<evidence인 모든 이력에서 정확히 최적이 되는 δ∈[0,1). 그리고 Δ(Π_O) := ⋃_{π∈Π_O} D_π로 둔다.

- [verified: `lean_FiniteGames.lean` l.135–145] 도달 가능성과 evidence는 δ와 무관하다. 정책의 support도 δ와 무관하다.
- 도달 가능한 이력 h와 π-support에 속한 행동 a에 대해 다음 급수를 정의한다.

  W_{h,a}(z) = Σ_j z^j 𝔼^π_ξ[r_{t+j} | h, A_t=a]

  이 급수는 |z|<1에서 해석적이다. (1−z)W_{h,a}(z)는 "h에서 a를 강제하고 이후 π를 따른 정규화 가치"다. [inference]

**정리 (Lemma T).** [inference] 다음을 고정한다: O, G, 그리고 D_π≠∅인 π∈Π_O. 그러면 도달 가능하고 evidence가 양수인 이력 h와, support 안의 서로 다른 두 행동 a≠a′가 존재해서 F := W_{h,a} − W_{h,a′} ≢ 0이다.

**증명 골격.** [inference] 귀류법을 쓴다. d∈D_π를 하나 고정하고, 시험 대상인 모든 이력의 모든 support 쌍에서 급수가 같다고 가정한다.

1. **상수.** 다음을 준비한다.
   - v: 단계 게임 값.
   - q_−: 유리수 minimax 열.
   - (r_+, b_+): payoff R>v인 칸. [verified: `lean_FiniteGames.lean` l.119–125] 존재 근거는 stageCap_bound와 row_rewardable이다.
   - g: counterMove 열에 대한 최선 응답 payoff의 최솟값. [verified: l.115–117] counter_zero와 counter_best_pos에 의해 g>0이다.
   - N, L: d^N < ½(1−d)g, d^L < ½(1−d)(R−v)를 만족하게 고른다.
2. **상대 ν.** ν는 다음 주기를 반복한다.
   - 처음 N 라운드: 현재 이력에서 ã∼π(·|h)를 독립적으로 표본추출하고 counterMove(ã)를 낸다.
   - 이어서 (i,a) 쌍마다 L 라운드 블록을 하나씩 둔다. 학습자가 위치 i에서 a를 냈으면 블록 내내 b_+를 내고, 아니면 q_−를 낸다.

   ν는 π의 코드, 유한 payoff 표, N, L만 쓴다. δ는 런타임에 받지 않는다. 모든 이력에서 a.s. 정지하므로, 사전 안의 C_B 기저 인덱스가 양의 무게 w로 **정확한 법칙** ν를 갖는다. [verified: `r1_A_revised.md` l.26–30, 42–48, 두 분석이 인용]
3. **merging.** P_ξ ≥ w·P_ν이므로 KL ≤ log(1/w)다. 여기에 chain rule과 Pinsker를 적용하면 𝔼_ν[e_t]→0이다 (e_t는 K-라운드 창 TV). 첫 행동 a로 조건화하면 오차는 e_t/p_a 이하다.
4. **블록 비교.** 두 가지 하한·상한을 비교한다.
   - a 분기의 블록 (i,a): 블록 시작 이력은 도달 가능하다 (p_a>0). 그곳에서 π가 최적이므로 "r_+ 한 번, 이후 maximin" 계획보다 못하지 않다. 따라서 블록 보상 ≥ (1−d)(R − e/p_a) + dv − d^L.
   - a′ 분기: ν가 q_−를 내므로 블록 보상 ≤ v + e/p_{a′}.

   급수가 같다는 가정은 이 고정 오프셋 블록 합들이 같다는 뜻이다. 따라서 e가 작으면 서로 다른 두 행동이 동시에 ε 이상의 확률을 가질 수 없다. 즉 π는 거의 순수해진다.
5. **주기 시작에서의 모순.** 거의 순수한 π에게 ν의 counter는 stage 보상 ≤ 1−Σπ² → 0을 준다. 그래서 V^π ≤ d^N + o(1)이다. 반면 최빈 행동의 counter 열에 대한 최선 응답을 강제하면 ≥ (1−d)g·max π − o(1)을 얻는다. d^N < ½(1−d)g이므로 모순이다. 이 논증은 d=0에서도 성립한다.

**δ-독립성에서 반증으로.** [inference] F는 ξ와 π로만 정해지고 d와 ν에는 의존하지 않는다. 임의의 δ∈D_π에서 a, a′는 모두 support에 있으므로 두 강제 가치가 같아야 한다. 즉 (1−δ)F(δ)=0이다. 따라서 D_π ⊆ F^{-1}(0)∩[0,1)이다. 0이 아닌 해석함수의 영점은 (−1,1)에서 이산적이므로 D_π는 가산이다. Π_O도 가산이므로 Δ(Π_O)는 가산이다.

### 1.2 정확한 정리 진술

> **정리 R1.** [inference] 다음 조건을 둔다.
> - O는 임의의 binary step reflective oracle이다.
> - G는 임의의 `RewardableZeroCounterGame m n`이다.
> - Π_O = RandEst_O이다.
> - ξ는 O의 a.s.-정지 확률적 O-표본기를 각각 양의 무게와 정확한 법칙으로 포함하는 사전이다 (round-1의 complete-then-wrap ξ^O가 여기에 해당한다).
>
> 그러면 {δ∈[0,1) : BRClosed(Π_O, ξ, G, δ)}는 가산이다. 특히 ¬∃O ∀δ∈[0,1) BRClosed이고, 이는 G를 ∀로 읽든 ∃로 읽든 같다.
>
> **따름정리 (양의 형태).** [inference] 임의의 가산 S⊆[0,1)에 대해, 하나의 O가 모든 G에서 동시에 ∀δ∈S BRClosed(Π_O, ξ^O, G, δ)를 만족한다. 구성은 예약된 oracle-free looping machine의 입력 j에 completion cutoff δ_j를 배정하고, Wyeth App. C의 subset extension으로 확장하는 것이다. 각 δ_j는 cutoff 이분법으로 이름을 얻고, 그 이름으로 certified tournament를 돌린다. [verified: `wyeth2025_fulltext.txt` App. C l.1803–1816, 두 분석이 인용. 이번에 직접 재확인하지는 않음]

### 1.3 범위 불일치를 Lemma T로 정리한 이유

A의 최종본은 rpsGame을 "미정"으로 두었습니다. 이는 A의 G_□ 증명에 대한 Claude 측 공격 때문인데, 그 공격의 요지는 두 가지였습니다: 기준선(baseline) 1/2 때문에 β배 하한이 이기지 못하고, π-mass 0인 off-path 분기는 merging으로 통제되지 않는다는 것.

- [inference] Lemma T는 두 문제를 다 피합니다.
  - 기준선 문제: maximin 값 v를 비교 양쪽에 명시적으로 넣고, maximin 보장은 상대 분포와 무관합니다.
  - off-path 문제: 비교를 **support 안의** 행동 a, a′로만 하므로 1/p_a로 통제됩니다.
- 따라서 A의 "rpsGame 미정"은 A 자신의 증명 경로에만 해당합니다. Lemma T가 성립하면 그 판정은 대체됩니다. 실제로 codex 쪽(A의 저자 풀)이 B를 공격하면서 바로 이 모든-게임 논증을 제시했는데, 자기 개정본에는 반영하지 않았습니다. 그래서 두 문서 사이에 불일치가 남았습니다.
- 단, Lemma T를 검증한 것은 원 저자(B 공격문)와 B 저자 두 번뿐입니다. 독립적인 제3의 재검토가 남아 있습니다 (§4, §5).

### 1.4 탈출로 (모두 닫힘)

[inference] [verified: `lean_FiniteGames.lean` l.110, l.130]

- 정책이 δ를 읽는 방법: `Policy`는 History → PMF이므로 정책 정의역이 바뀌어 불가.
- δ를 G에 싣는 방법: payoff는 ℚ이고 percept는 ⟨b, payoff⟩뿐이다. 실수 필드 stageCap과 rewardGap은 percept에 나타나지 않는다. δ마다 다른 게임을 쓰면 고정 게임 시험이 아니게 된다.
- 더 강한 O: Π_O는 여전히 가산이고, Lemma T는 O에 대해 균일하다.
- 구간에서 최적인 단일 정책: D_π가 이산이므로 불가.

---

## 2. R2 판정

**R2.1 Lemma A / C_B — PASS.** [inference]
- 질의가 정확히 q(또는 부분 프로그램의 completion cutoff)에 떨어지면, 닫힌 bracket이 어느 답이든 q를 끝점으로 보존한다.
- 독립 균등 실수와의 비교는 a.s. 정지한다.
- tree rejection은 양의 질량 노드에서 fresh trial로 정확한 조건부 법칙을 준다. 질량 0 노드는 raw 프로그램이 발산할 수 있지만, 보완된 bit sampler는 a.s. 정지하고 그 노드에 도달할 확률은 0이다.
- wrapper는 "이미 보완된 child"를 합성한 뒤 C_B를 적용한다. 그래서 커널 λ̄_{T∘f}(·|x) = λ̄_T(·|f(x))가 정확히 보존된다. 이것으로 기준 문서 l.8의 위험 (i)도 해소된다.

**R2.2 Lemma B — PASS, 모델 가정 명시 필요.**
- [verified: `wyeth2025_fulltext.txt` l.463–487, 1732–1747, 두 분석이 인용] Wyeth는 독립 응답과 `flip(O(T,x,p))` 의미론을 명시한다.
- [inference] LTF는 확률적 인터페이스와 모순되지 않는다. 다만 LTF 줄 인용은 A의 공격문이 재확인하지 않았으므로 Wyeth만 인용할 것을 권한다.
- [inference] memoization 반례: 전처리기가 무작위 동률 질의를 1이 나올 때까지 반복하면, 출력은 고정이지만 child 법칙이 바뀐다. 따라서 "질의마다 새로운 독립 flip"은 반드시 본문에 모델 가정으로 적어야 한다.

**R2.3 모든 δ에서 ¬DetEst — PASS.** [inference]
- 원 정리를 이렇게 다시 쓴다: "π\*-도달 가능하고 evidence가 양수인 모든 이력에서 양의 π\*-질량을 갖는 𝒞_O-selector는 없다."
- σ(pure refinement)가 도는 이력은 π\*-도달 가능하다. 지지된 행동은 Q\*-최대이므로 N단 Bellman 대입으로 V\*−V^σ ≤ δ^N이다.
- E_t↓E_∞ ≥ w_c > 0이므로 고정 N에서 E_{t+N}/E_t → 1이다. 극한 순서는 t→∞ 다음 N→∞이다.
- 강제 이득은 ≥ (1−δ)g로 수렴한다. 동시 수(simultaneous move)라서 현재 행을 바꿔도 예측 상대 법칙은 그대로다. SelfDom은 쓰지 않는다.
- DetEst가 있으면 1/(4m) 정밀도 추정과 최대값 선택으로 selector가 만들어지므로 ¬DetEst가 따른다.

**R2.4 normalizedValue — PASS.** [inference; verified: `lean_FiniteGames.lean` l.159–181 직접 확인]
- γ_t = δ^{t−1}, Γ_t = δ^{t−1}/(1−δ)로 두면 계수는 (1−δ)δ^j이고 꼬리는 ≤ δ^N이다.
- 남은 관례 두 가지를 본문에 적어야 한다:
  - zero-evidence에서 nextMass=0이고 predictReal=0이다. 이 경우 확률 질량이 없다.
  - δ=0에서 Wyeth의 달력식 Γ_t는 t≥2에서 0이 된다. 그래서 Lean의 단계별 근시안적 목적을 별도로 구현해야 한다.
- B의 δ^t 지수 오류는 수정되었다.

**R2.5 prefix-scan selector — PASS, 강화됨.** [inference]
- 입력이 payoff와 불일치하면 기본값으로 거른다. 불일치하는 첫 지점에서도 기본값을 낸다.
- 이렇게 해서 각 입력마다 a.s. 하나로 정해진 출력을 내는 𝒞_O 함수가 된다. 이것은 Purity(모든 h에서 ν 하한)가 아니라 "도달 가능한 이력에서만" 동작하는 selector다. R2.3을 위의 재진술 형태로 인용하면 충분하다.
- 결론: π\*는 어떤 도달 가능 이력에서 정확한 동률로 혼합한다 (존재 증명이며, 고정 결정 4를 충족한다).
- Lemma T로 강화: 그 동률은 해당 δ에서만 성립하고, 근방의 할인율에서는 성립하지 않는다.

**R2.6 정책 쪽 가정 — GAP (문구).**
- [verified: `H5_COMPLETION_CRITERIA.md` l.6, l.50, l.63] l.50의 Π-표는 "근사기가 𝒞에 듦"을 별도 요구로 남겨 두고 있다. 그런데 l.6의 정정은 그 요구가 곧 DetEst라고 밝혔다.
- [inference] 문구를 그대로 적용하면 두 가지가 깨진다고 집계된다. 그러면 l.63의 "Purity만 빠질 것" 규칙에 걸린다.
- 수리 방법: l.50 표에 DetEst의 양화를 명시한다. 시험 대상 π에는 DetEst를 요구하지 않고, 비교자 ρ에는 DetEst를 요구한다. 그리고 "근사기 ∈ 𝒞"를 DetEst 예외 안으로 옮긴다.
- 그 밖의 닫힘은 성립한다: 𝒞_O-순수 정책 포함, forceAction 닫힘, DetEst 비교자 ⊆ Π_O, C1, C2, C3, C5.
- 사용자가 결정할 문구 문제이며, B2 판정은 바꾸지 않는다.

---

## 3. H5-B2 판정: **PARTIAL**

- [verified: `H5_COMPLETION_CRITERIA.md` l.12] 기준 문구는 "∃O∀δ가 거짓임이 증명되면 그 반증 자체를 결과로 기록하고 H5는 `PARTIAL`"이다.
- [inference] 정리 R1이 바로 그 반증이다. ξ^O를 쓰는 고정된 증인 구도에서는 어떤 G에서도 모든 실수 δ를 덮을 수 없다.
- 따라서 B2는 종이 증명으로 CLOSED될 수 없다. 사용자가 결정 2를 바꾸지 않는 한 그렇다.
- [inference] 결과로 기록할 수 있는 것:
  1. 임의의 메커니즘은 DetEst(Purity)를 깨야 한다 (H5-A/B1 쪽).
  2. 증인 구도는 W1–W5, C1/C2/C3/C5, CoversPure, 정확한 SelfDom을 만족한다. 정책 가정 중 깨지는 것은 최적 정책의 DetEst 하나뿐이다. π\*는 도달 가능한 정확한 동률에서 혼합하며, 그 동률은 δ에 민감하다.
  3. 하나의 O가 임의의 가산 δ-집합을 덮는다.
  4. 모든 실수 δ를 덮는 단일 O는 없다. 고정 O에서 덮이는 δ는 가산이다.
- 상태 문구 제안: 「임의 메커니즘은 Purity(DetEst)를 깨야 함(증명). 반사 오라클은 임의의 가산 δ-집합에서 증인을 줌(증명). 모든 실수 δ를 동시에 덮는 단일 오라클은 존재하지 않음(증명, Lemma T 재검토 대기).」
- 주의: 기준 l.55의 기본 PARTIAL 문구("깨는 메커니즘의 존재는 미확인")는 현재 상태와 맞지 않는다. 위 문구로 교체해야 한다.
- 신규성: Lemma T와 G_□ separation 모두 **[미확인]**이다.

---

## 4. 해결 안 된 반론 (원문 요지 그대로)

1. **Lemma T의 독립 재검토** (B 저자, "Moderate"). 원문 요지: 「Lemma T is a paper proof checked once by me. Re-verify: transferring block rewards from ν to ξ conditional on a supported first action (the factor 1/p_a); that the K-round window covers both the block and the first N rounds.」
   - [inference] 내가 읽은 바로는 두 단계 모두 성립한다. 주기 길이 K = N + N·m·L로 잡으면 위치 i에서 블록 (i,a)가 창 안에 끝난다.
   - 다만 지금까지 원저자 1명과 재확인 1명만 보았으므로 레드팀 기준의 "갭 0건"을 선언하기에는 이르다.
2. **게임 양화 범위** (A에 대한 공격문, MAJOR). 원문 요지: 「"∃O∀δ∀G" is refuted… "∃O∃G∀δ", or a fixed G such as `rpsGame`, is open.」
   - [inference] Lemma T가 맞다면 이 반론은 해소된다. A 최종본은 아직 이 입장을 유지하고 있다.
3. **사전 범위** (이 보고서의 지적, 두 분석 모두 다루지 않음). [inference]
   - Lemma T와 A의 G_□ 논증은 모두 **확률적** 상대(ν, μ)가 사전에 정확한 법칙으로 들어 있어야 한다. B 공격문: 「Pure coverage alone would not justify this step.」
   - round-1 증인 ξ^O는 이를 만족하므로 고정된 증인 구도에 대한 반증은 완결된다.
   - 그러나 "𝒞_O-순수 상대만 덮고 SelfDom을 만족하는 **다른** 풍부한 사전"을 고르면 ∃O∀δ가 살아나는지는 다루지 않았다.
   - 그런 사전에서는 상대가 사전 지식 없이 혼합 정책을 counter할 수 없으므로 반증 경로가 막힌다. 다만 고정 결정은 ξ^O를 증인으로 두고 있으므로 이것은 결정 범위 밖의 질문일 수 있다.
4. **정확한 범위 D_O** (A의 공격문 MINOR, B §4.2). 원문 요지: 「the "exact characterization" … is only sketched, and the refutation does not need it.」
   - 필요성 방향(최적 π → δ가 O-추정 가능)은 다음에 의존하는 스케치다: certificate의 a.s. 정확성, interleaved search의 a.s. 정지, F의 컴팩트 구간 위 균일 O-추정과 도함수 상계.
   - A("pre-specified precision O-estimable")와 B("deterministic-output O-name")의 동치도 B 공격문의 한 문장 논증뿐이다.
5. **P2의 동시 cutoff 배정** (B §4.3). 원문 요지: 「relies on Wyeth App. C "reflectivity on subsets" for countably many prescribed cutoffs at once. That was checked through r1 citations, not re-read here.」

---

## 5. 다음 행동

**증명·확인할 것**
1. Lemma T 독립 재검토 (최우선). 블록 창 길이, 1/p_a 전이, d=0 경우, 귀류 가정이 쓰이는 이력 범위(첫 N 위치)를 확인한다.
2. Wyeth App. C l.1803–1816을 직접 읽고 가산개 cutoff 동시 배정(P2)을 확인한다.
3. (선택) D_O 정확한 특성화를 독립 명제로 정리한다. 반증에는 필요 없다.
4. (선택) 순수 상대만 덮는 대안 사전에서의 ∃O∀δ (§4-3).
5. 신규성 문헌 대조: δ-separation, Lemma T.

**사용자가 결정할 것**
1. **결정 2를 유지할지.** 유지하면 H5 = `PARTIAL`이고, 반증을 결과로 기록한다. 아니면 "미리 지정한 임의의 가산 S에 대해 ∃O∀δ∈S"(또는 ∀δ∃O)로 바꿀지. 바꾸면 B2는 종이로 CLOSED 후보가 된다 (Lemma T와 무관하게 양의 결과만으로).
2. 기준 l.50 Π-표 문구 수리(R2.6)와 l.55 PARTIAL 상태 문구 교체.
3. 결정 4(존재 증명으로 충분)의 확정. 현재 "잠정, 사용자 확인 대기"로 되어 있다 (l.14).
4. 대안 사전 질문(§4-3)을 범위 안으로 볼지.

**Lean으로 옮길 부분** [inference]
- 우선순위가 높은 것: 오라클과 무관한 순수 확률 및 해석학 부분.
  - (a) 강제 행동 가치의 멱급수 표현과 "support 행동의 강제 가치 = V^π"
  - (b) D_π ⊆ F^{-1}(0)과 해석함수 영점의 이산성에서 가산성으로 가는 단계
  - (c) R2.3 selector 정리. `optVal_bellman`과 `finite_to_infinite_window`를 재사용할 수 있다 [verified: 두 분석이 `lean_FiniteGames.lean` l.3314–3319, 665–670으로 인용]
- merging(KL chain rule, Pinsker)은 Mathlib 지원을 먼저 확인해야 한다.
- 반사 오라클 의미론(Lemma A/B, C_B)은 형식화 비용이 크다. 기준상 B2는 종이로 닫아도 되므로 후순위로 둔다.
