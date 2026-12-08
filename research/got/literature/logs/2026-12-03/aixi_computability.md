# AIXI / Solomonoff 계산 가능성 문헌: 반측도 혼합에서 ε-최적 정책의 계산 가능성

조사일: 2026-12-03. 기존 노트(`GrainOfTruth/research/literature/01·03·04`)의 LH15 UAI 판 정리(표 1, Thm 8/11/14/17/18, Cor 13/22)는 반복하지 않는다. 이 문서는 그 위에 다음을 더한다.

- 저널판 TCS 2018 원문 확인(기존 04번 표의 5′ "[미확인]" 해소)
- Leike 2016 학위논문 6·7장 원문 확인
- **할인 독립성(δ-independence)**을 정리별로 판정
- Wyeth–Hutter 2025(반측도 = 신뢰집합/Choquet) 등 2020–2026 문헌

표기: [원문확인] = 전문 PDF에서 직접 읽음. [초록/2차] = 초록이나 검색 요약. [미확인]. [분석] = 원문에 근거한 이 조사자의 추론이며 검증이 필요하다.

읽은 원문 (모두 이번 세션에서 PDF 텍스트를 추출해 읽음):

- Leike & Hutter, "On the Computability of Solomonoff Induction and AIXI", *TCS* 716 (2018) 28–49, 저자 수락 원고 43pp: https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01 (PDF: …/bitstreams/47b4e0d0-ec54-41a8-81c4-1e22d3a092ea/download)
- Leike, *Nonparametric General Reinforcement Learning*, PhD thesis ANU 2016, arXiv:1611.08944 (196pp): https://arxiv.org/abs/1611.08944
- Leike & Hutter, ALT 2015 판, arXiv:1507.04124: https://arxiv.org/abs/1507.04124
- Wyeth & Hutter, "Value Under Ignorance in Universal Artificial Intelligence", arXiv:2512.17086 (AGI 2025 확장판): https://arxiv.org/abs/2512.17086
- Catt, *On the Foundations of Universal Artificial Intelligence*, PhD thesis ANU 2022: https://openresearch-repository.anu.edu.au/bitstreams/54b45151-594d-4507-8428-0e91671652a3/download
- Meulemans et al. (Hutter 공저), "Embedded Universal Predictive Intelligence", arXiv:2511.22226: https://arxiv.org/abs/2511.22226
- Martin, Everitt & Hutter, "Death and Suicide in Universal AI", arXiv:1606.00652 (표지만 확인)

---

## Q1. Leike & Hutter 2015/2018: (ε-)최적 정책 정리의 정확한 진술, 할인 고정 여부, 반측도/측도 구분

### Takeaway
저널판 TCS 2018은 UAI 2015와 ALT 2015를 합치고 **재귀형 가치함수로 다시 썼다.** 그 결과 표 2에서 AIXI는 "Δ⁰₃, Σ⁰₁-hard (optimal) / Δ⁰₂, Σ⁰₁-hard (ε-optimal)"이다. 오라클 없이 "계산 가능 ε-최적 정책이 없다"는 결과는 두 갈래뿐이다.

- **Thm 23**: 최적 정책, 모든 UTM.
- **Thm 25**: ε=1/9, **특별히 고른 UTM U′(=혼합 ξ′)**.

두 증명 모두 **정규화 가치(1/Γ_t)**를 쓰며, 거기서 나오는 간극은 **할인 γ에 의존하지 않는다**(Γ_t>0만 가정). 두 결과 모두 단일 에이전트·일반 환경 클래스에 대한 것이다. **측도 환경이면 ε-최적이 계산 가능하다(Cor 22).** 따라서 반측도라는 점이 하계의 본질이다.

### Cited Findings
- [원문확인] TCS 2018은 "combines the results from Leike and Hutter (2015a) and Leike and Hutter (2015b). … We also rewrote everything in terms of the recursive value function (which is arguably the correct one), which also removes the distinction between finite and infinite lifetime discounting." 따라서 UAI판 표 1의 DC/LT 구분과 반복형(iterative) 행은 저널판 본표(Table 2)에서 재귀형 하나로 합쳐졌다. 반복형은 §5 Table 4로 분리됐다. — [TCS 2018 AAM p.4](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] TCS 2018 Table 2: "AIMU Δ⁰₂ | Δ⁰₁; AINU Δ⁰₃, Π⁰₂-hard | Δ⁰₂, Σ⁰₁-hard; AIXI Δ⁰₃, Σ⁰₁-hard | Δ⁰₂, Σ⁰₁-hard". 캡션: "Hardness results for AIXI are with respect to a specific universal Turing machine." 학위논문 Table 6.2도 같다. — [TCS 2018](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01); [Leike 2016 thesis p.102](https://arxiv.org/abs/1611.08944)
- [원문확인] **번호 대응**: TCS 2018 ↔ 학위논문 ↔ UAI 2015
  - Lemma 16 ↔ Lem 6.8 ↔ Lem 7: V*_ν가 Δ⁰₂
  - Thm 17 ↔ 6.9 ↔ 8: 최적 정책은 Δ⁰ₙ₊₁
  - Thm 20 ↔ 6.11 ↔ 11: ε-최적은 Δ⁰ₙ
  - Cor 22 ↔ 6.14 ↔ 13: AIMU
  - **Thm 23 ↔ 6.15 ↔ 14: No AIXI is computable**
  - Thm 24 ↔ 6.16: AINU Π⁰₂-hard
  - **Thm 25 ↔ 6.17: Some ε-optimal AIXI are Σ⁰₁-hard**

  기존 노트가 UAI 번호를 쓰므로 Lean 문서에서 인용할 때 주의할 것. — [TCS 2018](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01); [thesis §6.3](https://arxiv.org/abs/1611.08944)
- [원문확인] Def 19 (ε-Optimal Policy): "A policy π is ε-optimal in environment ν iff V*_ν(h) − V^π_ν(h) < ε for all histories h ∈ (A×E)*." 즉 **모든 이력에서 성립하는 uniform 정의**다. 학위논문 Def 4.13은 같은 정의에 "a policy that is ε-optimal at t = 0 is not necessarily ε-optimal in later time steps"를 덧붙인다. — [TCS 2018 p.~17](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01); [thesis p.58](https://arxiv.org/abs/1611.08944)
- [원문확인] 가치는 정규화된다: "V^π_ν(æ<t) := (1/Γ_t) Σ_{k≥t} Σ_{e_t:k} γ(k) r_k ν(e_{1:k}|e_{<t}‖a_{1:k}) if Γ_t > 0", 보상은 [0,1]이다(Assumption 5b). 할인은 "We fix a discount function γ … Assumption 5(a) The discount function γ is lower semicomputable."로 **임의의 l.s.c. γ를 하나 고정한다.** 하계 절은 "Throughout this section, we assume that Γ_t > 0 for all t."로 시작한다. — [TCS 2018 §2](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] **Thm 23 (No AIXI is computable)**: "AIXI is not computable for any universal Turing machine U."
  - 증명: π*_ξ가 계산 가능하다고 가정한다. π*_ξ를 따르면 r=0, 이탈하면 그 뒤 영원히 r=1을 주는 결정론적 μ를 만든다.
  - 그러면 "V*_ξ(æ<t) = V^{π*_ξ}_ξ(æ<t) → V^{π*_ξ}_μ(æ<t) = 0"이므로 V*_ξ(æ<t) < w(μ)인 t가 존재한다.
  - 한편 이탈 정책 π는 "V^π_ξ(æ<t) ≥ w(μ) μ(e<t‖a<t)/ξ(e<t‖a<t) · V^π_μ(æ<t) ≥ w(μ)"이다. 이로써 모순이 나온다.

  여기서 V^π_μ=1은 **정규화 가치이므로 γ와 무관하다.** — [TCS 2018 Thm 23](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01); [thesis Thm 6.15](https://arxiv.org/abs/1611.08944)
- [원문확인] **Thm 25 (Some ε-optimal AIXI are Σ⁰₁-hard)**: "There is a universal Turing machine U′ and an ε > 0 such that any ε-optimal policy for AIXI is Σ⁰₁-hard."
  - 구성: 관측 1^{n−1}0이 나올 때까지 ξ를 흉내 내는 ν를 만든다. 그 뒤 α를 고르면 "rewards 1/2 forever", β를 고르면 "rewards 1 forever if n ∈ A, otherwise the environment ν ends". 그리고 ξ′ := ½ν + ⅛ξ로 둔다.
  - 결론: "In both cases |V*_ξ′(hβ) − V*_ξ′(hα)| > 1/9. Hence we pick ε := 1/9".
  - **ε=1/9는 γ에 의존하지 않는다**(정규화 가치 + Γ_t>0). — [TCS 2018 Thm 25](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01); [thesis Thm 6.17](https://arxiv.org/abs/1611.08944)
- [원문확인] 저자들의 비교: "the former [Thm 23] talks about optimal policies and shows that they are not computable, but is agnostic towards the underlying universal Turing machine. The latter talks about ε-optimal policies and gives a stronger hardness result, at the cost of depending on one particular universal Turing machine." — [TCS 2018 p.25](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] 측도인 경우: Cor 22 "If the environment μ ∈ M is a measure and the discount function γ is computable, then AIMU is limit computable (Δ⁰₂), and ε-optimal AIMU is computable (Δ⁰₁)." 근거는 "Any lower semicomputable measure is computable (Li and Vitányi, 2008, Lem. 4.5.1)"와 ε/2-유효 지평선 H_t(ε/2)에서의 절단이다. **이 경우 γ가 계산 가능해야 하고, 절단 길이가 γ에 의존한다.** — [TCS 2018 Cor 22](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] 초록의 "AIXI is not limit computable"은 본문에서 "by default, AIXI is not limit computable (Δ⁰₂). When picking the next action, two or more actions might have the same value … determining whether such a tie exists is difficult."로 설명된다. 그런데 재귀형 AIXI의 표상 하계는 Σ⁰₁-hard뿐이다. 따라서 기존 노트 03번의 지적("재귀형 AIXI의 limit computable 여부는 결정되지 않음")은 **저널판에서도 그대로 유효하다.** — [TCS 2018 p.3–4](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] TCS 2018 §8.2 Open Questions의 원문 목록은 세 가지다. "1. Is there a universal mixture ξ such that iterative AIXI's argmax operator ties infinitely often? 2. … ties only finitely many times? 3. Do the lower bounds on M and M_norm given in Theorem 12 and Corollary 13 hold for every universal Turing machine?" 그 앞 문단: "The lower bounds in Theorem 25, Theorem 31, Theorem 12, and Corollary 13 were only provided with respect to one specifically chosen universal Turing machine … this result could be strengthened if it turned out that these lower bounds hold for all universal Turing machines." — [TCS 2018 §8.2](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] Discussion: "This ε does not have to be constant over time, we may let ε → 0 as t → ∞ at any computable rate" (상계 쪽 이야기). — [thesis §6.7](https://arxiv.org/abs/1611.08944)

### Inferences
- [분석] **Thm 23의 증명은 실제로 정리 진술보다 강한 것을 준다.** 최적성 가정은 "V*_ξ = V^π_ξ"에만 쓰인다. 임의의 계산 가능 π에 같은 μ_π를 만들면 다음이 나온다.
  - on-policy 수렴(학위논문 Cor 4.20은 임의의 정책에 대해 성립)으로 V^π_ξ(æ<t) → 0.
  - 사후가중치 하한으로 V*_ξ(æ<t) ≥ w(μ_π).
  - 따라서 **모든 계산 가능 π는 자기 on-policy 이력에서 ε < w(μ_π)인 ε-최적성을 깬다. 모든 γ(Γ_t>0)에서 그렇고, 이 ε은 γ와 무관하다.**
  - 다만 **ε = w(μ_π) ≈ 2^{−K(μ_π)}는 π에 의존한다.** 프로젝트가 원하는 "π에 균일한 ε̄"는 이 논증만으로는 나오지 않는다.
  - 반례 정리에 해당하는 것이 Bad priors Thm 7(dogmatic prior)이다. 사전을 고를 수 있으면 ε̄를 π에 균일하게 만들 수 없다.
- [분석] Thm 23 논증은 반복 게임으로 바로 옮겨진다. 매칭 페니에서 상대 프로그램 클래스가 모든 계산 가능 프로그램이면 다음 μ_π도 계산 가능한 상대다. "에이전트가 π를 따르는 동안 π의 행동을 맞혀 이기고, 이탈한 뒤에는 영원히 져 준다."

  따라서 **프로젝트의 ε ∝ (1−δ)는 곧바로 ε = w(μ_π)(δ에 무관, π에 의존)로 강화될 가능성이 높다.** 확인할 것: 게임 틀에서 μ_π에 대한 on-policy 가치 수렴과 사후 하한(ξ(h) ≤ 1).
- [분석] Thm 25는 "ε 고정(1/9), δ에 무관, 계산 가능 ε-최적 정책 없음"을 준다. 그러나 다음 조건이 붙는다.
  - (i) **특정 혼합 ξ′(존재 양화)**에서만 성립하며, 임의로 주어진(고정된) 혼합에서는 아니다.
  - (ii) 일반 환경 클래스에서 성립하며, "상대 프로그램 위의 혼합"이라는 알려진 게임 구조에서는 아니다.
  - (iii) 하드니스의 핵심이 **반측도 질량 손실**("otherwise the environment ν ends" → 가치 0)이다. 측도면 Cor 22에 따라 ε-최적이 계산 가능하므로 이 구성은 불가능하다.

  프로젝트의 양화가 "**어떤** 고정 l.s.c. 사전에 대해(∃)"라면, Thm 25를 게임으로 옮긴 판이 목표를 거의 함축할 수 있다. 상대 프로그램이 트리거 이력 뒤에 ∃k η이면 "져 주기", 아니면 비정지하는 식이다. "**모든** 고정 사전에 대해(∀)"라면 미해결로 보인다.
- [분석] 반측도가 δ-독립 ε̄를 막을 수 있는 지점: 매칭 페니에서 "균일 무작위화 → 정규화 가치 ≥ 1/2"라는 보장은 ξ가 측도일 때만 성립한다. 반측도면 잃어버린 질량이 보상 0으로 계산되어 V*_ξ(h)가 1/2보다 작을 수 있다(아래 Q4 Wyeth–Hutter의 Choquet/비관 해석).

  따라서 "V*_ξ(h) ≥ c > 0 for all h"와 같은 π-균일 하한은 정규화된 ξ_norm에서 더 쉽게 얻을 것으로 보인다. 그런데 학위논문 Table 6.1에 따르면 ξ_norm(M_norm)은 Δ⁰₂로 l.s.c.가 아니다.

### Gaps
- 저널 출판본(Elsevier)과 AAM의 정리 번호가 같은지는 확인하지 않았다(ScienceDirect 접근 시도 안 함).
- Thm 25를 "모든 UTM"으로 강화하는 것은 저자들이 명시한 미해결 문제다(§8.2 앞 문단). 이후 해결되었다는 문헌은 찾지 못했다.

---

## Q2. Leike 2016 학위논문: 계산 가능성·진리의 씨앗·게임 장, 할인 독립성, 미해결 문제

### Takeaway
6장은 TCS 2018과 같은 내용이다(번호 6.x). 7장은 반사 오라클로 진리의 씨앗 문제를 푼다. 7장에는 **오라클 없는 계산 가능 정책에 대한 불가능성 정리가 없고**, Nachbar와 Foster–Young을 어떻게 피하는지만 논의한다(§7.6). 7장 Example 7.29는 **일반(미지) 환경 클래스에서는 dogmatic prior 때문에 계산 가능 정책이 Bayes-최적이 될 수 있다**는 것을 매칭 페니로 보인다. 학위논문 결론에서 "δ와 무관한 ε"를 다루는 진술이나 미해결 문제는 찾지 못했다.

### Cited Findings
- [원문확인] 장 구성: Ch 6 Computability (§6.3 AINU/AIMU/AIXI, §6.4 Iterative, §6.7 Discussion), Ch 7 The Grain of Truth Problem (§7.6 Impossibility Results, §7.7 Discussion). 출처는 "Chapter 6 Leike and Hutter (2015b,a, 2016)"와 "Chapter 7 Leike et al. (2016b)"이다. — [arXiv:1611.08944](https://arxiv.org/abs/1611.08944)
- [원문확인] Problem 7.1 (Grain of Truth Problem; Hutter, 2009b, Q. 5j): "Find a large class of policies Π containing Bayesian agents with positive prior over Π." 앞 문장: "a Bayesian agent usually needs to be more powerful than its environment (see Section 6.3)." — [thesis Ch 7](https://arxiv.org/abs/1611.08944)
- [원문확인] Example 7.29 (Reflective Bayesians Playing Matching Pennies): π₁=(ααβ)^∞, π₂=α^∞. "we can apply Theorem 5.5 to conclude that there are (dogmatic) mixtures ξ′₁ and ξ′₂ such that π*_ξ′₁ always follows policy π₁ and π*_ξ′₂ always follows policy π₂. This does not converge to a (ε-)Nash equilibrium." 이어서 "the environment class contains environments that threaten the agent with going to hell, which is outside of the class of matching pennies environments." — [thesis §7.5](https://arxiv.org/abs/1611.08944)
- [원문확인] §7.6은 Nachbar의 네 조건(Learnability, Caution and Symmetry, Purity, Consistency)을 서술한다. M^O_refl이 Purity를 어긴다는 반례로 "1 − O(T_t, æ<t, 1/2)"를 든다. 또 Foster–Young은 "the class M^O_refl is countable … Perturbation of rewards with arbitrary real numbers is not possible"이고 "the oracle has enough influence on the exact values in the Bayesian mixture that the values of two actions in matching pennies can be made exactly equal"이라서 피한다고 쓴다. (기존 노트 03번 §3.2와 일치.) — [thesis §7.6](https://arxiv.org/abs/1611.08944)
- [원문확인] §6.7의 정규화 관련 문장: "In some cases, normalized priors have advantages. … unnormalized priors can make the entropy-seeking agent mistake the entropy gained from the probability assigned to finite strings for knowledge. From M_norm ≥ M we get that M_norm predicts just as well as M, and by Theorem 6.3 we can use M_norm without losing limit computability." — [thesis §6.7](https://arxiv.org/abs/1611.08944)
- [원문확인] §6.7은 환경을 "lower semicomputable mapping from histories to probabilities over the next percept"(7장 방식)으로 정의할 때의 차이를 지적한다: "it matters for AIXI because the mixture ξ over all of these environments is no longer lower semicomputable." **조건부가 l.s.c.인 클래스(7장, Wyeth Thm 6의 pTM 클래스)와 결합 확률이 l.s.c.인 클래스(6장)는 서로 다르다.** 프로젝트의 "l.s.c. 반측도 혼합"이 어느 쪽인지 명시해야 한다. — [thesis §6.7](https://arxiv.org/abs/1611.08944)
- [원문확인] Theorem 4.19 / Corollary 4.20 (On-Policy Value Convergence for Bayes): "For any environment μ ∈ M and any policy π, V^π_ξ(æ<t) − V^π_μ(æ<t) → 0 as t → ∞ μ^π-almost surely." 이것은 **임의의 정책**에 대해 성립하며, 할인 조건 없이(강한 병합, (a)) 성립한다. — [thesis §4.2](https://arxiv.org/abs/1611.08944)

### Inferences
- [분석] Example 7.29는 프로젝트 정식화에 대한 경고다. 사전이 "계산 가능 **상대 프로그램** 위의 혼합"(게임 구조를 아는 경우)이 아니라 일반 환경 혼합이면, 계산 가능 π를 정확히 Bayes-최적으로 만드는 사전이 존재한다. 따라서 "∀ 사전" 형태의 불가능성 정리는 **반드시 사전을 상대 프로그램 위로 제한해야 한다.**

### Gaps
- 학위논문 Ch 8 Conclusion에서 계산 가능성과 할인에 관한 미해결 문제 목록은 찾지 못했다("open" grep 결과는 OpenAI 언급뿐). 정규화 문제는 Hutter 2009 "Open problems in universal induction & intelligence"(학위논문 참고문헌)에 있을 수 있으나 읽지 않았다.

---

## Q3. 할인 독립성을 직접 다루는 결과 (일반 할인, Lattimore–Hutter)

### Takeaway
Leike–Hutter 계열에서 ε 하계가 나오는 곳(Thm 23 논증, Thm 25)은 모두 정규화 가치 덕분에 **암묵적으로 γ-독립**이다. 그러나 "δ와 무관한 ε"를 정리 진술로 명시하거나 강조한 문헌은 찾지 못했다. Lattimore–Hutter "General time consistent discounting"은 시간 일관성을 특성화하는 논문이고, 계산 가능성이나 ε-최적성의 할인 독립성과는 관련이 없다(초록 기준).

### Cited Findings
- [원문확인] 상계 쪽(Cor 22)은 γ에 의존한다: 유효 지평선 H_t(ε/2)에서 절단한다. 하계 쪽(Thm 23, 25)의 간극은 w(μ) 또는 1/9이고, 정규화 가치와 Γ_t>0만 쓴다. — [TCS 2018](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [초록/2차] Lattimore & Hutter, "General time consistent discounting", *TCS* 519 (2014) 140–154: 나이 의존 할인 함수로 일반화하고, 시간 (비)일관 할인을 완전히 특성화하며, 시간 비일관 할인에서 부분게임 완전 균형 정책이 존재함을 보이고, "nearly time-consistent discount rates lead to nearly time-consistent behaviour"라는 연속성 결과를 준다. — [ANU research portal](https://researchportalplus.anu.edu.au/en/publications/general-time-consistent-discounting/); [CORE PDF](https://core.ac.uk/download/156625935.pdf) (PDF 본문 미확인)
- [원문확인, 2차 인용] Catt 2022 학위논문: "no computable policy can be strongly asymptotically optimal in the class of all computable environments (Lattimore and Hutter (2011) show this for deterministic policies, but a simple modification extends this to stochastic policies)." 이것은 Bayes ε-최적이 아니라 **점근 최적**에 대한 계산 불가능성이다. — [Catt 2022 thesis p.95–96](https://openresearch-repository.anu.edu.au/bitstreams/54b45151-594d-4507-8428-0e91671652a3/download)
- [원문확인] Catt 학위논문 Thm 6.20(Majeed & Hutter 2021) "Any γ^{(d−1)/d}·ε-optimal policy of the binarised action environment is ε-optimal in the original environment"은 ε과 γ가 얽힌 드문 명시적 진술이다. 다만 행동 이진화에 관한 것이라 프로젝트 질문과는 무관하다. — [Catt 2022](https://openresearch-repository.anu.edu.au/bitstreams/54b45151-594d-4507-8428-0e91671652a3/download)

### Inferences
- [분석] 프로젝트의 약한 판(ε ∝ 1−δ)은 "한 단계 이탈 이득"만 쓴 결과로 보인다. Thm 23처럼 **이탈 후 영원히 보상을 주는 상대**를 사전 안에 두면, 연속 가치(continuation)가 정규화 가치 전체를 채워 δ-독립 간극 w(μ_π)를 얻는다. 남는 어려움은 π-균일성이다.

### Gaps
- Lattimore–Hutter 2014의 본문은 읽지 않았다. Lattimore 2013 학위논문(*Theory of General Reinforcement Learning*)의 계산 가능성 관련 부분도 확인하지 않았다.
- "no computable policy is ε-optimal for ε independent of discount" 형태의 명시적 정리는 찾지 못했다. 시도한 검색어는 아래 Q5 Gaps에 기록했다.

---

## Q4. 반측도 정규화(ξ_norm)와 해석이 최적성·계산 가능성에 미치는 영향

### Takeaway
- 정규화 M_norm은 조건부까지 포함해 Δ⁰₂(limit computable)이지만 l.s.c.는 아니다.
- 측도 혼합 M̄과 M̄_norm은 limit computable도 아니다.
- 표준(재귀형) 가치는 반측도의 잃어버린 질량을 보상 0으로 계산한다. Wyeth–Hutter 2025에 따르면 이것은 **Choquet 적분, 곧 신뢰집합에 대한 비관적 기대값**과 같다.
- 따라서 반측도 혼합 아래 Bayes-최적성은 "무지 = 최악"으로 평가하는 최적성이다. 이 때문에 게임의 1/2 보장 같은 측도 기반 논증을 그대로 쓸 수 없다.

### Cited Findings
- [원문확인] 학위논문 Table 6.1(TCS Table 1)의 각 행은 무조건부 / 조건부 순서다.
  - M: Σ⁰₁∖Δ⁰₁ / Δ⁰₂∖(Σ⁰₁∪Π⁰₁)
  - M_norm: Δ⁰₂∖(Σ⁰₁∪Π⁰₁) / Δ⁰₂∖(Σ⁰₁∪Π⁰₁)
  - M̄: Π⁰₂∖Δ⁰₂ / Δ⁰₃∖(Σ⁰₂∪Π⁰₂)
  - M̄_norm: Δ⁰₃∖(Σ⁰₂∪Π⁰₂) / Δ⁰₃∖(Σ⁰₂∪Π⁰₂)

  캡션: "Lower bounds on the complexity of M̄ and M̄_norm are given only for specific universal Turing machines." — [thesis p.102](https://arxiv.org/abs/1611.08944); [TCS 2018 Table 1](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] "Solomonoff's normalization M_norm (Definition 2.16) preserves the ratio M(x1)/M(x0) and is limit computable." — [thesis Ch 6 intro](https://arxiv.org/abs/1611.08944)
- [원문확인] 반복형 가치(Hutter 2005 Def 5.30)는 "conditions on surviving forever"이고, 반측도에서는 ν-기대 보상을 최대화하지 못한다(Prop 6.19 / TCS Prop 27). 반복형 ε-최적 AIXI는 Π⁰₂-hard이다(TCS Thm 31, 특정 혼합). — [TCS 2018 §5](https://openresearch-repository.anu.edu.au/items/28832ba1-2dc1-4a98-b164-b0fc7c00ad01)
- [원문확인] Wyeth & Hutter (arXiv:2512.17086)는 반측도 손실의 두 해석을 비교한다.
  - "death" 해석: "We are not aware of strong arguments that the semimeasure loss tends to coincide with a chance of death".
  - 신뢰집합(Core(ν) = {p : p(A) ≥ ν(A)}) 해석: "the credal set interpretation can have better computability properties."
  - Solomonoff 정규화에 대해: "ξ_U could perform better by redistributing the lost measure, but there does not seem to be a canonical (let alone l.s.c.) method for achieving this. The most common proposal is the Solomonoff normalization". — [arXiv:2512.17086 §5](https://arxiv.org/abs/2512.17086)
- [원문확인] Wyeth & Hutter Thm 16: u가 l.s.c.이고 연속이며 ν가 l.s.c.이면 V*_{ν,u} = max_π ∮u dν^π(Choquet)는 l.s.c.이다. 그리고 "When 0 ∈ R ⊂ R₊, V^π_{ν,u_r} = V^π_{ν,Σγ_t r_t} by Theorem 11, implying lower semicomputability". 즉 **보상이 0 이상이면 표준 가치는 Choquet(비관) 적분과 같다.** 또 "Only the weaker notion of limit computability for V^π_ν is used by [LH18] to obtain limit computable ε-approximations to AIXI, so lower semicomputability does not directly improve this result." 그리고 "probabilistic conditioning … often breaks lower semicomputability of ν^π, including for (ξAI)^π when π is computable". — [arXiv:2512.17086 §7](https://arxiv.org/abs/2512.17086)
- [원문확인] Wyeth & Hutter의 Discussion: "our alternative view of semimeasures as imprecise probabilities does not inherently justify pessimism in the face of ignorance … We might instead search for a philosophically justified normalization, following Solomonoff." 이 문제는 미해결로 명시되어 있다. — [arXiv:2512.17086 §8](https://arxiv.org/abs/2512.17086)
- [초록/2차] Sterkenburg 2018 학위논문 *Universal Prediction*(Groningen)은 Solomonoff–Levin 정의가 보편 예측 방법으로 해석될 수 없다고 주장한다. 정규화 절은 직접 읽지 못했다. — [CWI repository](https://ir.cwi.nl/pub/27326/Thesis_T_Sterkenburg); [PhilSci 14486](https://philsci-archive.pitt.edu/14486/)
- [초록/2차] Martin, Everitt & Hutter (2016), "Death and Suicide in Universal AI"는 반측도 손실을 죽음 확률로 해석한다. — [arXiv:1606.00652](https://arxiv.org/abs/1606.00652)

### Inferences
- [분석] Lean 정식화를 고를 때의 함의:
  - (a) 표준 가치 + l.s.c. 반측도 혼합 → "무지=0 보상" 비관 평가. 이때 반측도 손실 덕분에 Thm 25식 하드니스 구성이 가능하다(불가능성 증명에는 유리하다).
  - (b) Solomonoff 정규화 ξ_norm → 측도이므로 1/2 보장 같은 게임 논증을 쓸 수 있다. 다만 ξ_norm은 l.s.c.가 아니라 Δ⁰₂이다. 그리고 Cor 22("l.s.c. 측도는 계산 가능")가 ξ_norm에는 적용되지 않으므로, 측도라고 해서 ε-최적이 계산 가능하다는 결론이 자동으로 나오지는 않는다.
  - 두 정식화에서 결론이 달라질 수 있으므로 정리 진술에 어느 쪽인지 명시할 것.

### Gaps
- ξ_norm을 사전으로 쓰는 에이전트의 ε-최적 정책이 계산 가능한지 다룬 결과는 찾지 못했다.

---

## Q5. 2020–2026 최신 연구, 그리고 "프로젝트 목표가 이미 함축되었는가"

### Takeaway
2020–2026 문헌(Wyeth–Hutter–Leike–Taylor 2025, Wyeth–Hutter 2025, Meulemans et al. 2025, Catt 2022, HQC 2024 교재)은 모두 **상계와 존재(반사 오라클, limit computable)** 쪽이다. 오라클 없는 계산 가능 정책에 대해 **고정된 반측도 혼합과 δ-독립·π-균일 ε̄**를 주는 불가능성 정리는 찾지 못했다. 가장 가까운 기존 결과는 다음 두 가지다.

- (1) TCS Thm 23 논증: 모든 사전, δ-독립, 그러나 ε=w(μ_π)로 π에 의존.
- (2) TCS Thm 25: δ-독립 ε=1/9, 그러나 특정하게 구성한 혼합, 단일 에이전트 일반 환경.

**결론 [분석]: 프로젝트 목표(∀ 고정 사전 버전)는 기존 결과로 함축되지 않는다. ∃ 사전 버전은 Thm 25를 게임으로 옮기면 거의 얻을 수 있다.**

### Cited Findings
- [원문확인] Meulemans et al. 2025 (Hutter 공저)의 각주: "AIXI itself is not even limit computable. ε-optimal infinite horizon AIXI is limit computable (Leike and Hutter, 2015c)". 반사 오라클을 대체하는 "RUI(reflective universal inductor)"를 제안하며, 반사 오라클이 비정지 확률을 "arbitrarily" 재분배하는 점을 개념적 단점으로 든다. 오라클 없는 계산 가능 정책의 불가능성 정리는 grep으로 찾지 못했다. — [arXiv:2511.22226](https://arxiv.org/abs/2511.22226)
- [원문확인] Wyeth & Hutter 2025: 계산 가능성 결과는 가치함수의 l.s.c.(Thm 16)뿐이고, ε-최적 정책의 계산 불가능성 결과는 없다. — [arXiv:2512.17086](https://arxiv.org/abs/2512.17086)
- [초록/2차] Hutter, Quarel & Catt, *An Introduction to Universal Artificial Intelligence* (CRC, 2024): Ch 2 Background(계산 가능성 포함), Ch 8 Optimality of Universal Agents, Ch 10 Multi-agent Setting, Part IV Computational Aspects. 본문은 읽지 못했다. Wyeth–Hutter가 "[HQC24, Thm. 13.2.4]"(AIXItl 수렴)를 인용한다. — [Routledge](https://www.routledge.com/An-Introduction-to-Universal-Artificial-Intelligence/Hutter-Catt-Quarel/p/book/9781032607023); [Schweitzer listing](https://www.schweitzer-online.de/en/buch/Hutter/Introduction-Universal-Artificial-Intelligence/9781032607023/A68269843/)
- [원문확인] Catt 2022 학위논문은 진리의 씨앗 해법(LTF16)을 요약한다. "ε-optimal", "limit computable", "not computable"을 grep한 결과, 새 계산 가능성 하계는 없다. — [Catt 2022](https://openresearch-repository.anu.edu.au/bitstreams/54b45151-594d-4507-8428-0e91671652a3/download)

### Inferences
- [분석] 프로젝트에 권하는 증명 전략 (기존 결과 재사용):
  1. Thm 23 논증을 게임으로 옮긴다. 상대 μ_π는 "π를 따르는 동안 이기고, 이탈 후 영원히 져 준다". 이것으로 **δ-독립 ε=w(μ_π)**를 얻는다. 필요한 보조정리는 on-policy 가치 수렴(학위논문 Cor 4.20)과 사후 하한 w(μ)μ(h)/ξ(h) ≥ w(μ)(ξ(h) ≤ 1, μ 결정론적)이다.
  2. π-균일 ε̄로 가려면 w(μ_π)에 의존하지 않는 V*_ξ의 하한이 필요하다. 반측도 표준 가치에서는 이 하한이 막힐 수 있다(Q4).
  3. "∃ 사전" 버전이면 Thm 25를 옮긴다. 혼합 ξ′ = ½ν + ⅛ξ 형태이고, 트리거 이력 뒤 상대가 Σ⁰₁ 조건에 따라 "영원히 져 주기"/"정지 안 함"을 고르게 한다. 그러면 ε-최적 행동 선택이 Σ⁰₁-hard가 되므로 계산 불가능하고, 이 ε은 δ와 무관하다.
- [분석] Thm 25 증명의 사소한 부정확성 [확인 필요]: 이력 h에서 ν(h)=ξ(h)이면 ξ′(h)=(5/8)ξ(h)이다. 따라서 사후가중치는 ν:4/5, ξ:1/5인데, 증명은 ½과 ⅛을 계수로 쓴다. 사후가중치로 다시 계산해도 간극은 4/5·½ − 1/5 = 1/5 > 1/9여서 결론은 유지된다(이 조사자의 재계산). Lean 형식화에서는 사후가중치로 계산해야 한다.

### Gaps
- 직접 확인하지 못한 문헌: Hutter 2005 *UAI* 교재 본문(Thm 5.31/5.36 원문), HQC 2024 교재 본문, Lattimore 2013 학위논문, Orseau의 지식 추구 에이전트 논문의 계산 가능성 부분, Sterkenburg 학위논문의 정규화 장.
- 시도한 검색과 확인 경로:
  - 웹 검색 "Leike Hutter 'On the computability of Solomonoff induction and AIXI' TCS 2018" → ANU 저장소에서 AAM 확보
  - 웹 검색 "Wyeth Hutter value under ignorance … semimeasure"
  - 웹 검색 "Hutter Quarel Catt … computability AIXI chapter contents" → 목차만 확보
  - 웹 검색 "Lattimore Hutter 'General time consistent discounting' …" → 초록만 확보
  - 웹 검색 "Sterkenburg 'Universal Prediction' thesis 2018 Solomonoff normalization semimeasure"
  - 학위논문과 TCS 원문에서 "open problem/question/future work", "normaliz", "ε-optimal", "Γ_t > 0"을 grep
  - Meulemans et al.에서 "not computable / Nachbar / grain of truth / limit computable"을 grep
- 전용 검색은 하지 않았다: "computable policy ε-optimal independent of discount" 같은 표현의 Semantic Scholar/OpenAlex 질의(이전 세션에서 Semantic Scholar가 429를 반환함). **한 번의 실패로 "아무도 하지 않았다"고 결론 내리지 말 것.** 최종 판단 전에 위 전용 질의와 HQC 2024 Ch 8·10을 확인할 것을 권한다.
