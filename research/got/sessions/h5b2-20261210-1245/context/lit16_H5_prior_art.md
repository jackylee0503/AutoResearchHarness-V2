# 16. H5 (Purity / BR-닫힘) 선점 확인 — 2026-12-10

목적: [H5 완료 기준](../H5_COMPLETION_CRITERIA_DRAFT.md)을 잠그기 전에 선점 문헌을 확인한다 (PLAN §6.3).

## 확인 수준과 출처

| 문헌 | 이번에 확인한 것 | 수준 |
|---|---|---|
| Wyeth, Hutter, Leike, Taylor 2025, arXiv:2508.16245 §8 | §8 전문 (pdftotext, 21–22쪽) | **[원문확인]** |
| Leike, Taylor, Fallenstein 2016, arXiv:1609.05058 | Def 2, 18, 19, §2.2 완성 절차, Prop 20, Thm 22, Cor 24 (ar5iv HTML) | **[원문확인]** (ar5iv 변환본, PDF 대조 안 함) |
| Nachbar 1997/2005 | 기존 정리 [01](01_문헌별_정리.md) §2–3 | 기존 수준 그대로 |
| 웹 검색 2회 (extended) | 2025–2026 신규 선점 | 못 찾음 (검색 한 번으로 선점 없음을 결론 내리지 않음) |

## 결과 1 — H5의 헤드라인은 선점돼 있다

Wyeth 외 2025 §8 원문을 요약하면 다음과 같다(직접 인용은 짧게만).
- Nachbar의 네 조건을 열거한다: Learnability, Caution and Symmetry, Purity, Consistency.
- "consistency is our target." 즉 Consistency는 자기들 결과(BR-닫힘)로 달성한다.
- "Learnability is immediately satisfied … if we have a dominant prior."
- "caution and symmetry are also satisfied since this set is closed under any computable modifications to policies."
- "our class … avoids this impossibility result because it violates the purity condition." 근거는 대각 정책 `1 − flip(O₁(T_t, æ_{<t}, 1/2))`이다.

**결론.** "반사 오라클 클래스가 Nachbar 조건 중 Purity *만* 어긴다"는 주장은 이미 출판됐다. 증명은 한 문단 수준의 비형식 논증이다. Nachbar Thm 1(Learnability ∧ CS ∧ Purity ⇒ ¬Consistency)이 "Purity ⊥ BR-닫힘"의 원형이다. 따라서 H5-B1을 "임의 메커니즘은 Purity를 깨야 한다"는 새 결과로 주장할 수 없다. **PRIOR.md §5 새로움 주장 금지 목록에 추가할 것.**

## 결과 2 — 남는 새로움 (우리 가정 체계에서)

Wyeth §8의 "CS 만족"은 정책 클래스가 수정에 대해 닫혀 있다는 뜻이다. 우리 가정은 이것과 다르고 더 강한 부분이 있다.
- **SelfDom (사전 쪽):** 혼합 P 안에서 `kernel(emb i) = wrapKernel f (kernel i)`가 **정확히 같은 커널**로 성립하고, 무게 비가 **균일 상수**여야 한다. 클래스가 닫혀 있다는 것보다 강하다.
- **균일 최적성:** 도달 가능한 모든 이력, 정규화 가치, δ와 무관한 ε.
- **게임 클래스:** 매칭 페니만이 아니라 모든 `RewardableZeroCounterGame m n`.

이 차이 때문에 H5-B2는 Wyeth §8의 재진술이 아니다. 우리 가정에서도 Purity(정확히는 결정론적 추정 가능성)만 깨지는지는 **열린 기술적 질문**이다. 특히 아래 위험 1 때문이다.

## 결과 3 — LTF 정의에서 확인된 사실과 위험

**확인된 사실 (B2에 유리).**
- **LTF Def 19:** ν-최적 정책은 "for all histories æ_{<t}"에서 최적값을 달성한다. 즉 이력별 최적성이고, 확률 0인 이력도 포함한다. 그러므로 Cor 24(Bayes-최적 π*_ξ̄는 반사 오라클로 계산 가능)는 우리의 BR-닫힘(도달 가능 이력에서의 정확 최적)을 **함축할 가능성이 높다.** Q3 걱정(점근적 Nash)은 해당되지 않는다. 남은 확인 사항은 정규화 가치와 우리 게임 래퍼로 옮기는 것이다.
- **Wyeth §6 요약(미검증):** "Players even act optimally on the histories that they play with probability zero."

**위험 1 — 래퍼와 완성의 교환 (SelfDom).**
- LTF §2.2의 완성 λ̄^O_T는 같은 (T, x)에 대한 질의 O(T, x, p)를 이진 탐색해서 정의된다.
- T′ = "f를 적용한 뒤 T 실행"일 때, 질의 (T′, x, p)와 (T, f(x), p)는 **서로 다른 질의**다. 반사 조건(Def 2)은 동률 영역과 비정지 질량 영역에서 답을 제약하지 않는다. 그래서 `λ̄^O_{T′}(·|x) = λ̄^O_T(·|f(x))`가 보장되지 않는다.
- LTF에는 "Turing machines who run other Turing machines will be completed in the same way"라는 **비형식 문장만** 있고, 정리는 없다.
- 이것이 깨지면 ξ^O에서 우리 SelfDom(정확한 커널 등식)이 실패할 수 있다. 그 경우 "우리 가정 체계에서의 파단점"은 Purity만이 아니다.
- 대응 후보: (a) 오라클 존재 정리(FTC Thm 2.3(ii))로 래퍼 질의 집합 위에서 일관된 오라클을 고르기, (b) 사전 인덱스를 (T, 래퍼 목록)으로 두고 커널을 "완성 후 래핑"으로 정의하기(Batch 2 `evalKernel` 방식). (b)가 유망하지만, 이렇게 만든 ξ^O에 대해 BR-닫힘(Cor 24)이 여전히 성립하는지 다시 확인해야 한다.

**위험 2 — "결정론적 반사 오라클 계산 가능" 클래스의 정의.**
- LTF에는 반사 오라클 계산 가능 *정책*의 정식 정의가 없다(Def 5는 반측도에 대해서만).
- Wyeth의 대각 논증은 "deterministic T_t"를 쓰는데, 오라클 답이 무작위이면 T_t가 오라클을 질의하는 순간 결정론성이 깨질 수 있다.
- 따라서 B2에서 𝒞_O(결정론적 O-계산 가능 함수 클래스)를 정확히 정의해야 한다. 후보는 "모든 질의가 비동률 영역에만 떨어지는 오라클 기계"다. 이 클래스가 C1–C5를 만족하는지도 따로 확인해야 한다.

## 결과 4 — 가정 정정: Purity가 아니라 "결정론적 추정 가능성"

우리 증명(Task1b2, 3A)이 쓰는 정책 쪽 가정은 Purity 자체가 아니다. **결정론적 𝒞-추정 가능성** `DetEst_𝒞(π)`, 즉 `∃ approx ∈ 𝒞, |approx(u,a,k) − π(u)(a)| ≤ 2^{-k}`이다. Purity는 그 귀결이다(`exists_pure_selector`). `exists_computable_stage_tools`는 선택기만이 아니라 근사 확률(`pHat`)을 쓴다. 따라서 H5-A의 가정은 DetEst여야 한다. Purity만 가정하는 판은 Nachbar형 증거 구조(CS)가 따로 필요해서 다른 정리가 된다.

반사 정책은 O-추정 가능하지만(PLAN §4) 추정기가 무작위다. 그래서 정확한 파단점은 **추정기의 결정론성**이다. Wyeth의 대각 논증은 ¬Purity를 보이고, DetEst ⇒ Purity이므로 ¬DetEst도 따라 나온다. 결론은 같다.

## 출처
- [Wyeth et al. 2025, arXiv:2508.16245](https://arxiv.org/pdf/2508.16245) §8 (pp. 21–22)
- [Leike, Taylor, Fallenstein 2016, arXiv:1609.05058 (ar5iv)](https://ar5iv.labs.arxiv.org/html/1609.05058)
- [Norman, The Possibility of Bayesian Learning in Repeated Games](https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf) (검색 결과, 미독)
- [Meulemans et al., Embedded Universal Predictive Intelligence, arXiv:2511.22226](https://arxiv.org/pdf/2511.22226) (기존 13번, 미독)
