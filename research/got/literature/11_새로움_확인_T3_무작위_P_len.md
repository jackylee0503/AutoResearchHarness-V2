# 새로움 확인 — TARGET-015 (무작위 정책 두 클래스, 고정 길이 사전 P_len) (2026-12-04)

대상 진술: `GrainOfTruth/Target.lean` (TARGET-015). 종이 증명은 `research/drafts/T3/20261204-1632/synthesis.md` §1–2에 있다.

> P_len을 먼저 고정한다. ∀G ∃ε̄>0 ∀δ∈[0,1) ∀ 계산 가능 π (무작위 허용)에 대해, π가 다음 둘 중 하나를 만족하면 도달 가능 이력 h와 비교 정책 ρ가 있어 (1−δ)V(π,h) + ε̄ < (1−δ)V(ρ,h)이다.
> - **부트리 전 지지**: 어떤 도달 가능 h₀ 아래 모든 연장에서 두 행동이 모두 양의 확률을 갖는다.
> - **반격 경로 소멸**: 지지되는 모든 반격 경로에서 소수 행동 확률이 0으로 간다.
>
> ε̄ = min{g²/8, λg/4}이다. λ = 2^{−(3+|Q|)}는 T3a의 래퍼 상수다.
> 결정론 정책은 소멸 조건을 자명하게 만족하므로 **TARGET-014를 특수한 경우로 포함한다.**

## 1. 결론

**확인한 범위에서 선점 문헌은 없다. 등급 4로 잠근다.** 등급은 T3a와 같지만 범위가 넓다.
- 무작위 정책을 처음 다룬다. 정화(purification) 손실 1/(1−δ)도, 혼합 확률 하한 ν에 대한 의존도 없다.
- 가장 가까운 선행 결과는 **Nachbar 1997 Prop 5**와 **Remark 7**이다. Prop 5는 무작위 튜링 기계를 다루지만 δ가 작을 때만 성립한다. Remark 7은 인내심 있는 플레이어로의 확장을 "not known"으로 남겼다. 이번 진술은 그 질문에 **두 정책 클래스에 대해, 고정 반측도 사전에서** 답한다.
- 전체 T3(임의의 계산 가능 무작위 정책)는 여전히 열려 있다. 그러므로 "Remark 7 해결"이나 "LH §8.2 해결"이라고 주장하지 않는다.

## 2. 확인한 문헌과 판정

| 문헌 | 가장 가까운 내용 | 우리 진술과의 차이 | 출처 상태 |
|---|---|---|---|
| Nachbar 1997 Prop 5 (p.301) | 무작위 TM 전략 전체(유리수 동전)에 가중치를 주는 모든 믿음에서 uniform ε-최적 실패 | **δ < δ̄(근시적)에서만** 성립. 증명(p.307)은 한 수 앞 예측과 근시적 손실 w₁만 쓴다. 측도 믿음 | **이번에 원문 확인** (JSTOR 스캔, Levine 아카이브) |
| Nachbar 1997 Remark 7 (p.302) | "It is not known to what degree Proposition 5 extends to players who are patient (δ is high), although it does extend for some nongeneric stage games, such as Matching Pennies." | 매칭 페니 확장은 증명 없음. 일반 MM 게임은 열린 질문 | **이번에 원문 확인** |
| Nachbar 1997 Remark 3·8 | 순수 전략을 작게 떤(tremble) 판으로의 확장 | 떨림 크기 q̄가 충분히 작아야 함. 우리 소멸 분기는 q̄ 상한 없이 극한 0만 요구 | 원문 확인 |
| Nachbar 2005 Thm 1(2) / Lemma 2 (WP Lemma 5) | MM이면 모든 δ에서 학습 가능성과 일관성이 충돌. 혼합 전략은 지지 안의 순수 전략으로 옮겨 ε/((1−δ)ι)-최적 | **ε가 δ 뒤에 정해진다.** 정규화하면 (1−δ)ι(m₁−M₁) 크기. 측도 믿음 | WP 원문(07). 출판본 미확인 |
| Norman 2022 GEB, Cor 1 (p.11) | MM, "for any λ … there is an ε > 0": ε-최적 전략이 완전 혼합이면 최적화 학습 가능성 실패 | ε가 λ에 의존. 완전 혼합(모든 이력) 요구. 측도 믿음 | **이번에 원문 확인** (프리프린트 전문) |
| Norman 2022, Prop 1 | MM*이고 λ < λ̄일 때만 고정 ε | 작은 할인율 한정 | 원문 확인 |
| Noguchi 2015 | 부드러운 근사 최적 반응은 모든 믿음에서 δ-독립 2\|v\|-최적이다(가능성 결과) | 그 "smart prior"는 계산 불가능하다. **우리 증명은 π의 계산 가능성을 본질적으로 쓴다**(K가 π를 시뮬레이션함). 그래서 모순이 없다. synthesis §2 단계 4가 계산 가능성 없이는 거짓임을 보인다 | WP(07). Norman 각주 8이 같은 해석 |
| Foster–Young 2001 | 정확 순차 합리성, 연속 보수 섭동 | ε>0 근사 최적에는 해당 없음 | 원문(07) |
| LH TCS 2018 Thm 23/25, Wyeth–Hutter 2026, Meulemans 외 2026 | (10 참조) | 무작위 정책·고정 사전·δ-독립의 조합 없음 | 10에서 확인 |

이번 웹 검색(2026-12-04)에서 쓴 질의는 다음 셋이다. 어느 질의에서도 Remark 7을 해결했거나 혼합 전략에서 정화 손실을 없앤 2005–2026년 논문은 나오지 않았다.
- "Nachbar 1997 … mixed strategies Turing machine proposition"
- "Nachbar inconsistency fully mixed … patient … discount factor independent epsilon"
- "Remark 7 / purification … Beliefs in Repeated Games … 2020–2025"

## 3. 예상 반론과 답

**반론 A. "완전 혼합 정책이면 Nachbar Prop 5의 증명에 Blackwell–Dubins 강한 병합만 붙이면 인내심 판이 나온다. 그러니 전 지지 분기는 민속(folklore)이다."**

사실 관계는 반론이 맞다. 측도 믿음과 완전 혼합 정책이면 그 경로는 성립할 가능성이 높다. 핵심은 이렇다.
- 상대 K가 π의 혼합을 추정해 매 라운드 최대 이득 반격을 한다. 그러면 라운드마다 w₁ 차이가 나므로 정규화 손실은 δ와 무관하다.
- 비교 정책 ρ가 밟는 이력도 π의 지지 안에 있다. 그래서 강한 병합이 ρ의 가치까지 통제한다.

그러나 이 논증을 진술한 문헌은 찾지 못했다. Nachbar 자신도 1997 Remark 7에서 열린 질문으로 남겼고, 2005 Thm 1(2)와 Norman Cor 1은 δ-의존 ε에 머물렀다. 우리 진술이 더하는 것은 셋이다.
- (i) **반측도 고정 사전**이다. 이탈 뒤 종료하는 hell-twin이 있어 Blackwell–Dubins의 절대연속 전제를 그대로 쓸 수 없다. 우리는 그 대신 K-일관 부트리 위 증거의 하한 e*를 쓴다. 이 논증은 "거의 확실히"가 아니라 **명시적 도달 가능 이력**을 준다.
- (ii) **부트리 전 지지**만 요구한다. Norman의 "모든 이력에서 완전 혼합"보다 약한 조건이다.
- (iii) **소멸 분기**가 있다. 측도 논증으로는 다룰 수 없는, 거의 결정론적인 정책들이다. 이 분기는 T3a의 래퍼 논증과 최초 이탈의 유한 창으로 처리한다.

두 분기의 합집합은 결정론 정책 전체와 전 지지 정책 전체를 덮는다. 논문에서는 반론 A를 먼저 인정하고 (i)–(iii)을 기여로 적는다.

**반론 B. "Noguchi의 부드러운 최적 반응은 전 지지인데 δ-독립 2|v|-최적이다. 반례 아닌가."**

아니다. 그 전략은 계산 가능한 사전의 사후 최적 반응이 아니다. 계산 가능성을 빼면 진술이 거짓이 된다는 것도 synthesis §2 단계 4에 있다. 그 예는 확률 c·2^{−(|h|+1)}로 섞는 Bayes 최적 선택자다. 이 점을 진술 설명에 명시한다.

**반론 C. "클래스 제한이 인위적이다."**

일부 맞다. 남은 빈틈은 반격 경로에서는 섞고, 다른 곳에서는 순수해지거나 지지를 잃는 정책이다. 분모를 제한하는 등 더 자연스러워 보이는 제한은 전체 T3와 동치라서 중간 단계가 되지 못한다(synthesis §2 끝). 이 사실을 함께 적어, 이 두 클래스가 자연스러운 중간 단계임을 보인다.

## 4. 새로 주장할 것과 주장하지 않을 것

**새로 주장할 것 (등급 4):**
- 고정 반측도 구문 사전 P_len에서 성립한다. 계산 가능한 무작위 정책 중 **부트리 전 지지** 또는 **반격 경로 소멸**인 것 전부에 대해, 정책·할인율·혼합 크기와 무관한 명시적 마진 min{g²/8, λg/4}가 도달 가능 이력에서 생긴다.
- Nachbar 1997 Remark 7이 열어 둔 인내심 판에 대한 **부분 답**이다. 두 클래스에서, 반측도 판으로 답한다.
- TARGET-014(결정론 T3a)를 특수한 경우로 포함한다.

**주장하지 않을 것:**
- 전체 T3, 즉 임의의 계산 가능 무작위 정책. 미정이다(synthesis §3 경로 1·2).
- Remark 7의 완전한 해결. 우리 클래스는 무작위 TM 전략 전체가 아니다.
- 측도 믿음 판의 새로움. 반론 A 때문에 주장하지 않는다.
- 모든 보편 기계로의 일반화. 10의 확장 메모와 같은 상태다.

## 5. 남은 위험

- **Nachbar 2005 출판본은 여전히 읽지 못했다.** Thm 1(2)의 혼합 전략 문구가 WP와 다를 수 있다. 다만 δ-의존이라는 점은 Norman Cor 1이 독립적으로 확인한다.
- **Noguchi 2015 출판본 Thm 3**은 07의 WP 확인에 의존한다.
- **Google Scholar 피인용 추적을 하지 않았다.** Nachbar 1997과 2005의 피인용 중 Remark 7을 다룬 논문을 찾지 못했을 가능성이 남는다.
- **전 지지 분기 증명은 종이에서 레드팀 한 번만 거쳤다.** A가 썼고 A의 심사본이 지지했다. B는 혼합 후회 문제를 남겼고, synthesis가 A의 유한 트리 비교로 메웠다. 스프린트가 이 분기에서 막히면 그 막힌 지점이 곧 진술의 위험 신호다.

## 출처

- Nachbar, Prediction, Optimization, and Learning in Repeated Games, Econometrica 65(2), 1997: http://www.dklevine.com/archive/refs4576.pdf (Prop 5 p.301, Remark 7 p.302, Prop 5 증명 p.306–308)
- Norman, The Possibility of Bayesian Learning in Repeated Games (프리프린트 2022-09, GEB 136): https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf (Prop 1 p.10, Cor 1 p.11, Lemma 2 p.17)
- Nachbar, Beliefs in Repeated Games (WP 2003): https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf
- Noguchi 2015 WP: https://www.cirje.e.u-tokyo.ac.jp/research/workshops/micro/documents/micro0515.pdf
- Foster & Young, PNAS 2001: https://pmc.ncbi.nlm.nih.gov/articles/PMC60142
- 이전 확인: `07_선행연구_재검토_2026-12-03.md`, `10_새로움_확인_T3a_P_len.md`
