# 새로움 확인 — TARGET-014 (T3a, 고정 길이 사전 P_len) (2026-12-04)

대상 진술: `GrainOfTruth/Target.lean` (TARGET-014). 종이 증명은 `research/drafts/T3/20261204-1007/synthesis.md`.

> 고정 사전 P_len (코드 트리 노드당 3비트, w = 2^{−3·#nodes}, 커널 = `programOpponentKernel`) 아래,
> ∀G ∃ε̄>0 ∀δ∈[0,1) ∀ 계산 가능 **결정론** π ∃ 도달 가능(π-질량·증거 양수) h, ρ:
> (1−δ)V(π,h) + ε̄ < (1−δ)V(ρ,h). ε̄ = 2^{−K}·gap/4, K = 래퍼 길이.

## 1. 결론

**확인한 범위에서 선점 문헌은 없다. 등급 4로 잠근다.** 다만 재료는 모두 알려져 있다. 새로운 것은 그 재료들을 조합하는 한 단계뿐이다. 논문에서는 아래 §3의 구분을 지켜야 한다.

## 2. 확인한 문헌과 판정

| 문헌 | 가장 가까운 내용 | 우리 진술과의 차이 | 출처 상태 |
|---|---|---|---|
| Leike–Hutter TCS 2018 Thm 23 (= UAI 2015 Thm 14, thesis 6.15) | 모든 보편 기계에서 정확 최적 AIXI는 계산 불가. 마진은 w_μ | 마진이 **π에 의존**(쌍둥이 가중치). 단일 에이전트. 우리 것은 π·δ 공통 마진 | 원문 (07, 09) |
| 같은 논문 Thm 25 / §8.2 | 특정 기계에서 ε=1/9, 모든 기계로의 강화는 **열린 문제로 명시** | 우리는 특정(그러나 설계하지 않은) 사전 하나, 결정론 정책 한정, 게임판 | 원문 (09) |
| Hutter–Quarel–Catt 2024 교재 Thm 13.1.8 | Thm 25 인용, 새 증명 없음 | — | 원문 (09) |
| Nachbar 2005 Lemma 3(2) | 순수 전략, 정규화 ε̄ = m₁−M₁, π·δ 공통 | **측도 믿음** 전용. 반측도 결손(이탈 후 종료하는 hell-twin)을 다루지 않음 | WP 원문 (07). 출판본은 미확인 |
| LH COLT 2015 Thm 7 (Bad priors) | π에 맞춘 dogmatic 사전이면 π가 최적 | "∀ 사전" 판이 거짓인 이유. 우리는 사전을 먼저 고정 | 원문 (07) |
| Wyeth–Hutter, *Value Under Ignorance in UAI* (arXiv:2512.17086 v2, 2026-03) | 반측도 결손을 death/ignorance(Choquet)로 해석, 가치함수의 l.s.c. | 하계·불가능성 결과 **없음**, §8.2 언급 없음, 게임·grain of truth 없음, 래퍼 논증 없음 | **이번에 원문 확인** (HTML 전문) |
| Meulemans 외, *Embedded Universal Predictive Intelligence* (arXiv:2511.22226 v3, 2026-08) | 다중 에이전트 AIXI, 오라클(반사·RUI)로 grain of truth 해결 | 오라클 없는 계산 가능 에이전트 불가능성 정리 **없음**. Nachbar는 동기로만 인용. §8.2 언급 없음 | **이번에 원문 확인** (HTML §1–5.1 정독, §5.2 이후·부록은 미정독) |
| Wyeth 외 2025 (arXiv:2508.16245) | 반사 오라클 + limit-computable grain | 오라클 틀 | 원문 (07) |

이번 웹 검색(2026-12-04)에서 쓴 질의는 다음 세 가지다. 어느 질의에서도 2018–2026년 사이에 §8.2를 해결했거나 "고정 사전·정책 공통 마진" 불가능성을 주장한 논문은 나오지 않았다.
- "ε-optimal AIXI … every universal Turing machine"
- "grain of truth computable … semimeasure … fixed prior"
- "Nachbar … semimeasure / Solomonoff"

## 3. 새로 주장할 것과 주장하지 않을 것

**새로 주장할 것 (등급 4):**
- 종료(반측도 결손)를 허용하는 동시 이동 게임에서 성립하는 결과다. 사전은 게임보다 먼저 고정한, 설계하지 않은 구문 사전이다. 결정론 계산 가능 정책 전체에 대해 **정책과 할인율에 공통인** 마진이 도달 가능 이력에서 성립한다.
- 핵심 단계는 **상수 오버헤드 단사 래퍼로 영구 일관 질량 전체의 일정 몫을 "이탈 후 계속 보상" 코드로 옮기는 것**이다. 이 단계가 Nachbar의 측도 논증("최선 반응은 평균 m₁ 이상")을 반측도에서 대신한다. LH Thm 23의 π-의존 마진을 π-공통으로 바꾸는 것도 이 단계다.

**주장하지 않을 것:**
- LH §8.2 해결이라고 주장하지 않는다. 결정론 정책 한정이고, 보편 기계가 아니며, 동시 이동 게임에서만 다룬다. 일반 시간순 환경은 다루지 않는다.
- "모든 사전"에 대해서도 주장하지 않는다. 클래스 전체에 공통인 마진은 거짓이다(1007 synthesis §4의 종료 복사본 혼합 w_q). 이것은 COLT 2015 dogmatic 사전과 같은 계열의 반례다.
- 무작위 정책(T3)도 주장하지 않는다. 미정이고, 레드팀이 η-탐색 정책으로 결정론 가치 상계가 옮겨지지 않음을 보였다.

**확장 메모 (주장 전 검증 필요).** 접두 자유 보편 기계 U라면 고정 접두부 q로 U(qp) = wrap(U(p))를 구현할 수 있다. 그러면 같은 래퍼 논증이 **동시 이동 게임의 모든 보편 기계 사전**으로 옮겨질 수 있다. 성립한다면 "게임판 §8.2의 결정론 정책 판"이 되어 등급이 오른다. 종이로 따로 확인해야 한다.

## 4. 남은 위험

- **Nachbar 2005 출판본은 여전히 읽지 못했다.** Lemma 3(2)의 문구가 WP와 다를 가능성은 우리 주장에 영향이 작다. 측도 믿음이라는 점은 바뀌지 않기 때문이다.
- **Meulemans 외 §5.2–5.4와 부록은 정독하지 않았다.** 이 부분은 오라클 기반 구성이어서 위험이 낮다.
- **심사자는 "LH Thm 23 + Nachbar 균일성 + 표준 불변성 논증의 조합"으로 볼 수 있다.** 이에 대한 방어는 클래스 공통 마진 반례다. 이 반례가 사전별 구문 성질(래퍼 비율 c_P > 0)이 본질적으로 필요함을 보여 준다. 이 반례를 논문에 함께 실어야 한다.
- **인용 추적을 Google Scholar·DBLP로 하지 않았다.** OpenAlex 945편 조사(07)와 이번 웹 검색이 전부다.

## 출처

- Leike & Hutter, On the Computability of Solomonoff Induction and AIXI (TCS 2018): http://www.hutter1.net/publ/aixicplexx.pdf
- Leike & Hutter, On the Computability of AIXI (UAI 2015): https://arxiv.org/abs/1510.05572
- Leike & Hutter, Bad Universal Priors and Notions of Optimality (COLT 2015): https://proceedings.mlr.press/v40/Leike15.pdf
- Leike, Nonparametric General Reinforcement Learning (thesis 2016): https://arxiv.org/pdf/1611.08944
- Wyeth & Hutter, Value Under Ignorance in Universal Artificial Intelligence: https://arxiv.org/abs/2512.17086
- Meulemans et al., Embedded Universal Predictive Intelligence: https://arxiv.org/abs/2511.22226
- Wyeth et al., Limit-Computable Grains of Truth: https://arxiv.org/abs/2508.16245
- Nachbar, Beliefs in Repeated Games (WP 2003): https://www.iser.osaka-u.ac.jp/static/resources/docs/dp/2003/DP0597.pdf
