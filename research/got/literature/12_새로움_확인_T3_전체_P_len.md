# 새로움 확인 — TARGET-017 (전체 T3, 고정 길이 사전 $P_{\rm len}$, 정책 클래스 무제한) (2026-12-05)

대상 진술: `GrainOfTruth/Games/FullLengthPrior.lean` (`t3_full_proof`, TARGET-017 승격본).
종이 증명: `research/drafts/T3/20261205-0050/synthesis.md` §1–2.

> 고정 길이 사전 $P_{\rm len}$(코드 트리 노드당 3비트, $w(n) = 2^{-3\cdot\#\text{nodes}}$, 커널 = `programOpponentKernel`)을 먼저 고정한다.
> $\forall G:\mathrm{Antagonistic2x2Game}\ \exists \bar\varepsilon_G > 0\ \forall \delta \in [0,1)\ \forall \text{계산 가능 무작위 정책 } \pi$ (지지·소멸 제한 없음):
> $\exists h, \rho$ with $\pi.\mathrm{historyMass}(h) > 0$, $G.\mathrm{evidence}\ P_{\rm len}\ h > 0$ such that
> $(1-\delta)V(\pi, h) + \bar\varepsilon_G < (1-\delta)V(\rho, h)$.

## 1. 결론

**확인한 범위에서 선점 문헌은 없다. 다만 "완전한 해결"이 아니라 명확한 경계를 가진 실질적 신결과(등급 4.5~5 하단)로 위치 짓는다.**

- TARGET-014(결정론 한정)와 TARGET-015(두 클래스 한정)에 있던 **모든 정책 클래스 제한을 완전히 제거**했다.
- 결론 자체는 LTF/Nachbar 계열에서 예상되는 대각화형 불가능성이지만, **고정된 비설계 반측도 사전 + 임의의 계산 가능 무작위 정책 + $\delta$-균일 마진**을 동시에 성립시키는 증명 기법(**제곱수 마커 $j^2$ 블록별 재생 상대 $K$ + 고정 제곱수 절단 래퍼 $Q_\square$ 이분법**)은 기존 문헌에 없는 새로운 구성이다.
- **가장 중요한 경계(과장 금지)**: 게임 클래스가 `Antagonistic2x2Game`(매칭 페니류 2×2)으로 좁고, 사전이 특정 구문 사전 $P_{\rm len}$ 하나이며, 상대 커널이 순수 프로그램에 한정되고, 실패가 단일 저확률 도달 이력에서만 보장된다. 따라서 "Nachbar Remark 7 완전 해결"이나 "Leike–Hutter §8.2 완전 해결"로 주장하지 않는다.

## 2. 문헌 대조표

| 문헌 | 가장 가까운 내용 | TARGET-017과의 차이 | 확인 상태 |
|---|---|---|---|
| **Nachbar 1997 Prop 5** (Econometrica 65(2), p.301) | 무작위 TM 전략 전체에 양의 가중치를 주는 측도 믿음에서 uniform $\varepsilon$-최적 실패 | **근시적($\delta < \bar\delta$) 한정**. 한 수 앞 예측과 근시적 손실 $w_1$만 사용. 측도 믿음 | 원문 확인 (`11`) |
| **Nachbar 1997 Remark 7** (p.302) | *"It is not known to what degree Proposition 5 extends to players who are patient ($\delta$ is high), although it does extend for some nongeneric stage games, such as Matching Pennies."* | 매칭 페니 확장에 대한 **증명 없음**, 일반 MM 게임은 열린 질문. 우리는 비대칭 2×2까지 포함한 **반측도·도달 가능 이력·$\delta$-균일** 판을 완전 증명 및 Lean 형식화 | 원문 확인 (`11`) |
| **Nachbar 2005 Thm 1(2) / Lemma 5** (출판본 Lemma 2) | MM 게임에서 모든 $\delta$에 대해 학습 가능성과 일관성 충돌. 혼합 전략은 정화(purification)로 $\varepsilon/((1-\delta)\iota)$-최적으로 옮김 | **$\varepsilon$가 $\delta$ 뒤에 정해짐**(정규화 기준 $(1-\delta)$ 비례 손실). 측도 믿음 | WP 원문 (`07`), 출판본 미확인 |
| **Norman 2022 GEB Cor 1** | MM 게임에서 완전 혼합 전략이면 최적화·학습 가능성 충돌 | **$\varepsilon$가 할인율 $\lambda$에 의존**하고 모든 이력에서의 **완전 혼합**을 요구. 측도 믿음 | 원문 확인 (`11`) |
| **Leike–Hutter TCS 2018 Thm 23** (= UAI 2015 Thm 14) | 모든 보편 기계에서 정확 최적 AIXI는 계산 불가 | $\varepsilon$-근사로 바꾸면 마진이 **$\pi$에 의존**(쌍둥이 가중치 $w_\mu$). 우리는 $\pi \cdot \delta$ 공통 마진 | 원문 확인 (`07`, `09`) |
| **Leike–Hutter TCS 2018 Thm 25 / §8.2** | 특별히 설계한 혼합 $\xi'$에서 $\varepsilon = 1/9$-최적 AIXI는 $\Sigma^0_1$-hard. **모든 보편 기계로의 확장은 §8.2 열린 문제** | Thm 25는 사전을 **정지 가젯으로 설계**함. 우리는 설계하지 않은 고정 사전 $P_{\rm len}$(단, 임의 UTM 전체는 미확장) | 원문 확인 (`09`) |
| **Leike–Hutter COLT 2015 Thm 7** | 사전을 $\pi$에 맞춰 고르면(dogmatic prior) 임의의 계산 가능 $\pi$가 최적 | 양화 순서 "$\forall P$" 판이 거짓인 이유. 우리 `synthesis.md` §1의 종료 복사본 혼합 $w_q$가 게임 반측도 판에서 같은 경계(클래스 공통 마진 거짓)를 확인 | 원문 확인 (`07`) |
| **Noguchi 2015** | 부드러운 근사 최적 반응은 모든 믿음에서 $\delta$-독립 $2|v|$-최적(가능성) | 그 전략/사전은 **계산 불가능**. 우리 증명은 $\pi$의 계산 가능성을 본질적으로 사용(상대 $K$가 $\pi$를 시뮬레이션) | WP 원문 (`07`) |
| **LTF 2016 / Wyeth et al. 2025** (`arXiv:2508.16245`) / **Meulemans et al. 2026** (`arXiv:2511.22226`) | 반사 오라클 또는 극한 계산 가능성($\Delta^0_2$)으로 Grain of Truth 가능성 성립 | 오라클 없는 계산 가능($\Delta^0_1$) 무작위 정책에 대한 고정 사전 불가능성 정리 없음 | 원문 확인 (`07`, `10`, 2026-12-05 웹 재확인) |
| **Wyeth–Hutter 2026** (`arXiv:2512.17086`) | 반측도 결손을 death/ignorance(Choquet)로 해석 | 불가능성 정리·게임·래퍼 논증 없음 | 원문 확인 (`10`) |

## 3. 새로 주장할 것과 주장하지 않을 것

**새로 주장할 것:**
1. **고정 비설계 반측도 사전 + 무작위 정책 전체 + $\delta$-균일성**: $P_{\rm len}$을 먼저 고정한 상태에서, 지지·소멸 같은 정책 클래스 제한 없이 **모든** 계산 가능 무작위 정책 $\pi$와 모든 $\delta \in [0, 1)$에 공통인 $\bar\varepsilon_G > 0$가 도달 가능 이력에서 성립한다.
2. **새 증명 기법(마커 블록 재생 + 제곱수 절단 래퍼)**:
   - Nachbar(2005)의 정화 손실 $1/(1-\delta)$과 반측도 결손(이탈 후 종료하는 hell-twin)을 동시에 우회한다.
   - 하나의 계산 가능 상대 $K$가 제곱수 라운드 $j^2$를 경계로 블록을 리셋하며, 블록 내 오프셋 $1\dots j$에서 혼합이 감지되면 지지 내 경로에 보상을 주고 최초 이탈 이후 전체 잔여 블록을 $a$-단계 최소화기로 억제한다(감지 분기).
   - 블록 내 감지가 없으면 안전 행동 이후 보상률을 $4a$ 미만으로 직접 상계하고, **제곱수 마커 라운드에서 첫 양의 보상이 나오기 직전으로 자르는 고정 단사 래퍼 $Q_\square$**가 안전 자식 일관 프로그램 전체의 $\lambda = 2^{-(3+|Q_\square|)}$ 몫을 계속 보상 코드로 옮긴다(무감지 분기).
3. **사전 성질의 정확한 경계**: 양수 가중치만으로는 클래스 공통 마진이 거짓($w_q$ 반례)이며, 고정 래퍼 가중치 비율 하한 $w(\mathrm{wrapIdx}(Q_\square, n)) \ge \lambda_P w(n)$이 핵심 충분조건임을 드러낸다.
4. **기계 검증 완결성**: Lean 4(v4.36.0) + Mathlib에서 표준 공리 3개(`propext`, `Classical.choice`, `Quot.sound`)만으로 0 `sorry` 완전 형식화(`FullLengthPrior.lean`).

**주장하지 않을 것 (= T3+로 넘길 영역):**
1. **임의의 접두 자유 UTM 사전 전체로의 확장 (LH §8.2 해결)**: 아직 $P_{\rm len}$(및 래퍼 비율 조건을 만족하는 구문 사전)에 한정.
2. **일반 MM 게임 / 일반 유한 게임으로의 확장 (Nachbar Remark 7 완전 해결)**: `Antagonistic2x2Game`은 사실상 매칭 페니류 2×2 게임에 한정.
3. **무작위 상대(혼합 커널) 포함**: `programOpponentKernel`은 순수 결정론적 부분재귀 상대만 열거.
4. **On-path / 반복 실패 또는 비자명 정량 하계**: 단일 저확률 주관적 도달 이력 존재만 보장하며, $\bar\varepsilon_G$는 $|Q_\square|$에 지수적으로 작은 존재 상수.

## 4. 남은 문헌 확인 위험

- **Nachbar 2005 Econometrica 출판본** 원문 미확인 (WP 2003과 Norman 2022 Cor 1로 교차 확인했으나 최종 투고 전 출판본 대조 필요).
- **Nachbar 1997 Remark 7**의 매칭 페니 언급을 이후 경제학 논문(예: Levine, Kalai–Lehrer 후속, Sandroni 계열)이 각주나 보조정리로 증명했을 가능성을 Google Scholar 피인용 전수 추적으로 닫지는 않았다. 단, 설령 측도 믿음 + 매칭 페니 판이 존재하더라도 **반측도 결손 + 고정 구문 사전 + 비대칭 2×2 + Lean 형식화**의 조합은 선점되지 않는다.
