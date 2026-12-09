<!-- synthesis · gemini · 2026-12-09 01:32 -->

# 과제 4 종합 보고서: 정리 4의 반사 오라클 상대화 진단

*(종이 세션: 저장소의 어떤 파일도 생성하거나 수정하지 않았음. 모든 주장에 `[verified: ...]` 또는 `[inference]`를 명시함.)*

---

## 0. 결론 표

두 개정안(`A (revised)`와 `B (revised)`)을 [FiniteGames.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean), [Computability.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean), [reflective_oracles_recent.md](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/research/literature/logs/2026-12-03/reflective_oracles_recent.md), [01_문헌별_정리.md](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/research/literature/01_%EB%AC%B8%ED%97%8C%EB%B3%84_%EC%A0%95%EB%A6%AC.md)와 대조한 종합 판정이다.

| 항목 | $O$로 상대화 시 판정 | A/B 일치 여부 | 근거 요약 |
|---|---|---|---|
| **정의 1 (`Policy.Computable`)** | **단일값 결정론은 깨짐 / 확률 1 $O$-추정 가능성은 생존** | **일치** | `[verified: Computability.lean#L45-L51]` Lean의 정의 1은 단일 전(total)·결정론 근사 함수 `approx`를 요구한다. `[verified: reflective_oracles_recent.md L98; 01_문헌별_정리.md §9 L229]` + `[inference]` 완성된(a.s.-정지) $O$-기계 위에서는 이진 탐색으로 확률 1 오차 $2^{-k}$ 근사($O$-estimability)가 가능하지만, 동률 무작위화 때문에 단일값 결정론 `approx`를 강제하면 `exists_pure_selector`로 순수 $O$-선택자가 나와 Wyeth §8 대각 정책과 모순된다. |
| **$K$의 시뮬레이션 (`exists_pure_selector`, `blockReplay`, `marker_tree_evidence_floor`)** | **깨짐 (최초 파단점)** | **일치** | `[verified: FiniteGames.lean#L899-L1358; 01_문헌별_정리.md §9 L229]` + `[inference]` $\mathcal{P}^O_{\rm refl}$이 Purity를 위반해 결정론적 `select`가 존재하지 않는다(A: Wyeth §8 대각 반례; B: $\delta=1/16$ 지배 동시 매칭 페니 사전에서 베이즈 최적 $\pi^*_\xi$ 자체가 `select` 불가). 확률적 $K^O$로 대체하면 `historyMass ∈ {0,1}`과 `MarkerTree` 양수 바닥 $c > 0$ 보장(마커 1스텝 안전 자식 비율 $1/2 \not> 1-a$)이 무너진다. |
| **감지 (`detect`, `cert`, `bestAct`, `detected_mixture_loss`)** | **단일 이력 추정은 생존 / 결정론 `bestAct` 및 재평가 재생은 깨짐** | **일치** | `[verified: FiniteGames.lean#L899-L1070, L2218-L2778]` + `[inference]` 고정 이력 $w$에서 `detect`/`base`/`cert` 근사는 확률 1로 가능하나, 균일·결정론적 `bestAct` 추출이 `select`와 같은 장애물에 걸리고, 확률적 구현 시 `blockReplay`가 `u.take i`마다 `detect`와 `bestAct`를 재실행할 때 과거 판정이 뒤집혀 `detected_block_rules`·`detected_mixture_loss`의 일관성 전제가 깨진다. |
| **래퍼 (`Def 2(ii)`, `prefixCompile`, `utm_wrapped_marker_value_lower`)** | **원시 `Def 2(ii)`는 깨짐 / 전처리 닫힘·자기지배 래퍼 가치 하계는 생존** | **부분 불일치 (A 우위)** | `[verified: FiniteGames.lean#L67-L71, L1794-L1880; reflective_oracles_recent.md L120]` + `[inference]` 양쪽 모두 (i) 비정지 원시 프로그램의 코드 의존적 $O$-완성 때문에 문자 그대로의 원시 `Def 2(ii)`가 깨지고, (ii) 완성 정책의 전처리 닫힘($\nu \circ f \in \mathcal{P}^O_{\rm refl}$)은 살아남는 데 일치한다. 다만 B가 일반 l.s.c. $w$·Wyeth Thm 20에 균일 비율이 없어 래퍼가 깨진다고 본 것과 달리, A(`ATTACK_ON_A` Obj. 1 수용)는 전 지지/지배 완성 동시 사전 $P$에서 단일 절단 커널 $Q = P \circ \texttt{finiteMarkerCut}$의 자기지배 상수 $\lambda = c_Q > 0$만으로 $W_P^{r^*}(h) \ge \lambda \mu z^2$가 살아남음을 보인다(단 Lean 증명은 확률 커널용 재작성 필요). |
| **보편성 (`Def 2(i)`)** | **전 지지/지배 명시 시 생존 (LTF Cor 24 단독으로는 미보장)** | **일치** | `[verified: 01_문헌별_정리.md §8 L192-L193, §9 L223]` + `[inference]` LTF16 Cor 24의 임의 l.s.c. 가중치 $w$는 전 지지를 자동 강제하지 않으나, 전 지지 정규 가중치(예: $w_i=2^{-i-1}$)나 LTF Prop 20·Wyeth Thm 20 지배 정책 $\zeta$를 쓰면 존재하는 모든 $O$-계산 가능 동시 상대를 포함한다(단 없는 순수 선택자 구성을 공급하지는 못한다). |
| **종료=0 / 증거 (`termination = 0`, `evidence`)** | **종료=0 의미론은 소멸(제거) / 증거·전이 부등식은 생존(무해)** | **표기만 다름 (수학적 일치)** | `[verified: FiniteGames.lean#L361-L430, L1359-L1597; reflective_oracles_recent.md L30]` + `[inference]` $O$-완성은 결손 질량을 배분해 `termination = 0`과 정지형 hell-twin을 제거한다. 그러나 `finite_evidence_step`, `finite_replay_transfer` 및 래퍼 하계는 측도 사전에서도 그대로 작동하므로, 측도 완성이 정리 4의 증명을 깨뜨리는 원인은 아니다(B는 §0 표에서 이를 여전히 `BREAKS`로 분류해 A가 수용한 `ATTACK_ON_A` Obj. 2의 정정과 표기 충돌). |
| **`(G1)` (`counter_zero`)** | **생존** | **일치** | `[verified: FiniteGames.lean#L115, L1882-L2214]` + `[inference]` 게임 $G$의 구조적 속성으로 유지되며, 측도 위에서도 마커 보수 0, 낮은 안전 연속 가치 $F_s$, 소할인 분기 반증을 그대로 지배한다(단 `termination = 0` 비대칭이 사라져 측도에서는 보수 평행이동 불변성이 회복된다). |
| **최적성 개념** | **생존 (LTF 정리가 직접 대립·배제)** | **일치** | `[verified: reflective_oracles_recent.md L34, L41, L44-L46, L98]` + `[inference]` LTF16 Def 19·Thm 22·Cor 24 및 Wyeth25 Thm 18의 $\pi^*_\xi$는 모든 $\xi(h) > 0$ 이력(주관적 도달 가능 이력 포함)에서 후회 0인 정확 베이즈 최적이므로, 정리 4의 도달 가능 이력 균일 $\varepsilon$-최적성 기준과 정면 충돌한다(Thompson sampling Thm 28/Cor 29는 실현 경로 위 확률 수렴이라 별도 개념). |
| **할인** | **생존 ($0 < \delta < 1$ 계산 가능 기하 할인)** | **일치** | `[verified: reflective_oracles_recent.md L31, L97]` + `[inference]` 계산 가능한 $\delta \in (0, 1)$의 기하 할인 $\gamma_t = \delta^{t-1}$ ($\Gamma_t = \delta^{t-1}/(1-\delta) > 0$)은 LTF Assumption 17 및 Wyeth §6에 포함되며 정규화 가치가 일치한다($\delta=0$은 $\Gamma_{t\ge 2}=0$이라 LTF 가정 밖이고, $\gamma_t = 1/[t(t+1)]$ 같은 일반 합산 할인은 $\Gamma_{t+j}/\Gamma_t = t/(t+j) \to 1$로 제곱 창 길이가 직접 실패한다). |
| **$\rho$ 계산 가능성** | **생존** | **일치** | `[verified: InitialBayes.lean#L170-L189; reflective_oracles_recent.md L41]` + `[inference]` 상수 정책(`const r*`, `C_sec`), `forceAction π h r`, 혹은 고정 증인 $h$에서의 유한 지평 최적 조회 테이블은 $O$-계산 가능(조회 테이블·상수 정책은 $\Delta^0_1$-계산 가능)이며, 무엇보다 LTF $\pi^*_\xi$는 비계산적 $\rho$에 대해서도 후회 0이므로 장애물이 아니다. |

---

## 1. 끊기는 지점

모델 정합성부터 정리하면, LTF16(`Def 18`, `§3.2`, `Prop 20`, `Thm 22`, `Cor 24`)은 현재 행동에 의존하는 일반 환경 클래스 $\mathcal{M}^O_{\rm refl}$을 다루므로 동시 게임과 비교하려면 완성된 과거 이력에서 상대 수를 추출하고 `G.payoff`로 지각 `(b, G.payoff a b)`를 계산하는 동시 상대 임베딩(Wyeth25 `§7`, `Thm 15, 18, 20`의 $\mathcal{P}^O_{\rm refl}$ 및 지배 정책 $\zeta$)을 써야 한다 `[verified: reflective_oracles_recent.md L30-L43, L114; 01_문헌별_정리.md §9 L220-L225 + inference]`. 이 설정과 계산 가능 $\delta \in (0, 1)$에서 LTF Cor 24 / Wyeth Thm 18은 $\xi$-양수 모든 이력에서 후회 0인 $O$-계산 가능 정책 $\pi^*_\xi$를 준다 `[verified: reflective_oracles_recent.md L31, L41, L98]`.

상대화된 `t3_finite_proof`([FiniteGames.lean#L3419-L3442](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L3419-L3442))는 **제1 단계인 `Policy.Computable`의 단일값성과 `Policy.Computable.exists_pure_selector`([Computability.lean#L45-L51, L147-L201](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L45-L51))에서 가장 먼저 끊긴다** `[inference]`:

1. **작은 할인($\delta \le \mu/8$)에서도 이미 발현되는 근본 파단 (`exists_pure_selector` / `K` 구성 불가):**
   `utm_finite_dichotomy`는 $\delta \le \mu/8$(예: $\delta = 1/16$)일 때 `finiteMarkerCut`, `prefixCompile`, `detected_mixture_loss`를 전혀 쓰지 않고 **오직** `exists_pure_selector`, `marker_tree_evidence_floor`, `tree_late_marker`, `small_discount_marker_gain`, `liftMarker`만으로 모순을 낸다 `[verified: FiniteGames.lean#L2943-L2947]`.
   - **보편 반례:** `Policy.Computable`이 요구하는 단일값·결정론적 $O$-근사기가 $\mathcal{P}^O_{\rm refl}$ 전체에 존재한다면 `exists_pure_selector`의 고정 정밀도 $\arg\max$로 모든 $\pi \in \mathcal{P}^O_{\rm refl}$에 대한 결정론적 $O$-선택자가 나온다 `[verified: Computability.lean#L147-L201 + inference]`. 그러나 Wyeth §8의 대각 정책 $\pi_{\rm diag}(h) = 1 - \mathrm{flip}(O_1(T_{|h|}, h, 1/2))$은(완성 선택자에 대해서는 Wyeth Thm 9의 a.s.-정지 샘플러 $T_i$로 대각화해) 모든 순수 $O$-계산 가능 선택자에 확률 0을 주므로 `exists_pure_selector`가 깨진다 `[verified: 01_문헌별_정리.md §9 L229 + inference]`.
   - **실제 $\pi^*_\xi$ 위 모순 차단:** $\delta = 1/16$ 매칭 페니와 전 지지/지배 동시 측도 사전 위에서 LTF/Wyeth 베이즈 최적 정책 $\pi^*_\xi$ 자신이 확률 $\ge 1/4$의 결정론적 $O$-선택자 `select`를 가졌다면, `move(h) := counterMove(select(h.encode))`가 동시 사전의 지배를 받아 `MarkerTree` 양수 바닥 $c > 0$을 만들고, `tree_late_marker`와 `small_discount_marker_gain`([FiniteGames.lean#L2126-L2214](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2126-L2214))이 $\pi^*_\xi$에 엄격 이득($> 1/8$) 이탈을 만들어 정확 최적성에 모순된다 `[inference]`. 따라서 $\pi^*_\xi$ 자체도 결정론적 반사 선택자를 가질 수 없다 `[inference]`.
2. **확률적 $K^O$로 대체할 때의 연쇄 붕괴 (`marker_tree_evidence_floor`, `detected_block_rules`):**
   `Def 1`을 확률 1 $O$-추정 가능성($O$-estimator)으로 바꾸고 확률적 $K^O$를 써도, 동률 무작위화 때문에 `utmKernel_historyMass_zero_or_one`([FiniteGames.lean#L291-L307](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L291-L307))이 깨진다 `[inference]`. 마커 $h$ 1스텝에서도 두 반격이 확률 $1/2$씩 섞이면 안전 자식 비율이 $1/2 \not> 1 - a$($a \le 1/16$)로 무너져 `small_discount_marker_gain`·래퍼 하계·`marker_tree_evidence_floor`의 트리 전체 양수 하한 $c > 0$ 보장이 모두 사라지며, `u.take i` 재평가 시 `detect`·`bestAct`의 실행 간 변동으로 `detected_block_rules`([FiniteGames.lean#L2218-L2245](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2218-L2245))도 성립하지 않는다 `[inference]`.
3. **부차적 파단 ($\delta > d$ 분기): 원시 `Def 2(ii)` 및 `termination = 0` 소멸 (단 래퍼 가치 하계는 생존):**
   비정지 원시 프로그램의 $O$-완성은 코드 의존적이므로(Wyeth App C), 문자 그대로의 원시 `prefixCompile`이 완성을 보존하지는 못하며 `termination = 0` 의미론도 완성으로 제거된다 `[verified: reflective_oracles_recent.md L30, L120 + inference]`. 그러나 이 변화는 증명을 깨뜨리는 병목이 아니다: 전 지지/지배 동시 완성 측도 $P$에서는 $Q = P \circ \texttt{finiteMarkerCut} \in \mathcal{P}^O_{\rm refl}$에 대한 자기지배($\lambda = c_Q > 0$)만으로 래퍼 가치 하계 $W_P^{r^*}(h) \ge \lambda\mu z^2$가 살아남는다 `[inference]`.

---

## 2. 가설 판정

### 가설 H5 (표본 추출 vs 확률 근사)
- **판정: 약한 수치 근사 가설로서는 `거짓(REFUTED)` / Lean의 결정론적 `Def 1` 부재 가설로서는 `참(CONFIRMED)`** `[inference]`.
- **근거:**
  1. `[verified: reflective_oracles_recent.md L98; 01_문헌별_정리.md §8 L189]` + `[inference]` 완성된 a.s.-정지 $O$-샘플러 $S_\pi$(Wyeth Thm 9) 위에서 사건 $A = a$의 확률에 대해 $k$단계 구간 이분법을 돌리면, 정확한 이진 분수 동률에서 오라클이 어느 답을 내든 참 확률이 닫힌 구간 $[L_k, U_k]$ 안에 남아 확률 1로 $2^{-k}$ 오차의 유리수 근사($O$-estimability, Wyeth Thm 8)를 얻는다. (주의: 원시 비정지 pTM $T$에 직접 이진 탐색을 돌리면 미정지 구간 $[\lambda^O_T(1\mid x), 1-\lambda^O_T(0\mid x)]$ 위에서 단조성이 강제되지 않으므로 원시 출력 확률이 아니라 완성 측도 $\bar{\lambda}^O_T$를 추정하게 된다 `[verified: 01_문헌별_정리.md §8 L189 + inference]`.)
  2. `[verified: Computability.lean#L45-L51, L147-L201]` + `[inference]` 그럼에도 불구하고 Lean의 `Def 1`은 실행마다 같은 답을 내는 **단일값·결정론적 근사기**를 요구한다. 이 결정론성은 $O$가 동률에서 무작위화하는 한 달성할 수 없으며(있다면 순수 $O$-선택자가 존재해 Wyeth §8 대각화와 모순), 바로 이 지점이 `exists_pure_selector`와 `K` 구성을 무너뜨린다.

### 가설 B (측도 완성)
- **판정: `부분 참(필요성 측면에선 참)`이나, 오라클의 본질적 역할에 대한 단독·충분 설명으로서는 `거짓(REFUTED)`** `[inference]`.
- **근거:**
  1. **맞는 부분 (장애물 1 제거 및 비완성 원시 $O$-사전 반증):** `[verified: reflective_oracles_recent.md L30]` + `[inference]` $O$-완성은 `termination = 0` 의미론과 정지형 hell-twin을 없앤다. 실제로 오라클 완성 없이 원시 비정지 $O$-pTM 위의 비완성 반측도 사전 $P_{U^O}$를 쓰면, 적어도 적절히 고른 `U^O` 위에서 $O$-계산 가능 정책조차 `1^n 0` 정지 가젯으로 $\bar\varepsilon = 1/16$ 균일 손실에 빠진다(§4 타깃 2a) `[inference]`.
  2. **단독 설명 반박 1 — 양수 보안가치 T2(매칭 페니)의 완전 닫힘:** `ATTACK_ON_B` Obj. 5 및 `B (revised)` Obj. 5가 증명했듯, **이미 측도로 완성된 동시 사전**에서도 매칭 페니($g=1/2$)·가위바위보($g=1/2$) 등 양수 보안가치 `RewardableZeroCounterGame`($\exists q \in \Delta(\mathrm{Fin}\ m), \forall b, \sum_a q(a)u(a,b) \ge g > 0$)에서는 모든 계산 가능 결정론적 상대를 포괄하는 **임의의 동시 확률측도 사전** 위에서 $\delta$와 $P$에 모두 독립적인 마진 $\bar\varepsilon_G > 0$으로 계산 가능 무작위 정책이 실패한다 (`undetected_safe_value`에서 $F_s < 2\tau + 3a$인 반면 상수 보안 혼합 정책 $C_{\rm sec} \equiv q$가 측도 사전 아래 $W^{C_{\rm sec}}_\delta(h) \ge g$를 보장; `(G1)`도 여전히 마커·소할인을 지배함) `[verified: FiniteGames.lean#L1882-L2214 + inference]`.
  3. **단독 설명 반박 2 — 오라클의 제2 기능(동률 무작위화 및 Purity 위반):** `[verified: reflective_oracles_recent.md L98, L102-L103]` + `[inference]` Wyeth Thm 18은 이미 완성된 $O$-estimable 측도에서도 동률 판정 때문에 $O$ 접근을 한 번 더 써야 한다고 명시하며, §8은 $\mathcal{P}^O_{\rm refl}$이 Purity 위반으로 Nachbar를 피한다고 밝힌다. 또한 이미 estimable한 반측도는 결손 질량을 흡수 묘지 상태(보수 0)에 실어 측도로 읽을 수 있으므로 계획 자체가 질량 재분배를 요구하지 않는다 `[inference]`.
  - **결론:** $O$의 본질적 역할은 **(i) 비정지 반측도를 유효 열거 가능한 $O$-estimable 측도 클래스로 완성하는 것(가설 B)**과 **(ii) 가치 동률에서의 반사적 무작위화로 Purity를 깨는 것(결정론적 H5)** 두 가지의 결합이며, **매칭 페니 측도판(T2 핵심 사례)은 이미 불가능으로 닫혔다** `[inference]`.

---

## 3. 지도

아래 표는 **고정 전 지지/지배 동시 사전**(LTF/Wyeth형 일반 환경이 아닌 동시 게임 상대 사전)과 **도달 가능 이력 전체에서의 균일 $\varepsilon$-최적성**(정규화 가치 $(1-\delta)V$) 기준이다.

| 믿음 | 에이전트 | 근시적 (작은 $\delta$) | 인내심 (모든 $\delta \in [0,1)$) | 출처 및 논증 |
|---|---|---|---|---|
| **반측도** | **계산 가능 ($\Delta^0_1$)** | **불가능** | **불가능** | `[verified: FiniteGames.lean#L3419]` `t3_finite_proof` ($\forall U$ 접두자유 보편 기계, `(G1)–(G4)` 유한 게임, $\delta$-독립 $\bar\varepsilon_{U,G}$). *(비고: 비율 없는 임의 양수 계산 가능 가중치의 사전별 마진은 OPEN `[verified: B_revised.md §0 L93]`.)* |
| **반측도** | **$X$-계산 가능 (튜링 오라클 $X$)** | **불가능** (vs $P_{U^X}$) | **불가능** (vs $P_{U^X}$) | `[inference]` $X$-상대화 보편 반측도 사전 $P_{U^X}$에서는 결정론적 $X$-선택자가 살아남아 `t3_finite_proof`가 그대로 성립(과제 3A). *(고정 $\Delta^0_1$ 원시 사전에서는 $\emptyset'$이 유한 결합 질량을 추정해 계산 가능 할인에서 균일 $\varepsilon$-최적 가능 `[verified: 01_문헌별_정리.md §5 L140 + inference]`.)* |
| **반측도** (비완성 $O$-pTM) | **$O$-계산 가능 (반사 오라클 $O$)** | **불가능** ($\exists U^O$, 극한 계산 가능 $O$) / **미정** ($\forall U^O$) | **불가능** ($\exists U^O$, 극한 계산 가능 $O$) / **미정** ($\forall U^O$) | `[verified: reflective_oracles_recent.md L33]` + `[inference]` 선택된 기계 $U^O$에서는 `1^n 0` 정지 가젯(`1/16 : 15/16`)으로 $\bar\varepsilon = 1/16$ 불가능(LTF Cor 7 모순, 타깃 2a); 임의 `∀ U^O`는 Purity 실패로 `t3_finite_proof`가 막혀 **미정**(타깃 2b). |
| **측도** | **계산 가능 ($\Delta^0_1$)** | **불가능** | **불가능** (양수 보안가치 `(G1)–(G4)`: 매칭 페니·RPS 포함) / **미정** (0-보안 `(G1)–(G4)`, 일반 MM $\delta$-독립) | `[verified: 01_문헌별_정리.md §2 L43, L56; FiniteGames.lean#L2126-L2214]` + `[inference]` **근시:** Nachbar 1997 Prop 5(약우월 없음·유리수 설정) 및 `(G1)–(G2)` 위 `small_discount_marker_gain`($\delta \le \mu/8$) + `Fixed-δ` 하한 $R \ge p_0\mu(1-\delta)^2$. **인내심:** 양수 보안가치 `(G1)–(G4)`는 $C_{\rm sec} \equiv q$로 $\delta,P$-독립 불가능 확정(`ATTACK_ON_B` Obj. 5 / `B (revised)` Obj. 5). 일반 MM은 $\varepsilon \propto 1-\delta$만 불가능(`[verified: econ_learning_in_games.md Q1 L67-L71]`), $\delta$-독립과 0-보안 `(G1)–(G4)`는 **미정(잔여 T2)**. *(자기지배 $P \ge \lambda P \circ f$ 또는 컴파일러 추가 시 `(G1)–(G4)` 전역 가능 → 불가능 확정 `[inference]`.)* |
| **측도** | **$X$-계산 가능 (튜링 오라클 $X$)** | **불가능** ($P$가 결정론 $X$-상대 포괄, `(G1)–(G4)`) / **가능** ($P$ 조건부 $X$-추정 가능, 계산 가능 $\delta$) | **불가능** (양수 보안가치 MP, $P$가 결정론 $X$-상대 포괄) / **가능** ($P$ 조건부 $X$-추정 가능, 계산 가능 $\delta$) | `[verified: 01_문헌별_정리.md §2 L44, §5 L134]` + `[inference]` $X$가 결정론적이므로 Purity 유지 ⇒ $X$-상대 포괄 시 매칭 페니 $\delta$-독립 불가능; 반대로 고정 $P$의 조건부가 $X$-추정 가능하면 유한 지평 절단으로 균일 $\varepsilon$-최적 가능(매칭 페니에서는 동일 $(X,P)$ 위 두 조건 양립 불가). |
| **측도** | **$O$-계산 가능 (반사 오라클 $O$)** | **가능** ($O$-estimable 조건부 & $\Gamma_t$) / **사전에 따라 다름** (비-$O$-estimable) | **가능** ($O$-estimable 조건부 & $\Gamma_t$) / **사전에 따라 다름** (비-$O$-estimable) | `[verified: reflective_oracles_recent.md L97-L98]` + `[inference]` Wyeth Thm 18이 $O$-estimable 조건부에서 정확 최적 전략을 주며, 단순히 $O$-estimable하지 않다는 것만으로는 최적 정책의 계산 가능성을 분류하지 못한다(예: 상수 최적 정책). |
| **$O$-완성 측도** | **계산 가능 ($\Delta^0_1$)** | **불가능** | **불가능** (매칭 페니 등 양수 보안가치 `(G1)–(G4)`) / **미정** (0-보안, 일반 MM) | `[verified: reflective_oracles_recent.md L118]` + `[inference]` $\bar{\xi}^O$가 모든 $\Delta^0_1$ 상대를 포함하므로(Wyeth Thm 28: $\Delta_1 \subset \mathcal{M}^O_{\rm refl}$), 에이전트에게 $O$가 없으면 위 `측도 × 계산 가능` 행과 동일. |
| **$O$-완성 측도** | **$X$-계산 가능 (튜링 오라클 $X$)** | **가능** (고정 극한-$O$ 혼합, $X \ge_T \emptyset'$) / **불가능** ($P$가 결정론 $X$-상대 포괄) | **가능** (고정 극한-$O$ 혼합, $X \ge_T \emptyset'$, 계산 가능 $\delta$) / **불가능** (MP에서 $P$가 결정론 $X$-상대 포괄) | `[verified: reflective_oracles_recent.md L32-L33, L118]` + `[inference]` 극한 계산 가능 $O$에 대해 $\bar\xi^O \subset \Delta_2$이므로 $\emptyset'$이 코시 모듈러스로 조건부를 추정하고 정밀도 스케일링 $\eta_t = \varepsilon 2^{-t}$(또는 $\varepsilon(1-\delta)$)로 임의 $\varepsilon$-최적 가능; 반대로 $\mathcal{P}^O_{\rm refl}$은 모든 $\emptyset'$-순수 상대를 포괄하지 않는다(LTF Cor 7·A §4 대각화). |
| **$O$-완성 측도** | **$O$-계산 가능 (반사 오라클 $O$)** | **가능** | **가능** | `[verified: reflective_oracles_recent.md L30-L41, L98; 01_문헌별_정리.md §8–9]` LTF16 Thm 22 & Cor 24, Wyeth25 Thm 18 & 20: 정규 가중치(또는 지배 정책 $\zeta$)와 계산 가능 $0 < \delta < 1$에서 후회 0 정확 베이즈 최적 정책이 $O$-계산 가능. |

---

## 4. 다음 타깃 후보

### 후보 1. 잔여 T2 (및 양수 보안가치 T2 Lean 이식): 고정 측도 사전에서 0-보안 `(G1)–(G4)` / 일반 MM의 $\delta$-독립 불가능성
*(참고: **양수 보안가치 T2** — 매칭 페니·RPS 포함 $\exists q \in \Delta(\mathrm{Fin}\ m), \forall b, \sum_a q(a)u(a,b) \ge g > 0$인 `RewardableZeroCounterGame` — 는 본 보고서 §2·`B (revised)` Obj. 5의 $C_{\rm sec} \equiv q$ 증명으로 이미 **TRUE (확신도 98%)**이며 `FiniteGames.lean`의 기존 보조정리만으로 즉시 Lean 형식화가 가능하다 `[inference]`.)*

> **Statement (`ResidualT2FixedMeasure`):**
> Let $m, n \ge 1$, let $G$ be either (a) a zero-security `RewardableZeroCounterGame m n` (e.g., payoff rows `(0,1,0)`, `(1,0,0)` with $v=0, \gamma=1, \mu=1$), or (b) an arbitrary finite game satisfying Nachbar's MM condition ($M_1 < m_1$) without `(G1)–(G4)`. Let $P = \sum_i w_i \nu_i$ be any fixed simultaneous probability-measure prior giving every computable deterministic opponent positive weight (or history-wise multiplicative dominance). Does there exist $\bar{\varepsilon}_{P,G} > 0$ such that for all $\delta \in [0, 1)$ and all computable randomized policies $\pi$, there exist $h$ and computable $\rho$ with $0 < \pi.\mathrm{historyMass}\;h$, $0 < G.\mathrm{evidence}\;P\;h$, and $(1-\delta)V^P_\delta(\pi, h) + \bar{\varepsilon}_{P,G} < (1-\delta)V^P_\delta(\rho, h)$?

- **예상 판정·확신도:** 양수 보안가치 아클래스는 **TRUE (98%, 종이 증명 완료)**; 잔여 `(a)` 0-보안 및 `(b)` 일반 MM 단독은 **OPEN (약 55%)** `[inference]`. (`B_revised.md` §3의 $4\times 2$ 지지 변동 반례가 보여주듯 `(G4)`나 $g>0$ 없이 현 전략이 막히며, 정화 손실 $1/(1-\delta)$의 한계 여부를 가르는 최종 경계다 `[verified: B_revised.md §3 L180-L181; econ_learning_in_games.md Q1 L78-L82 + inference]`.)

### 후보 2. 비완성 $O$-반측도 사전에서의 임의 기계판 (`Target 2b`, $\forall U^O$)
*(참고: 기계 선택판 **`Target 2a` (`∃ U^O`)**는 고정 극한 계산 가능 $O$와 `0000`($1/16$) + `{1,01,001,0001}`($15/16$) `1^n 0` 정지 가젯 구성으로 매칭 페니에서 $\bar\varepsilon = 1/16$ 불가능성이 **TRUE (확신도 95%, 종이 증명 완료)**이다 `[inference]`.)*

> **Statement (`RawReflectiveT3`):**
> Let $O$ be a limit-computable reflective oracle and let $U^O$ be **any** prefix-free universal machine over raw partial $O$-pTMs satisfying `Def 2(i)–(ii)` on raw programs (inducing the uncompleted semimeasure prior $P_{U^O}$ with `termination = 0`). On Matching Pennies $G_{\rm MP}$, does there exist $\bar{\varepsilon}_{U^O} > 0$ such that for every computable $\delta \in [0, 1)$ and every $O$-computable policy $\pi \in \mathcal{P}^O_{\rm refl}$, there exist $h$ and $\rho$ with $0 < \pi.\mathrm{historyMass}\;h$, $0 < G_{\rm MP}.\mathrm{evidence}\;P_{U^O}\;h$, and $(1-\delta)V^{P_{U^O}}_\delta(\pi, h) + \bar{\varepsilon}_{U^O} < (1-\delta)V^{P_{U^O}}_\delta(\rho, h)$?

- **예상 판정·확신도:** **OPEN (약 60%)** `[inference]`. Purity 위반으로 `exists_pure_selector`가 깨져 `t3_finite_proof`가 차단되므로, 임의 원시 보편 혼합 $P_{U^O}$에서 비정지 결손이 어떻게 가치 차이를 강제하는지 새 논증이 필요하다 `[inference]`.

### 후보 3. 과제 3A — 임의의 결정론적 튜링 오라클 $X$로의 정리 4 상대화
> **Statement (`T3FiniteStatementIn X`):**
> For every deterministic Turing oracle $X : \mathbb{N} \to \mathrm{Bool}$, every $m, n \ge 1$, and every $X$-relativized prefix-free universal machine $U^X : \mathrm{FinitePrefixFreeUTMIn}\;X\;m\;n$ (whose `universal` and `prefixCompile` hold for `ComputableIn {X}`), there exists $\mathrm{kraft} : \mathrm{PrefixFreeKraft}\;U^X.\mathrm{dom}$ such that for every $G : \mathrm{RewardableZeroCounterGame}\;m\;n$, there exists $\varepsilon > 0$ such that for every $\delta \in [0, 1)$ and every $X$-computable randomized policy $\pi$ (`Policy.ComputableIn {X} π`), there exist $h : \mathrm{History}\;(\mathrm{Fin}\;m)\;(\mathrm{Fin}\;n)$ and an $X$-computable policy $\rho$ with $0 < \pi.\mathrm{historyMass}\;h$, $0 < G.\mathrm{evidence}\;(P_{U^X})\;h$, and $G.\mathrm{normalizedValue}\;P_{U^X}\;\pi\;\delta\;h + \varepsilon < G.\mathrm{normalizedValue}\;P_{U^X}\;\rho\;\delta\;h$.

- **예상 판정·확신도:** **TRUE (98%)** `[inference]`. 결정론적 $X$에서는 `approx^X`가 단일값 결정론 함수여서 Purity(`exists_pure_selector^X`)와 `blockReplay^X`의 `{0,1}` 가능도가 그대로 유지되지만(단 $U$를 $\Delta^0_1$로 고정한 채 에이전트만 $\emptyset'$로 올리면 거짓), Lean 4 v4.36 Mathlib([RecursiveIn.lean#L61-L103, L239-L265](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/.lake/packages/mathlib/Mathlib/Computability/RecursiveIn.lean#L61-L103))에 `ComputableIn`의 `cond`/`nat_rec`/`list_getElem?` 조합기와 `OracleCode`가 없어 `NonVacuityStatement`까지 Lean으로 내리려면 상당한 기반 작업이 필요하다 `[verified: RecursiveIn.lean#L61-L103, L239-L265; TuringDegree.lean#L44-L45 + inference]`.

---

## 5. 해결 안 된 반론

교차 공격과 수정본(`A (revised)`, `B (revised)`)을 모두 대조했을 때, 한쪽이 수정했더라도 **다른 쪽 수정본에 반영되지 않았거나 양쪽 모두 미해결로 남은 레드팀 반론**의 원문 요지는 다음과 같다.

1. **`ATTACK_ON_B` Obj. 5의 양수 보안가치 T2 폐쇄 및 잔여 미결 (A 미반영 + 0-보안/일반 MM 미결):**
   - 원문 요지: *"`B`가 완성이 제거하는 것을 과장했고 T2의 양수 보안가치 사례를 놓쳤다. $G$가 `RewardableZeroCounterGame`이고 모든 열에 대해 $g > 0$을 보장하는 유리수 혼합 $q$를 가지면(매칭 페니·RPS 포함), 모든 계산 가능 결정론 상대를 포괄하는 임의의 동시 측도 사전 $P$에서 $\delta$와 $P$ 모두에 독립적인 마진 $\bar\varepsilon_G$로 불가능성이 성립한다. 단 0-보안 `(G1)–(G4)`와 MM 단독 확장은 미결로 남는다."*
   - 현황: `B (revised)`는 이를 수용했으나 `A (revised)`는 여전히 T2 전체를 순수 포괄 하에서 OPEN으로 남겼고, **0-보안 `(G1)–(G4)`와 `(G1)–(G4)` 없는 일반 MM 측도판(잔여 T2)**은 양쪽 모두 해결하지 못했다 `[inference]`. (또한 `B (revised)` Obj. 5의 상수 조건 $\tau < \min(\mu/2, 1/16, g/4)$는 Lean `small_discount_marker_gain`의 $a \le \mu/16384$를 바로 만족하려면 $\mu/16$으로 조여야 하는 사소한 틈이 남았다 `[verified: FiniteGames.lean#L2132 + inference]`.)

2. **`ATTACK_ON_A` Obj. 1 vs `B (revised)` Obj. 3의 래퍼 자기지배 불일치 (B 미반영):**
   - 원문 요지 (`ATTACK_ON_A` Obj. 1): *"정리 4의 래퍼 하계는 개별 프로그램 위의 단사 $J$를 필요로 하지 않으며, 전 지지 l.s.c. 사전(및 Wyeth Thm 20의 지배 정책 $\zeta$)에서는 혼합 자체의 자기지배($\lambda = w(\nu_f) > 0$)로 그대로 살아남는다."*
   - 현황: `A (revised)` §3은 이를 증명으로 완성했으나(단 비정규/결손 가중치에서 $\lambda$를 $w(Q)$로 적은 표기는 Wyeth 각주 9상 지배 상수 $c_Q$로 써야 정확함 `[verified: reflective_oracles_recent.md L114]`), `B (revised)`는 여전히 일반 $w$와 Wyeth Thm 20에서 비율이 깨져 래퍼가 안 된다는 입장에 머물러 있다 `[inference]`.

3. **`ATTACK_ON_A` Obj. 2의 `Termination = 0 / evidence` `BREAKS` 오분류 충돌 (B 미수정):**
   - 원문 요지: *"완성(측도화)으로 `Termination = 0`이 제거되는 것은 정리를 깨뜨리지 않는다. `finite_evidence_step`·`finite_replay_transfer`는 측도에서도 유지되며, `marker_tree_evidence_floor`의 실패는 순수 $O$-계산 가능 $K$ 부재의 결과일 뿐이다."*
   - 현황: `A (revised)`는 이를 인정(`CONCEDED`)하고 무해한 제거(`benignly removed`)로 고쳤으나, `B (revised)` §0 표는 `termination = 0 / evidence`를 여전히 `BREAKS` (95%)로 남겨 두어 가설 B 반박 논지와 표가 매끄럽게 맞물리지 않는다 `[inference]`.

4. **`ATTACK_ON_B` Obj. 7 / `ATTACK_ON_A` Obj. 5의 임의 원시 기계(`∀ U^O`) 미결 및 형식 점검 틈:**
   - 원문 요지: *"`Target 2`는 기계 양화사를 명시해야 한다. `∃ U^O` 판본만 `1^n 0` 가젯으로 증명되며, 임의 기계 하계(`∀ U^O` 또는 일반 원시 반측도 사전)에 대한 논증은 제공하지 못한다. 또한 Target 3의 Lean 형식화는 점검되지 않았다."*
   - 현황: `B (revised)`가 `∃ U^O`(Target 2a)를 증명하고 Mathlib `RecursiveIn.lean` 간극을 확인했으나, **임의 `∀ U^O` (Target 2b) 및 일반 원시 $O$-반측도 사전**은 `A (revised)`·`B (revised)` 모두에서 미결로 남았으며 `[inference]`, Target 2a의 `U^O`가 추상 `FinitePrefixFreeUTM`의 `prefixCompile` 공리(`0000 ++ q_f ++ w`)까지 정밀하게 만족하는지 및 `A (revised)` §4의 `01_문헌별_정리.md` §1(실제는 §2) 인용 오기는 추가 검산·정리가 필요하다 `[verified: 01_문헌별_정리.md §2 L23 + inference]`.

---

## 6. 다음 행동

[PLAN.md](file:///Users/ljyai/AutoResearchHarness-V2/research/got/PLAN.md)를 다음과 같이 고치고 검증 순서를 잡을 것을 권고한다.

### 1. `PLAN.md` 수정 사항
1. **§4 가설 H5 정정 ([PLAN.md#L75-L76](file:///Users/ljyai/AutoResearchHarness-V2/research/got/PLAN.md#L75-L76) 및 §2 H5 행):**
   "O에 대해 상대화하면 Def 1이 여전히 성립할 가능성이 높다"를 삭제하고, **"`O`-estimability(확률 1 수치 근사)는 생존하지만, Lean의 단일값·결정론적 `Def 1`(`Policy.Computable`)과 `exists_pure_selector`는 Purity 위반으로 붕괴하며 여기가 정리 4의 제1 파단점이다"**로 고친다 `[inference]`.
2. **§4 가설 B 및 지도 표 정정 ([PLAN.md#L78-L90](file:///Users/ljyai/AutoResearchHarness-V2/research/got/PLAN.md#L78-L90) 및 §2 H3/H4 행):**
   - `측도 | 계산 가능, 인내심 | OPEN = T2` 칸을 **이분할**한다: **"양수 보안가치 `(G1)–(G4)`(매칭 페니·RPS 포함) = 불가능($C_{\rm sec} \equiv q$, $\delta,P$-독립)"** vs **"0-보안 `(G1)–(G4)` 및 일반 MM = OPEN(잔여 T2)"** `[inference]`.
   - "오라클의 본질적 일은 반측도 완성이다"라는 단일 진단을 **"(i) 비정지 반측도의 $O$-estimable 측도 완성(가설 B, `Target 2a`로 필요성 확인) + (ii) 동률 무작위화를 통한 Purity 위반(매칭 페니 측도판 극복)"**으로 수정한다 `[inference]`.
3. **과제 5(T2) 수단 변경 ([PLAN.md#L67-L71](file:///Users/ljyai/AutoResearchHarness-V2/research/got/PLAN.md#L67-L71)):**
   "종이 전용. Mathlib에 merging(Blackwell–Dubins)이 없다"는 서술은 **잔여 T2(0-보안·일반 MM)**에만 한정하고, **양수 보안가치 T2**는 `FiniteGames.lean`의 기존 보조정리만으로 즉시 Lean 형식화 가능한 타깃으로 승격한다 `[inference]`.
4. **과제 1b/2 및 과제 3A 보강 ([PLAN.md#L43,L48-L62](file:///Users/ljyai/AutoResearchHarness-V2/research/got/PLAN.md#L43)):**
   과제 1b/2에 `A (revised)` §3의 자기지배 래퍼($W_P^{r^*}(h) \ge \lambda\mu z^2$)를 반영하고, 과제 3A에 Mathlib `ComputableIn` 조합기·`OracleCode` 부재(`RecursiveIn.lean#L239-L265`)를 명시적 Lean 비용으로 기록한다 `[verified: RecursiveIn.lean#L239-L265 + inference]`.

### 2. 무엇을 먼저 확인할지 (우선순위)
1. **양수 보안가치 T2 (`C_sec ≡ q`) 증명의 세부 정합성 검산 후 Lean 잠금 후보화:** $\tau < \min(\mu/16, 1/16, g/4)$로 조였을 때 `FiniteGames.lean`의 `small_discount_marker_gain`, `detected_mixture_loss`, `undetected_safe_value`, `normalized_first_action`이 측도 조건(`∀ i w, ∑ b, moveMass w b = 1`)과 순수 포괄 가정만으로 그대로 연결되는지 확인한다(가장 적고 확실한 Lean 진전) `[verified: FiniteGames.lean#L1882-L2214, L2673-L2778 + inference]`.
2. **과제 1b + 과제 2의 핵심 관건(합성 환경 $P \circ \texttt{finiteMarkerCut}$의 l.s.c. 성질) 확인:** `A (revised)` §3의 자기지배 래퍼 $W_P^{r^*}(h) \ge \lambda\mu z^2$를 오라클 없는 l.s.c. 확률적 상대 혼합(`14_과제1_보편기계_정의_확인_2026-12-09.md` §2.4)으로 가져올 때 조건부 l.s.c. 대 결합 l.s.c. 문제(LH15c Thm 6)가 나눗셈 없이 풀리는지 종이 세션으로 먼저 확정한다 `[verified: 14_과제1_보편기계_정의_확인_2026-12-09.md#L41-L47 + inference]`.
3. **Target 2a(`∃ U^O`)의 `prefixCompile` 적합성 검산 및 잔여 T2 / Target 2b 탐색:** `0000 ++ q_f ++ w` 부호화가 `FinitePrefixFreeUTM` 공리를 모두 만족하는지 최종 검산해 논문의 "오라클 완성 필요성" 절 재료로 확보하고, 이어 잔여 T2(0-보안 `(G1)–(G4)`·일반 MM)와 과제 3A(종이 vs `ComputableIn` Lean 비용 비교)로 진행한다 `[inference]`.

