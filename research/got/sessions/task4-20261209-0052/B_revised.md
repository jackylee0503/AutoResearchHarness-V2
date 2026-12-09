<!-- B_revised · gemini · 2026-12-09 01:26 -->

본 세션은 **종이(PAPER) 세션**으로, 저장소의 어떤 파일도 생성하거나 수정하지 않았습니다.

---

# 적대적 심사(Referee Report) 이의별 대응

### Objection 1 (`FATAL — Def 1을 SURVIVES로 표기하면서 약화된 정의를 사용함`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. [Computability.lean#L45-L51](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L45-L51)의 `Policy.Computable`(Def 1)은 모든 입력에서 유리수 근사를 반환하는 **단일 전(total) 결정론 함수** `approx`를 요구하며, `exists_pure_selector`([Computability.lean#L147-L201](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L147-L201))는 이 결정론적 근사에서 결정론적 순수 선택자 `select`를 직접 추출합니다 `[verified: Computability.lean#L45-L51, L147-L201]`. 반면 이진 탐색 기반 $O$-추정기(`O-estimator`)는 이진 분수 동률에서 $O$가 무작위화되므로 실행마다 서로 다른 유효 근사값을 낼 수 있어, 확률 1로 정밀도 $2^{-n}$을 만족할 뿐 Lean의 결정론적 Def 1을 만족하지 못합니다 `[verified: Wyeth25 Thm 8–9 via search_web; reflective_oracles_recent.md L98 + inference]`.
  2. 또한 **원시 부분 기계(raw partial machine)**에서는 반사성 조건(`λ^O_T(1|x) > p ⇒ O=1`, `λ^O_T(0|x) > 1-p ⇒ O=0`)이 $[\lambda^O_T(1\mid x),\, 1-\lambda^O_T(0\mid x)]$ 구간의 문턱을 제약하지 않으므로, 이진 탐색은 원시 출력 확률이 아니라 **완성 측도** $\bar{\lambda}^O_T$를 추정합니다 `[verified: 01_문헌별_정리.md §8 L189; LTF16 §2.2 via search_web + inference]`. 거의 확실히 정지하는 행동 샘플러(almost-surely halting sampler) 위에서만 $A=a$ 사건에 대한 이진 탐색이 동률 시에도 참 확률을 구간 안에 보존해 확률 1로 $2^{-n}$ 오차를 보장합니다 `[inference]`.
- **수정 (`FIXED`):**
  1. `§0 Verdict table`에서 `Def 1 (computable π)`를 **`SURVIVES` → `BREAKS`**로 정정합니다. Lean의 결정론적 전 근사기 의미의 Def 1은 붕괴하며, **완성/거의 확실히 정지하는(a.s.-halting) 기계에 대한 확률 1 $O$-추정 가능성($O$-estimability)만** 살아남음을 명시합니다 `[inference]`.
  2. `§3 H5` 판정을 명료화합니다: **수치 근사 가능성($O$-estimability)에 대한 약한 주장으로서의 H5는 거짓**이지만, **결정론적 `Policy.Computable` 근사기 존재성에 대해서는 H5(의 결정론적 강화판)가 참(즉, Def 1이 깨짐)**입니다. 실제로 만약 모든 $\pi \in \mathcal{P}^O_{\text{refl}}$이 결정론적 $O$-계산 가능 근사기를 갖는다면, `exists_pure_selector`와 같은 고정 정밀도 $\arg\max$로 모든 반사 정책에 대해 결정론적 $O$-계산 가능 선택자가 존재하게 되며, 이는 Wyeth25 §8의 대각 정책 $\pi_{\text{diag}}$(완성된 선택자의 거의 확실히 정지하는 샘플러—Wyeth25 Thm 9—에 대해 대각화)와 즉시 모순됩니다 `[verified: Wyeth25 Thm 9 via search_web; 01_문헌별_정리.md §9 L229 + inference]`.

---

### Objection 2 (`MAJOR — 매칭 페니 '고정점'의 논거 부실 및 증거 하한 오인`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. [FiniteGames.lean#L1256-L1307](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1256-L1307)과 [#L2126-L2166](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2126-L2166)에서 $c := \inf_{u \in \mathrm{MarkerTree}} e(u)$이며 결정론적 상대 $K$의 가중치 $w_K$는 $c$의 하계입니다. 따라서 $c / e(h) > 1 - a$는 $P_\xi(K \mid h) > 1 - a$를 뜻하지 않으며, 예측 확률 하계는 `safe ∈ MarkerTree`에서 오는 $p(c(s)\mid h) = e(\mathrm{safe})/e(h) \ge c/e(h) > 1 - a$입니다 `[verified: FiniteGames.lean#L1281-L1298, L2148-L2165]`.
  2. 확률적 $K^O$로 대체할 때 `marker_tree_evidence_floor`의 **트리 전체 양수 하한 $c > 0$ 보장**과 기존 결정론적 `blockReplay` 보조정리가 깨지는 것은 맞지만, $c$가 반드시 $0$으로 붕괴한다고 단정할 수는 없습니다(단일 회 무작위화 뒤 결정론적 플레이거나 다른 혼합 성분이 증거를 지탱할 수 있음) `[inference]`. 마찬가지로 무작위 `detect`의 재평가 불일치도 구현과 입력에 의존하며, 어느 쪽이든 기존 결정론적 재생 보조정리는 사용할 수 없습니다 `[inference]`.
  3. 기존 진단에 적었던 $p_s \approx 1/2$, $3/8$ 고정점 추측은 근거가 없으므로 전부 삭제합니다. 또한 매칭 페니에서 $\delta > 0$일 때 예측 열 다수 $q$가 최선 첫 행동을 결정하려면 단계 다수($q > 1/2 + a$)가 아니라 연속 가치 차이 $\le \delta$를 이기는 $(1-\delta)(2q - 1) > \delta$ (예: $\delta = 1/16$이면 $q > 8/15$)가 필요합니다 `[inference]`.
- **수정 (`FIXED` — $\delta = 1/16$ 지배 동시 상대 사전을 이용한 반증 복원):**
  구체적 고정점 확률을 추측하지 않고 문제 되는 베이즈 최적 정책 $\pi^*_\xi$ 자체에서 결정론적 선택자가 불가능함을 직접 보입니다 `[inference]`.
  - 게임은 $2\times 2$ 매칭 페니($u(a,b) = \mathbf{1}_{a=b}$, $c(a) = 1-a$, $\mu = 1$), 할인율은 LTF16 Assumption 17($\Gamma_t > 0$)을 충족하는 $\delta = 1/16 \le \mu/8 = 1/8$로 둡니다(문자 그대로의 $\delta = 0$은 $t \ge 2$에서 $\Gamma_t = 0$이 되므로 제외합니다 `[verified: reflective_oracles_recent.md L31 + inference]`).
  - 사전 $P$는 모든 $O$-계산 가능 동시 상대 정책을 지배하는 동시(simultaneous) 상대 측도 사전(예: Wyeth25 Thm 20 / §7의 지배 혼합 또는 정규화된 $w_i = 2^{-i-1}$ 혼합)으로 잡습니다 `[verified: 01_문헌별_정리.md §9 L223 + inference]`.
  - 만약 그 베이즈 최적 정책 $\pi^*_\xi$(LTF16 Cor 24 / Wyeth25 Thm 18, 후회 $0$)가 Lean의 확률 하한 $p_0 = 1/(2m) = 1/4$을 갖는 결정론적 반사 선택자 `select`를 가졌다면, `move(h) := counterMove(select(h.encode))`(또는 이를 마커마다 두는 정사각 마커 상대)는 결정론적 $O$-계산 가능 상대이므로 지배 조건에 의해 $\mathrm{MarkerTree}$ 전체 증거 하한 $c > 0$을 줍니다. 그러면 `tree_late_marker`([FiniteGames.lean#L1309-L1357](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1309-L1357))로 $1 - a < c/e(h)$인 마커 $h$가 잡히고, 측도 사전 위 `small_discount_marker_gain`([#L2126-L2214](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2126-L2214))과 `liftMarker`([#L2917-L2937](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2917-L2937))가 $h$에서 엄격히 더 나은(정규화 이득 $> 1/8$) 이탈을 만들어 정확 최적성에 모순됩니다 `[inference]`. 따라서 $\pi^*_\xi$ 자체에 결정론적 반사 선택자가 존재할 수 없습니다 `[inference]`.

---

### Objection 3 (`MAJOR — 원시 컴파일, 전처리 닫힘, 가중치 비율의 세 구분`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. [FiniteGames.lean#L67-L71](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L67-L71)의 `prefixCompile`은 (i) 원시 평가 등식 `eval (q ++ p) u = eval p (f u)`와 (ii) 고정 접두 $q$에서 오는 가중치 비율 $2^{-|q|}$를 동시에 줍니다 `[verified: FiniteGames.lean#L67-L71, L1850-L1857]`.
  2. 비정지(defective) 원시 기계에서는 외연적으로 동등한 기계라도 서로 다른 $O$-완성을 받을 수 있습니다(Wyeth25 Appendix C의 부분 오라클 확장 논증은 오라클 없는 항상-발산 기계 둘에게 서로 다른 완성을 배정하는 것을 허용합니다) `[verified: reflective_oracles_recent.md L120; Wyeth25 App C via search_web + inference]`. 따라서 문자 그대로의 **원시 래퍼(raw wrapper)** 의미론 불변성은 깨집니다.
  3. 그러나 기존 진단은 이 실패를 기반 구성 전체의 실패로 과대평가했습니다: 완성된 정책 $\nu = \bar{\lambda}^O_p \in \mathcal{M}^O_{\text{refl}}$이 주어지면 Wyeth25 Thm 9에 의해 거의 확실히 정지하는 $O$-샘플러 $S_p$를 먼저 얻어 $S_p(f(u))$를 실행할 수 있으므로, **계산 가능 전처리에 대한 닫힘($\nu \circ f \in \mathcal{M}^O_{\text{refl}}$) 자체는 살아남습니다** `[verified: Wyeth25 Thm 9 via search_web + inference]`.
- **수정 (`FIXED`):**
  `§0`과 `§2` 파단점 2에서 세 주장을 명확히 분리합니다 `[inference]`:
  1. **문자 그대로의 원시 `prefixCompile` (`Def 2(ii)`):** 비정지 프로그램의 코드 의존적 완성 때문에 **BREAKS**.
  2. **전처리 닫힘($\nu \mapsto \nu \circ f$) 및 특수 설계된 코드 사전 위 샘플러 래퍼:** 완성 정책 $\nu$를 거의 확실히 정지하는 샘플러 $S_p$로 바꾼 뒤 $S_p(f(u))$를 실행하면 거의 확실히 정지하므로 완성에 영향받지 않아 닫힘은 **SURVIVES**. 적절히 설계된 adjunction-보편 $O$-코드 사전에서는 입력 코드 $p$를 먼저 정규 $O$-완성 샘플러 $S_p$로 감싼 뒤 $f(u)$를 넣는 고정 샘플러-래퍼 접두 $q_f$가 존재해 가중치 비율 $2^{-|q_f|}$도 확보할 수 있습니다(단, 일반 LTF16 Cor 24의 임의 l.s.c. $w$나 Wyeth25 Thm 20의 상대별 지배 상수는 이러한 균일 비율을 주지 않으며, 비율이 있어도 Lean의 `utm_wrapped_marker_value_lower` [#L1794-L1880](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1794-L1880) 증명을 `historyMass ∈ {0,1}` 합에서 확률적 성분의 가능도 가중 논증으로 재작성해야 합니다) `[inference]`.

---

### Objection 4 (`MAJOR — LTF 사전과 Wyeth 사전의 진술 구분`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. LTF16 (`Def 18`, `§3.2`, `Prop 20`, `Thm 22`, `Cor 24`)의 일반 환경 클래스 $\mathcal{M}^O_{\text{refl}}$에서는 지각 커널이 현재 행동에 의존할 수 있습니다(Ex 27의 dogmatic 환경 포함) `[verified: reflective_oracles_recent.md L30-L43; LTF16 Def 18 via search_web]`. [FiniteGames.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L43-L45, L130-L132)과 비교하려면 완성된 과거 이력에서 상대 수를 뽑고 알려진 보수표로 `(b, G.payoff a b)`를 계산하는 방식으로 임베딩해야 하며, 이 동시/전개형 게임 상대 모델이 바로 Wyeth25(`Thm 15, 18, 20`, `§7`)가 제공하는 틀입니다 `[verified: 01_문헌별_정리.md §9 L220-L225 + inference]`.
  2. Wyeth25 Thm 20은 모든 상대 전략을 곱셈적으로 지배하는 **지배 정책 $\zeta$**를 주며, 정규화 가중치에서는 베이즈 혼합이지만 비정규(defective) 가중치에서는 비정규 혼합을 지배하는 반복 완성 정책입니다(각주 9: 조건부 비율을 보존하지 않을 수 있음) `[verified: reflective_oracles_recent.md L114; 01_문헌별_정리.md §9 L223]`. 또한 LTF16 Cor 24나 Wyeth25 Thm 20 어느 쪽도 `Def 2(ii)`를 주장하지 않으며, LTF16 Cor 24가 허용하는 임의의 l.s.c. 사전은 전 지지(full support)를 보장하지 않으므로 **전 지지 또는 지배성은 별도 가정으로 명시**해야 합니다 `[inference]`.
  3. LTF16 §3.2(각주 2의 반분포 $2^{-K(T)}$ 및 사후 식)에서, 결손 가중치나 일반 l.s.c. 분자의 나눗셈은 그 자체로 l.s.c.가 자동으로 되지 않습니다 `[verified: reflective_oracles_recent.md L30, L111; LTF16 Footnote 2 via search_web]`. 유효한 해석은 이미 완성된 짧은 이력 증거를 이용해 조건부를 귀납적으로 구성하는 것입니다(Wyeth25 §7 각주 9) `[verified: reflective_oracles_recent.md L114 + inference]`.
- **수정 (`FIXED`):**
  `§0`의 `universality (Def 2(i))` 행과 `§2`·`§4`의 사전 진술을 수정합니다: (i) LTF16의 일반 환경 혼합과 Wyeth25의 알려진 게임 상대 모델·지배 정책 $\zeta$를 분리하고, (ii) 전 지지/지배성은 LTF16 Cor 24의 자동 성질이 아니라 **명시적으로 부과해야 하는 조건**으로 적으며, (iii) 깔끔한 비교용 베이즈 사전으로 기계 지수 위 **정규화되고 균일하게 l.s.c.인 가중치**(예: $w_i = 2^{-i-1}$)와 관측된 상대 수에 대한 **기각 샘플링(rejection sampling)**(양의 증거 이력에서 각 시도가 완성된 성분을 뽑아 거의 확실히 정지하며 문자 그대로의 베이즈 사후분포를 생성)을 채택합니다 `[inference]`.

---

### Objection 5 (`MAJOR — 가설 B의 과장 및 양수 보안가치(positive-security) T2의 닫힘 누락`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. $O$-완성이 제거하는 것은 결손 질량을 `종료 = 보수 0`으로 해석하는 시맨틱스이지 `(G1)`(`counter_zero`)의 역할 전체가 아닙니다. [FiniteGames.lean#L1882-L2124](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1882-L2124), [#L2126-L2214](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2126-L2214)의 무감지·감지·소할인 보조정리들은 이미 추상 `FiniteSemimeasurePrior`(확률 측도 포함) 위에서 정식화되어 있으며, `(G1)`은 여전히 마커 보수 $0$, 낮은 안전 연속 가치 $F_s$, 소할인 반증을 지배합니다 `[verified: FiniteGames.lean#L115, L1882-L2214, L2673-L2778]`.
  2. 매칭 페니에서 "살아 있는 hell-twin"은 고정 반복 이탈 $r^*$만 $0$으로 억누를 뿐, 매 라운드 새로운 공정 동전 무작위화를 쓰는 비교자까지 $0$으로 막을 수 없습니다 `[inference]`.
- **수정 (`FIXED` — 양수 보안가치 게임에서 T2의 $\delta, P$-독립 불가능성 증명 복원):**
  심사위원의 증명을 검산해 반영합니다 `[inference]`:
  - $G$가 `RewardableZeroCounterGame m n`이면서 모든 열 $b$에 대해 $\sum_r q(r) u(r, b) \ge g > 0$을 보장하는 유리수 혼합 행동 $q \in \Delta(\mathrm{Fin}\ m)$을 갖는다고 합시다(예: 매칭 페니는 $q = (1/2, 1/2)$, $g = 1/2$; RPS는 $q = (1/3, 1/3, 1/3)$, $g = 1/2$).
  - $P$가 모든 계산 가능 결정론적 상대에 양의 가중치(또는 이력별 균일 곱셈 지배 상수 $c_K > 0$)를 주는 **임의의 동시 확률측도 사전**이라 하자(`prefixCompile` 불필요).
  - `finite_game_floors G`([FiniteGames.lean#L2780-L2806](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2780-L2806))의 $\mu, v, \gamma$에 대해 $d := \mu/8$을 두고, 유리수 $\tau$를 $0 < \tau < \min(\mu/2, 1/16, g/4)$로 고른 뒤 $a := d\tau\gamma/128$, $\theta := 4a$, $p_0 := 1/(2m)$로 둡니다. 그러면 $a \le \min(1/16, \mu/16384, \gamma/2)$, $a/(2m) \le \tau/4$, $2\tau + 3a < 3\tau + 3a < 4\tau < g \implies 2\tau + 3a < g - \tau$가 성립합니다.
  - `blockReplay`는 계산 가능 순수 상대이므로 `marker_tree_evidence_floor`와 `tree_late_marker`가 그대로 작동해 $1 - a < c/e(h)$, $\delta^j < a$인 마커 $h \in \mathrm{MarkerTree}$를 줍니다.
  - $\delta \le d$이면 `small_discount_marker_gain` + `liftMarker`(`τ ≤ μ/2`)가, $\delta > d$이고 감지되면 `detected_mixture_loss`([#L2673-L2778](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2673-L2778))가 기존 비교자로 마진 $\bar{\varepsilon}_G := \frac{1}{2}\min(a, p_0\tau) > 0$을 줍니다.
  - $\delta > d$이고 무감지이면 `undetected_safe_value`([#L1882-L2124](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1882-L2124))로 $F_s < 2\tau + 3a$인 반면, 계산 가능 상수 보안 정책 $C_{\mathrm{sec}} \equiv q$는 측도 사전(모든 미래 라운드가 총합 $1$로 발생하며 동시성 덕분에 매 라운드 기대 열보수 $\ge g$) 아래 $G.\mathrm{normalizedValue}\ P\ C_{\mathrm{sec}}\ \delta\ h \ge g$를 보장합니다. 따라서 $C_{\mathrm{sec}} - F_s > g - (2\tau + 3a) > \tau$이므로 `liftMarker`가 그대로 적용되어 계산 가능 비교자 $\rho$가 $\bar{\varepsilon}_G$ 이상 이깁니다.
  - **결과:** $\bar{\varepsilon}_G$는 **$\delta$와 $P$ 모두에 독립**이며, 도달 가능 이력 기준에서 광고된 **T2의 핵심 시험대(매칭 페니·RPS 포함 양수 보안가치 아클래스)는 이것으로 닫힙니다** `[inference]`. T2에서 여전히 열린 부분은 (i) 보수 행렬 $(0,1,0)$, $(1,0,0)$처럼 `(G1)–(G4)`를 만족하되 혼합 보안가치가 $0$인 게임(열 $2$가 전 행 $0$, $v=0, \gamma=1, \mu=1$, $M_1 = m_1 = 0$)과 (ii) `(G1)–(G4)` 없는 일반 MM 게임 확장입니다 `[inference]`.

---

### Objection 6 (`MAJOR — 문헌 지도의 양화사 혼동 및 미결 범위 과장`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. **Nachbar / Norman 인용 정정:** Nachbar (1997) 출판본 Remark 7이 이미 매칭 페니를 인내심 플레이어 논의에서 지목했고 `[verified: 06_Nachbar_출판본_CS검증_로그.md §3 L77]`, Nachbar (2005)의 정화 손실 $1/((1-\delta)\xi)$는 출판본 **Lemma 2**(2003 WP의 Lemma 5, Norman 2022 재진술 경유 확인)에 있습니다 `[verified: econ_learning_in_games.md Q1 L67-L71]`. 또한 Nachbar (2005) Theorem 1은 **2인 일관성(two-player consistency)** 진술이므로, 단일 플레이어(one-player) 불가능성 주장은 Theorem 1(2)의 직인이 아니라 해당 플레이어의 자기 보수 가정(MM)과 evil-twin(`Lemma 3(2)`) + 정화(`Lemma 2`) 구성의 적용으로 인용해야 합니다 `[verified: 01_문헌별_정리.md §3 L80; econ_learning_in_games.md Q1 L56-L70 + inference]`. Norman (2022) Prop 1은 optimizing learnability, MM*, 작은 $\lambda$를 가정하며 인내심 있는 $\delta$-독립 문제를 해결하지 않습니다 `[verified: econ_learning_in_games.md Q4 L179-L183]`.
  2. **T2 매칭 페니 칸 정정:** Objection 5의 수정 증명 덕분에, 매칭 페니(및 양수 보안가치 `(G1)–(G4)` 게임)에서 모든 계산 가능 결정론적 상대를 지배하는 측도 사전과 일반 계산 가능 정책($\Delta^0_1$)의 조합은(그 사전이 반사 오라클 완성으로 생성되었더라도 에이전트에게 $O$가 없으면) **모든 기하 할인에서 $\delta$-독립 균일 불가능(impossible)**입니다 `[inference]`. 결정론적 $X$-계산 가능 에이전트가 $X$-계산 가능 상대를 덮는 측도 사전을 마주할 때도 마찬가지입니다 `[inference]`.
  3. **$X \le_T O$ / $O \le_T X$ 범주 오류 및 $O$-추정 불가능성 오판:** 반사 오라클 $O$는 동률에서 무작위화하는 확률적 질의 인터페이스이지 튜링 차수의 집합이 아니므로 $X \le_T O$, $O \le_T \emptyset'$, `O-est. ≤_T X` 표기는 잘못입니다 `[inference]`. 또한 어떤 측도가 $O$-추정 가능하지 않다는 사실만으로는 최적 정책의 계산 가능성을 분류할 수 없습니다(예: 비-$O$-추정 가능 조건부를 갖더라도 상수 정책이 최적일 수 있음) `[inference]`.
- **수정 (`FIXED`):**
  `§4 Map`에서 (a) 매칭 페니/양수 보안가치 `(G1)–(G4)`를 `measure × computable × patient`, `measure × X-computable × patient`(포괄 시), `measure completed by O × computable × patient`에서 모두 **impossible ($\delta$-indep $\bar{\varepsilon}$)**으로 옮기고, `open (T2)`는 0-보안 `(G1)–(G4)`와 일반 MM 게임으로 좁힙니다 `[inference]`. (b) 튜링 부등식 $X \le_T O$ 등을 모두 삭제하고, **고정 측도 사전 $P$와 결정론적 $X$-에이전트**의 경계를 두 명시적 조건으로 재기술합니다:
  - $P$가 모든 $X$-계산 가능 결정론적 상대를 지배/포괄 ⇒ 매칭 페니에서 $\delta$-독립 **impossible**;
  - $P$의 조건부가 $X$로 추정 가능 ⇒ 계산 가능 할인 $\delta$에서 유효 지평선 절단(`LH18 Cor 22` / `Nachbar 1997 Remark 5` 논리)에 의해 결정론적 $X$-계산 가능 균일 $\varepsilon$-최적 정책 **possible** (따라서 매칭 페니에서는 같은 $(X, P)$에 대해 두 조건이 양립 불가) `[verified: 01_문헌별_정리.md §2 L44, §5 L134 + inference]`.
  (c) `measure × O-computable`의 비-$O$-추정 가능 측도는 "이외 임의 측도는 $O$-계산 가능 최적성 여부가 사전에 따라 다름(비-$O$-추정 가능성만으로 미분류)"으로 정정합니다 `[inference]`.

---

### Objection 7 (`MAJOR — Target 2는 기계 양화사를 명시해야 하며, 사전 선택판은 이미 증명이 있음`)
- **판정: `CONCEDED` & `FIXED`**
- **인정 (`CONCEDED`):**
  1. LTF16 Corollary 7은 반사 오라클 전체에 대한 전칭 양화사로 진술되지만, 그 대각화 논증은 **고정된 임의의 극한 계산 가능 반사 오라클 $O$**에 대해서도 유계 오차 정지 판정기를 배제합니다(유계 오차 판정기 $D^O$에 엄격 문턱 `O(D^O, n, 1/2)`을 적용하면 정확한 $0'$을 얻고, 극한 계산 가능 $O$의 질의 확률 $q = P(O(M^O, \varepsilon, 1/2) = 1)$을 $0'$으로 정밀도 $1/8$ 이내로 계산해 $q$ 기반 대각화 기계 $M^O$가 $P(M^O()=1) \in \{0, 1\}$로 자기 질의와 모순됨) `[verified: reflective_oracles_recent.md L33 + inference]`.
  2. 기존 Target 2 진술은 보편 기계 $U^O$에 대한 양화사(`∃ U^O` vs `∀ U^O`)가 모호했습니다. `TARGET-011`([011 Target.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/research/targets/011_halting_gadget_prior/Target.lean#L64-L74))과 Leike–Hutter (TCS 2018 Thm 25)처럼 **기계를 고르는(`∃ U^O`)** 판본은 심사위원이 제시한 구성으로 도달 가능 이력에서 즉시 증명됩니다 `[verified: 011 Target.lean#L64-L74; aixi_computability.md Q1 L55-L58 + inference]`.
- **수정 (`FIXED`):**
  1. `§5 Target 2`를 **Target 2a(기계 선택판 `∃ U^O` — PROVED)**와 **Target 2b(임의 기계판 `∀ U^O` — OPEN)**로 명시적으로 분리합니다 `[inference]`.
  2. **Target 2a(도달 가능 이력 버전) 증명 검산 반영:**
     매칭 페니($u(a,b)=\mathbf{1}_{a=b}$)에서 보편 원시 상대 혼합 $R$을 잡고, 선택된 adjunction-보편 접두 기계에서 `0000`(가중치 $1/16$)을 원시 해석기 $R$에, 접두 자유 분기 `{1, 01, 001, 0001}`(가중치 합 $1/2+1/4+1/8+1/16 = 15/16$)을 복사본 그룹에 배정합니다. 각 복사본은 첫 열 `0`이 나올 때까지 $R$의 원시 성분과 일치하고, 열 문자열 `1^n 0`인 이력 $h$에서 확률 $1/3$로 `0`을 내며, $2/3$ 분기에서는 프로그램 $n$이 정지할 때만 `1`을 내고 아니면 발산합니다. 그 다음 라운드부터는 플레이어가 일치시켰으면 그 열을 영원히 반복하고 빗나갔으면 즉시 종료합니다.
     - $h$까지 복사본과 $R$의 가능도가 일치하므로 $h$에서 복사본 그룹의 사후 몫은 정확히 $15/16$입니다.
     - 복사본 그룹에서 강제 첫 행동 `0`, `1`의 최적 가치는 **모든 $\delta \in [0, 1)$**에서 정확히 $1/3$과 $(2/3)\mathbf{1}_{\{n\text{ halts}\}}$입니다.
     - 전체 혼합에서 올바른 상수 정책은 틀린 첫 행동 이후 어떤 연속보다도 $\ge \min\bigl(\frac{15}{16}\cdot\frac{1}{3} - \frac{1}{16},\, \frac{15}{16}\cdot\frac{2}{3} - (\frac{15}{16}\cdot\frac{1}{3}+\frac{1}{16})\bigr) = \frac{1}{4}$만큼 이깁니다.
     - 따라서 균일 후회 $\le 1/16$인 $\pi \in \mathcal{P}^O_{\text{refl}}$는 임의의 도달 가능 $1^n 0$ 이력에서 올바른 행동에 확률 $\ge 3/4$을 주어야 합니다. $\pi$의 행동을 샘플링하면서 열 접두사 $1^n 0$을 먹이면 $R$의 보편성으로 증거 $>0$이고 확률 1로 $\pi$-도달 가능한 $h$를 얻으며, 여기서 다음 행동을 샘플링하면 유계 오차 $O$-정지 판정기를 얻어 고정 극한 계산 가능 $O$에 대한 LTF16 Cor 7 대각 논증과 모순됩니다 `[inference]`.
  3. **Target 3 (`T3FiniteStatementIn X`)**은 별도의 결정론적 상대화 결과로서 수학적 증명이 $X$로 그대로 옮겨짐을 유지하되, 일반 효과적 원시 사전($\Delta^0_1$) + 계산 가능 $\delta$에 대해서는 $0'$이 유한 결합 질량을 추정해 균일 $\varepsilon$-최적 계획을 계산할 수 있음(`LH18 Cor 22`류 대비)도 함께 명시합니다 `[verified: 01_문헌별_정리.md §5 L140 + inference]`.

---
---

# 개정된 진단 (Revised Diagnosis)

## 0. Verdict table

| item | survives relativization to O? (SURVIVES / BREAKS / UNCLEAR) | confidence % | one line |
|---|---|---:|---|
| Def 1 (computable π) | **BREAKS** | 95% | Lean의 단일 전·결정론 근사기 `approx` 요구는 붕괴(결정론 $O$-근사기가 있으면 `exists_pure_selector`로 결정론 선택자가 나와 Wyeth25 §8 대각 정책에 반박됨); 완성/a.s.-정지 기계의 확률 1 $O$-추정 가능성만 유지 `[verified: Computability.lean#L45-L51, L147-L201; Wyeth25 Thm 8–9 via search_web + inference]` |
| K simulates π | **BREAKS** | 95% | $\mathcal{P}^O_{\text{refl}}$이 Purity를 어겨 결정론적 `select` 불가(아래 $\delta=1/16$ 매칭 페니 반례); 확률적 $K^O$는 `MarkerTree` 양수 하한 $c>0$ 보장과 `historyMass ∈ {0,1}`·결정론적 재생을 상실 `[verified: 01_문헌별_정리.md §9 L229; FiniteGames.lean#L1256-L1307 + inference]` |
| detection/certified support | **BREAKS** (deterministic replay) / **UNCLEAR** (stochastic variant) | 85% | 단일 이력의 `detect`/`base`/`cert` 근사는 $O$-이진 탐색으로 확률 1 성립하나, `detect`의 동률 무작위화 시 `u.take i` 재평가 일관성이 깨지며 기존 결정론적 `detected_mixture_loss`는 사용 불가 `[verified: FiniteGames.lean#L1053-L1070, L2673-L2778 + inference]` |
| wrapper q (Def 2(ii)) | **BREAKS** (literal raw & general l.s.c. $w$) | 90% | 비정지 $p$의 완성은 코드 의존적이어서 원시 `eval (q++p) u = eval p (f u)`가 완성을 보존하지 못하고, LTF16 Cor 24 일반 l.s.c. $w$에는 고정 비율이 없음(단, 완성 정책의 전처리 닫힘과 설계된 코드 사전 위 a.s.-정지 샘플러-래퍼 비율은 성립) `[verified: Wyeth25 Thm 9, App C via search_web + inference]` |
| universality (Def 2(i)) | **UNCLEAR** (must be stipulated) | 90% | LTF16 Cor 24의 임의 l.s.c. $w$는 전 지지/지배를 자동 보장하지 않음; 별도 가정하거나 정규화 전지지 가중치(예: $w_i=2^{-i-1}$)·Wyeth25 Thm 20 지배 정책 $\zeta$를 쓰면 모든 $O$-계산 가능 상대 포함 `[verified: reflective_oracles_recent.md L114; 01_문헌별_정리.md §9 L223 + inference]` |
| termination = 0 / evidence | **BREAKS** | 95% | $O$-완성이 모든 반측도를 $\sum_b \bar{\lambda}^O_T(b\mid h)=1$인 측도로 바꾸어 `termination = 0`과 정지형 hell-twin을 제거(`finite_evidence_step` 대수 부등식 자체는 등호로 유지) `[verified: LTF16 §2.2 via search_web; reflective_oracles_recent.md L30 + inference]` |
| (G1) | **SURVIVES** | 90% | `counter_zero` 자체는 게임 $G$의 성질로 유지되며, 측도 모델에서도 마커 보수 $0$·낮은 $F_s$·소할인 분기 증명을 그대로 지배함(단, `termination = 0` 비대칭이 사라져 측도 틀에서는 보수 평행이동 불변성 복원) `[verified: FiniteGames.lean#L115, L1882-L2214 + inference]` |
| uniform optimality notion | **SURVIVES** | 95% | LTF16 Cor 24 / Wyeth25 Thm 18의 $\pi^*_\xi$는 모든 $\xi(h)>0$ 이력에서 후회 $0$인 정확 베이즈 최적 정책이므로, Theorem 4의 주관적 도달 이력 균일 기준과 정면 충돌 `[verified: reflective_oracles_recent.md L34, L41, L98]` |
| discounting | **SURVIVES** (for $0 < \delta < 1$) | 95% | 계산 가능한 $\delta \in (0, 1)$의 기하 할인($\gamma_t=\delta^{t-1}$, $\Gamma_t=\delta^{t-1}/(1-\delta) > 0$)은 LTF16 Assumption 17 및 Wyeth25 §6에 정확히 포함됨($\delta=0$은 $\Gamma_{t\ge 2}=0$이라 별도 정지형 근시안 문제) `[verified: reflective_oracles_recent.md L31, L97 + inference]` |
| ρ computable | **SURVIVES** | 90% | `C`·`C_sec`와 `forceAction π h r`은 $O$-계산 가능성 유지(`bestAct`만 동률 시 무작위화 위험), 더구나 LTF16 $\pi^*_\xi$는 비계산적 $\rho$에 대해서도 후회 $0$이므로 장애물이 아님 `[verified: reflective_oracles_recent.md L41 + inference]` |

---

## 1. Inventory

[FiniteGames.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean)의 `t3_finite_proof`([#L3419-L3442](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L3419-L3442))와 `utm_finite_dichotomy`([#L2808-L2975](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2808-L2975))에서 계산 가능성, 반측도 의미론, 접두 컴파일·보편성, $\rho$ 계산 가능성, (G1)–(G4)가 쓰이는 모든 지점은 다음과 같다 `[verified: FiniteGames.lean, Computability.lean, InitialBayes.lean]`.

1. **정책 계산 가능성 (Def 1, `Policy.Computable`)**:
   - [Computability.lean#L45-L51](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L45-L51): 총 계산 가능 **결정론** 함수 `approx`가 모든 `(h.encode, a, n)`에서 `2^(-n)` 오차로 확률을 근사.
   - `Policy.Computable.exists_pure_selector`([Computability.lean#L147-L201](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L147-L201)): `meetsThreshold (4*m)`로 결정론적 계산 가능 선택자 `select : Enc m n → Fin m`을 생성하여 $\pi(s(h)\mid h) \ge p_0 := \frac{1}{2m}$ 보장(Nachbar의 Purity 조건).
   - `exists_bucket_approx`([FiniteGames.lean#L870-L897](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L870-L897)) 및 `exists_computable_stage_tools`([#L899-L1049](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L899-L1049)): 유한 격자 `probabilityBucket`([#L807-L810](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L807-L810))을 통해 결정론적 계산 가능 함수 `detect`, `base`, `bestAct`, `bestOpp`와 인증 지지집합 `cert`를 생성.
   - `block_replay_computable`([#L1108-L1180](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1108-L1180)): `select`, `base`, `detect`, `bestAct`, `bestOpp`를 조합해 결정론적 계산 가능 상대 `blockReplay`([#L1063-L1070](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1063-L1070))를 구성.

2. **반측도 의미론 (`termination = 0` 및 증거 단조성)**:
   - `utmKernel`([#L74-L83](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L74-L83)): `U.eval p h.encode = Part.none`이면 모든 `b`에 `moveMass = 0`을 주어 결손 질량을 종료(보수 0)로 처리.
   - `utmKernel_historyMass_zero_or_one`([#L291-L307](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L291-L307)): 결정론적 부분 프로그램이므로 모든 이력의 가능도가 `{0, 1}`.
   - `finite_predictReal_sum_le`([#L431-L465](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L431-L465)) 및 `finite_evidence_step`([#L361-L429](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L361-L429)): $\sum_b \mathrm{predictReal}\;P\;h\;b \le 1$, $\sum_b e(\mathrm{child}\;h\;a\;b) \le e(h)$.
   - `finite_replay_transfer`([#L1359-L1597](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1359-L1597)): $S$ 위에서 $\beta A \le F \le \beta A + (1-\beta)(1-\delta^N)$ 전이; 결손 질량 포함 잔여 $(1-\beta)$의 보수를 $\le 1$로 상계. (또한 `undetected_safe_value` [#L1882-L2124](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1882-L2124), `small_discount_marker_gain` [#L2126-L2214](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2126-L2214), `detected_mixture_loss` [#L2673-L2778](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2673-L2778) 모두 추상 `FiniteSemimeasurePrior`에 대해 증명되어 측도 사전에서도 그대로 작동한다.)

3. **보편성 (Def 2(i)) 및 접두 컴파일 (Def 2(ii))**:
   - `U.universal` → `marker_tree_evidence_floor`([#L1256-L1307](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1256-L1307)): `blockReplay`를 `U.dom`의 한 프로그램 $p$에 실어 $c := \inf_{\mathrm{MarkerTree}} e \ge w_p > 0$ 확보; `tree_late_marker`([#L1309-L1357](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1309-L1357))로 $1 - a < c/e(h)$와 $\delta^j < a$를 만족하는 마커 $h$ 추출.
   - `finiteMarkerCut`([#L1601-L1605](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1601-L1605)), `finiteMarkerCut_computable`([#L1607-L1656](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1607-L1656)), `U.prefixCompile`([#L3423-L3424](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L3423-L3424)): 보수 $>0$인 첫 제곱수 마커 직전으로 자르는 고정 접두 $q$ 확보($\lambda = 2^{-|q|}$).
   - `utm_wrapped_safe_child`([#L1708-L1751](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1708-L1751)) 및 `utm_wrapped_marker_value_lower`([#L1794-L1880](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1794-L1880)): $h_{\text{safe}}$와 일관된(`historyMass = 1`) 모든 프로그램 $p$의 $q\mathbin{++}p$ 복사본이 $h$ 이후 `(rStar, c(s))` 뒤에도 계속 $c(s)$를 출력함을 이용해 $W^C_\delta(h) \ge \lambda\mu\frac{e(h_{\text{safe}})}{e(h)}$ 증명(이탈 뒤 발산하는 hell-twin 우회).

4. **게임 가정 (G1)–(G4) (`RewardableZeroCounterGame`, `finite_game_floors` [#L2780-L2806](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2780-L2806))**:
   - **(G1)** `counter_zero`([#L115](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L115)): (a) `exists_computable_stage_tools`([#L1023](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1023))에서 `detect = false`일 때 `stageReward G π h (base) ≤ 2τ + a` 보장(`undetected_safe_value`); (b) `marker_tree_invariants`([#L1215](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1215))에서 `markerClean` 보장(`finiteMarkerCut_prefix` [#L1670](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1670)); (c) `small_discount_marker_gain`([#L2180](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2180))에서 `forceAction π h s`의 $b_0=c(s)$ 보수를 $0$으로 억제.
   - **(G2)** `counter_best_pos`([#L117](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L117)): $\mu > 0$ 하계 추출; `small_discount_marker_gain`([#L2175](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2175)) 및 `utm_wrapped_marker_value_lower`([#L1823](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1823))에서 $r^*$의 지속 보상 $\ge \mu$ 및 `finiteMarkerCut_after_pos`([#L1683](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1683)) 발동 조건($>0$) 제공.
   - **(G3)** `stageCap_bound`([#L120-L121](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L120-L121)): `exists_computable_stage_tools`([#L1032-L1035](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1032-L1035))에서 `stageReward G π w (base) ≤ v + a` 보장(`detected_replay_gain` 처벌 분기 상계 [#L2372-L2403](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2372-L2403)).
   - **(G4)** `row_rewardable`([#L125](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L125)): `exists_computable_stage_tools`([#L1044-L1049](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1044-L1049))에서 정렬 경로상 `payoff bestAct bestOpp ≥ v + γ` 보장(`detected_replay_gain` [#L2404-L2424](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2404-L2424)).

5. **비교자 $\rho$의 계산 가능성**:
   - `liftMarker`([#L2917-L2937](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2917-L2937)): `Policy.computable_pure`로 상수 정책 `C := fun _ => PMF.pure rStar`([#L2921](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2921)), [InitialBayes.lean#L170-L189](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Semimeasure/InitialBayes.lean#L170-L189)의 `forceAction_computable`로 `forceAction π h r`([#L2923](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2923)) 생성(`normalized_first_action` [#L741-L802](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L741-L802)로 $\pi$와 비교).
   - 감지 분기([#L2954](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2954)): `Policy.computable_pure bestAct hact`.

---

## 2. The break point(s)

[FiniteGames.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean)을 LTF16/Wyeth25의 동시 게임 설정과 비교하려면 먼저 모델 인터페이스를 맞춰야 한다. LTF16 (`Def 18`, `§3.2`, `Prop 20`, `Thm 22`, `Cor 24`)은 현재 행동에 의존하는 일반 환경 클래스 $\mathcal{M}^O_{\text{refl}}$ 위에서 성립하므로, 동시 이동 게임과 비교하려면 완성된 과거 이력에서 상대 수 $b$를 추출하고 알려진 보수표 `G.payoff`로부터 지각 `(b, G.payoff a b)`를 계산하는 환경으로 임베딩해야 한다(Wyeth25 `§7`, `Thm 15, 18, 20`이 정확히 이 알려진 게임의 상대-정책 모델과 지배 정책 $\zeta$를 제공한다; 정규화·균일 l.s.c. 가중치 $w_i = 2^{-i-1}$ 위 기각 샘플링은 문자 그대로의 베이즈 사후분포를 주며, 결손 가중치에서는 각주 9의 완성된 지배 정책이 된다) `[verified: reflective_oracles_recent.md L30-L43, L114; 01_문헌별_정리.md §9 L220-L225 + inference]`.

이 설정에서 `0 < δ < 1`(LTF16 Assumption 17: $\Gamma_t = \delta^{t-1}/(1-\delta) > 0$)이면 LTF16 Cor 24 및 Wyeth25 Thm 18이 모든 $\xi$-양수 이력에서 후회 0인 $O$-계산 가능 베이즈 최적 정책 $\pi^*_\xi$를 준다 `[verified: reflective_oracles_recent.md L31, L41, L98]`. 상대화된 `t3_finite_proof`는 **가장 먼저 `Policy.Computable`과 `exists_pure_selector` 단계에서 붕괴**하고(소할인 $\delta = 1/16$에서 즉시 발현), 그 뒤 **원시 `prefixCompile` 및 비정지 `termination = 0` 의미론**에서 별도의 파단이 일어난다 `[inference]`.

### 파단점 1 (근본적 · 최우선 파단점): Def 1의 결정론성 실패와 `exists_pure_selector` / `K simulates π` 붕괴
`utm_finite_dichotomy`는 작은 할인($\delta \le \mu/8$, 예: $\delta = 1/16$)일 때 `finiteMarkerCut`, `prefixCompile`, `detected_mixture_loss`를 전혀 쓰지 않고 **오직** `exists_pure_selector`, `marker_tree_evidence_floor`, `tree_late_marker`, `small_discount_marker_gain`, `liftMarker`만으로 모순을 낸다 `[verified: FiniteGames.lean#L2943-L2947]`. 따라서 $\delta = 1/16$인 매칭 페니(LTF16 Assumption 17 충족)에서도 LTF16 Cor 24 / Wyeth25 Thm 18과 충돌하지 않으려면 이 단계가 먼저 깨져야 한다 `[inference]`.

- **보편적 반례 (Def 1 / `exists_pure_selector`의 직접 실패):**
  Lean의 `Policy.Computable`은 총 결정론적 근사기 `approx`를 요구하고, `exists_pure_selector`는 그로부터 결정론적 순수 선택자 `select`를 만든다 `[verified: Computability.lean#L45-L51, L147-L201]`. 만약 모든 $\pi \in \mathcal{P}^O_{\text{refl}}$이 결정론적 $O$-계산 가능 근사기 `approx`를 갖는다면, 고정 정밀도 $\arg\max$(`meetsThreshold (4*m)`)로 모든 $\pi \in \mathcal{P}^O_{\text{refl}}$에 대해 결정론적 $O$-계산 가능 선택자 `select`가 존재하게 된다. 그러나 Wyeth25 §8의 대각 정책 $\pi_{\text{diag}}(\text{\ae}_{<t}) = 1 - \mathrm{flip}(O_1(T_t, \text{\ae}_{<t}, 1/2))$은(완성된 선택자에 대해서는 Wyeth25 Thm 9가 주는 거의 확실히 정지하는 $O$-샘플러를 $T_t$로 두고 대각화해) 모든 결정론적 $O$-선택자의 행동에 확률 $0$을 주어 Purity를 깬다 `[verified: Wyeth25 Thm 9 via search_web; 01_문헌별_정리.md §9 L229 + inference]`. 즉, **결정론적 Def 1과 `exists_pure_selector`는 특정 $\pi^*_\xi$의 무작위화 지점을 추적할 필요도 없이 이미 반사 클래스 전체에서 거짓**이다 `[inference]`.
- **실제 베이즈 최적 정책 $\pi^*_\xi$ 위에서의 붕괴 증명 ($\delta = 1/16$ 매칭 페니):**
  $u(a,b) = \mathbf{1}_{a=b}$ ($m=n=2, c(a)=1-a, \mu=1$), $\delta = 1/16 \le \mu/8$과 모든 $O$-계산 가능 동시 상대 정책을 지배하는 동시 측도 사전 $P$(예: Wyeth25 Thm 20의 지배 혼합 또는 $w_i = 2^{-i-1}$ 혼합)를 잡자. 그 반사 베이즈 최적 정책 $\pi^*_\xi$는 모든 $P$-양수 이력에서 후회 $0$이다 `[verified: reflective_oracles_recent.md L41, L98]`. 만약 $\pi^*_\xi$가 확률 하한 $p_0 = 1/4$을 만족하는 결정론적 $O$-계산 가능 선택자 `select`를 가졌다면:
  1. `move(h) := counterMove(select(h.encode))`는 결정론적 $O$-계산 가능 동시 상대이므로 지배 조건에 의해 $\mathrm{MarkerTree}$ 위에서 $c := \inf_{\mathrm{MarkerTree}} e \ge c_K > 0$인 하한을 얻는다 (`c/e(h) > 1-a`는 $P(K\mid h)$가 아니라 선택된 안전 자식 `safe ∈ MarkerTree`의 예측 확률 `predictReal P h (move h) = e(safe)/e(h)`의 하계다 `[verified: FiniteGames.lean#L1281-L1307, L2148-L2165]`).
  2. `tree_late_marker`로 $1 - a < c/e(h)$인 마커 $h$가 존재하고, `small_discount_marker_gain`([#L2126-L2214](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2126-L2214))과 `liftMarker`([#L2917-L2937](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2917-L2937))가 측도 사전 $P$에도 그대로 적용되어 $h$에서 엄격히 더 나은 이탈 정책이 존재한다(이득 $> 1/8$).
  이는 $\pi^*_\xi$의 정확 최적성에 모순이므로, **$\pi^*_\xi$ 자체가 결정론적 반사 선택자를 가질 수 없다** `[inference]`.
- **확률적 $K^O$로 대체할 때의 연쇄 붕괴:**
  $O$-이진 탐색으로 얻은 확률적 선택자·확률적 `detect`를 쓰는 $K^O$를 허용하면, 기존 결정론적 `blockReplay` 증명의 모든 기반이 무너진다: (i) $K^O$가 동률에서 무작위화하면 `historyMass ∈ {0,1}`이 깨지고 `marker_tree_evidence_floor`의 **트리 전체 양수 하한 $c > 0$ 보장**을 잃는다(비록 1회 무작위화 뒤 결정론적 플레이나 다른 혼합 성분이 증거를 지탱해 $c$가 항상 $0$이 되지는 않더라도 보장이 사라진다), (ii) 확률적 `detect`를 `u.take i`마다 재평가할 때의 일관성이 구현에 따라 깨질 수 있어 기존 결정론적 `detected_block_rules` / `detected_mixture_loss`([#L2218-L2778](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L2218-L2778))를 쓸 수 없다 `[inference]`.

### 파단점 2 ($\delta > d$, 미감지 분기): 원시 `Def 2(ii)`의 코드 의존적 붕괴와 `termination = 0` 소멸(전처리 닫힘과의 구분)
1. **완성에 의한 `termination = 0` 소멸:** $O$-완성 $\bar{\lambda}^O_T$는 모든 비정지 결손 질량을 $\sum_b \bar{\lambda}^O_T(b\mid h) = 1$이 되도록 배분해 정지형 hell-twin(장애물 1)을 없앤다 `[verified: LTF16 §2.2 via search_web; reflective_oracles_recent.md L30]`.
2. **원시 `prefixCompile` (`Def 2(ii)`) vs 전처리 닫힘 vs 가중치 비율:**
   - **문자 그대로의 원시 컴파일(BREAKS):** `eval (q ++ p) u = eval p (f u)`가 원시 pTM 위에서 성립해도, 비정지 프로그램의 $O$-완성은 **코드 의존적**이다(Wyeth25 Appendix C의 부분 오라클 확장 논증은 오라클 없는 항상-발산 기계 둘에게 서로 다른 완성을 부여하는 것을 허용한다 `[verified: Wyeth25 App C via search_web; reflective_oracles_recent.md L120 + inference]`). 따라서 `q ++ p`의 완성 $\bar{\lambda}^O_{q++p}(\cdot\mid u)$가 $\bar{\lambda}^O_p(\cdot\mid f(u))$와 같다는 보장이 깨진다 `[inference]`.
   - **전처리 닫힘(SURVIVES) 및 샘플러-래퍼:** 반면 이미 완성된 정책 $\nu = \bar{\lambda}^O_p \in \mathcal{M}^O_{\text{refl}}$에서 출발하면 Wyeth25 Thm 9가 주는 **거의 확실히 정지하는 $O$-샘플러** $S_p$를 $f(u)$에 실행해 $\nu \circ f \in \mathcal{M}^O_{\text{refl}}$을 얻으므로 계산 가능 전처리 닫힘은 살아남는다 `[verified: Wyeth25 Thm 9 via search_web + inference]`.
   - **가중치 비율과 증명 형태:** LTF16 Cor 24의 임의 l.s.c. $w$나 Wyeth25 Thm 20의 상대별 지배 상수는 고정 가중치 비율 $\lambda > 0$을 주지 않는다(비율 없이 클래스 공통 마진이 거짓임은 `B_revised.md` §1의 $w_q$ 반례 `[verified: B_revised.md#L65-L68, L121-L125]`로 확인됨). 단, $p$를 먼저 정규 $O$-완성 샘플러 $S_p$로 감싼 뒤 $f(u)$를 실행하는 **샘플러-래퍼**를 특별히 설계된 코드 사전에 넣으면 고정 비율 $2^{-|q_f|}$ 자체는 복구할 수 있으나, 그 경우에도 [FiniteGames.lean#L1794-L1880](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L1794-L1880)의 `historyMass = 1` 합 증명을 확률적 성분의 가능도 가중 논증으로 전면 재작성해야 한다 `[inference]`.

---

## 3. Verdicts on H5 and B

### H5 판정: 약한 수치 근사 가설로서는 **거짓(REFUTED)**, Lean의 결정론적 Def 1에 대해서는 **참(CONFIRMED — BREAKS)**
- **확률 1 수치 근사($O$-estimability)는 유지됨:** 완성된 $\pi = \bar{\lambda}^O_T \in \mathcal{P}^O_{\text{refl}}$에 대해 Wyeth25 Thm 9가 주는 거의 확실히 정지하는 $O$-샘플러 $S_\pi$ 위에서 $k+1$단계 이진 탐색 $m_t = (l_t+u_t)/2$로 $O(S_\pi, h, m_t)$를 질의하면, 동률 $q = m_t$에서도 어느 답이든 참 확률 $q := \pi(a\mid h)$가 구간 $[l_t, u_t]$ 안에 남으므로 **확률 1로** $|\hat{p} - q| \le 2^{-(k+2)} < 2^{-k}$인 근사를 얻는다(단, 원시 비정지 기계에 이진 탐색을 돌리면 원시 확률이 아니라 완성 측도를 추정한다) `[verified: Wyeth25 Thm 8–9 via search_web; LTF16 §2.2 via search_web + inference]`.
- **진짜 붕괴 지점(결정론적 Def 1 실패):** 위 이진 탐색 근사기는 $O$의 동률에서 **무작위화**되어 실행마다 다른 근사값을 낼 수 있다. 반면 Lean의 Def 1(`Policy.Computable`)이 요구하는 단일 결정론적 근사 함수가 모든 $\pi \in \mathcal{P}^O_{\text{refl}}$에 대해 존재한다면 `exists_pure_selector`가 모든 $\pi$에 대한 결정론적 $O$-선택자를 낳아 Wyeth25 §8의 대각 정책 $\pi_{\text{diag}}$와 모순된다 `[verified: Computability.lean#L45-L51, L147-L201; 01_문헌별_정리.md §9 L229 + inference]`. 따라서 H5의 결정론적 버전이 참이며, 이는 $\pi^*_\xi$를 보기도 전에 Lean의 제1 단계를 깨뜨린다 `[inference]`.

### B 판정: **부분 확인(PARTIALLY CONFIRMED) — 단독 설명으로는 불충분(INCOMPLETE)**
- **가설 B가 설명하는 부분:** $O$-완성은 `termination = 0` 시맨틱스를 제거해 정지형 hell-twin을 없애고(측도 모델에서는 매칭 페니의 살아 있는 상대도 고정 반복 이탈 $r^*$만 0으로 막을 뿐 새로운 공정 동전 무작위화 비교자까지 0으로 막지 못한다), 비정지 원시 프로그램 위에서 `prefixCompile`이 완성 측도로 이행하는 것을 깬다 `[verified: LTF16 §2.2 via search_web + inference]`.
- **가설 B만으로는 불가능/가능 갈림을 설명할 수 없는 결정적 반증 (3가지):**
  1. **양수 보안가치 T2의 닫힘 (Objection 5 수리):** 매칭 페니($g = 1/2$)와 모든 양수 보안가치 `RewardableZeroCounterGame`에서는 **측도 믿음(완성된 믿음) + 일반 계산 가능 정책**에서도 $\delta$와 $P$에 모두 독립적인 균일 불가능성이 성립한다(§5 또는 Objection 5의 $C_{\mathrm{sec}} \equiv q$ 증명) `[inference]`. 또한 `(G1)`은 완성 뒤에도 마커 보수와 소할인 반증을 여전히 통제한다 `[verified: FiniteGames.lean#L1882-L2214]`. 따라서 **측도 완성만으로는 $\delta = 1/16$ 매칭 페니의 LTF16 가능성이 나오지 않는다** `[inference]`.
  2. **LTF16/Wyeth25 원문의 명시적 증언:** Wyeth25 Thm 18은 이미 완성된 $O$-estimable **측도**에서도 값 근사만으로는 동률 판정이 안 되어 *"Instead we need to take advantage of $O$ access again"*라고 명시하고 `[verified: reflective_oracles_recent.md L98]`, §8은 $\mathcal{P}^O_{\text{refl}}$이 **Purity 위반**으로 Nachbar를 피한다고 밝힌다 `[verified: reflective_oracles_recent.md L102-L103]`.
  3. **묘지(cemetery) 상태 환원:** 만약 어떤 부분확률(반측도) 커널이 *이미* $O$-estimable하다면, 결손 질량을 흡수 상태(보수 $0$의 명시적 묘지 관측 $\dagger$)에 그대로 배정해 측도로 읽을 수 있으므로 계획(planning) 자체가 $O$에 의한 결손 질량의 임의 재분배를 요구하지 않는다 `[inference]`.
- **반사 오라클 $O$의 진짜 역할 요약:** (1) 원시 비정지 $O$-pTM들을 유효 열거 가능한 $O$-estimable 측도 클래스 $\mathcal{M}^O_{\text{refl}}$로 완성해 지배 믿음 $\zeta$를 구축하는 것(즉, **비정지 반측도의 미계산적 결손 질량을 $O$-estimable 확률로 바꾸는 것**, 가설 B), 그리고 (2) **정확 동률에서 반사적으로 무작위화해 Purity를 깨는 것**(Wyeth25 §8·Thm 18, H5의 결정론적 버전)이다 `[verified: reflective_oracles_recent.md L98, L102-L103 + inference]`. 따라서 T2의 핵심 시험대였던 **매칭 페니 × 측도 믿음 × 계산 가능 무작위 정책 × 인내심 $\delta$**는 이미 **불가능**으로 닫히며, T2에서 열린 부분은 0-보안 `(G1)–(G4)` 게임과 일반 MM 단독 클래스로 좁혀진다 `[inference]`.

---

## 4. Map

아래 표는 **매칭 페니(및 양수 보안가치 `RewardableZeroCounterGame`)**와 일반 MM 게임을 구분하여, 고정 전지지/지배 사전과 균일(주관적 도달 가능 이력 전체) $\varepsilon$-베이즈 최적 에이전트의 존재 가능성을 정리한다.

| beliefs | agents | myopic (small $\delta$) | patient (all $\delta \in [0,1)$) | source / argument |
|---|---|---|---|---|
| **semimeasure** | **computable** ($\Delta^0_1$) | **impossible** | **impossible** | $\delta$-독립 $\bar{\varepsilon}$ 불가능 `[verified: FiniteGames.lean `t3_finite_proof` #L3419]` (단 비율 없는 임의 양수 가중치의 사전별 마진은 `open` `[verified: B_revised.md §0]`) |
| **semimeasure** | **$X$-computable** (Turing oracle $X$) | **impossible** (vs $P_{U^X}$) | **impossible** (vs $P_{U^X}$) | $X$-상대화 보편 반측도 사전 $P_{U^X}$에서는 `t3_finite_proof` 전 단계가 그대로 상대화됨 (`X` 결정론으로 Purity 유지) `[inference]` *(고정 $\Delta^0_1$ 원시 사전에서는 $0'$이 유한 결합 질량을 추정해 계산 가능 할인에서 균일 $\varepsilon$-최적 **possible** `[verified: 01_문헌별_정리.md §5 L140 + inference]`)* |
| **semimeasure** | **$O$-computable** (reflective $O$) | **impossible** ($\exists U^O$, limit-comp $O$) / **open** ($\forall U^O$) | **impossible** ($\exists U^O$, limit-comp $O$) / **open** ($\forall U^O$) | 선택된 adjunction-보편 기계 $U^O$와 고정 극한 계산 가능 $O$에서는 $1^n 0$ 정지 가젯(`1/16 : 15/16`)으로 전 $\delta$ 불가능(§5 Target 2a) `[inference]`; 임의 $U^O$ 전체(`∀ U^O`)는 Purity 실패로 `t3_finite_proof`가 막혀 **open** `[inference]` |
| **measure** | **computable** ($\Delta^0_1$) | **impossible** | **impossible** (pos-sec `RewardableZeroCounterGame`, incl. MP) / **open** (zero-sec `(G1)–(G4)`, general MM: $\delta$-indep $\bar{\varepsilon}$) | 근시안: Nachbar 1997 Prop 5 `[verified: 01_문헌별_정리.md §2]`. 인내심: 양수 보안가치 게임(매칭 페니·RPS)은 $C_{\mathrm{sec}}$ 복구로 $\delta,P$-독립 **impossible** `[inference]`; 일반 MM은 단일 플레이어 evil-twin(`Lemma 3(2)`)+정화(`Lemma 2`)로 $\varepsilon \propto 1-\delta$ 불가능 `[verified: econ_learning_in_games.md Q1 L67-L71 + inference]`, $\delta$-독립 $\bar{\varepsilon}$와 0-보안은 **open (T2)** `[inference]` |
| **measure** | **$X$-computable** (Turing oracle $X$) | **impossible** (if $P$ covers det. $X$-comp.) / **possible** (if $P$ cond. $X$-est., comp. $\delta$) | **impossible** in MP (if $P$ covers det. $X$-comp.) / **possible** (if $P$ cond. $X$-est., comp. $\delta$) | $X$-계산 가능 정책 집합이 $X$의 결정론성으로 Purity를 유지하므로, $P$가 모든 $X$-계산 가능 결정론 상대를 덮으면 매칭 페니에서 $\delta$-독립 **impossible**; 반대로 고정 $P$의 조건부가 $X$-추정 가능하면 유한 지평 절단으로 균일 $\varepsilon$-최적 **possible**(매칭 페니에서 양자 양립 불가) `[verified: 01_문헌별_정리.md §5 L134 + inference]` |
| **measure** | **$O$-computable** (reflective $O$) | **possible** ($O$-estimable $\xi$) / **depends on $P$** (non-$O$-est.) | **possible** ($O$-estimable $\xi$) / **depends on $P$** (non-$O$-est.) | 조건부가 $O$-estimable인 측도(및 추정 가능 $\Gamma_t$)에서는 Wyeth25 Thm 18로 정확 최적 $\pi^*_\xi \in \mathcal{P}^O_{\text{refl}}$ 존재(Purity 위반); $O$-추정 불가능성 자체만으로는 최적 정책 존재 여부를 분류하지 못함 `[verified: Wyeth25 Thm 18 via reflective_oracles_recent.md L98 + inference]` |
| **measure completed by $O$** | **computable** ($\Delta^0_1$) | **impossible** | **impossible** (pos-sec `RewardableZeroCounterGame`, incl. MP) / **open** (zero-sec, general MM $\delta$-indep) | $\xi^O$는 모든 $\Delta^0_1$ 상대를 포함하므로(Wyeth25 Thm 28) `[verified: reflective_oracles_recent.md L118]` 에이전트에게 $O$가 없으면 위 `measure × computable`과 동일: 매칭 페니에서는 $\delta$-독립 **impossible** `[inference]` |
| **measure completed by $O$** | **$X$-computable** (Turing oracle $X$) | **impossible** (if $P$ covers det. $X$-comp.) / **possible** (if $P$ cond. $X$-est., comp. $\delta$) | **impossible** in MP (if $P$ covers det. $X$-comp.) / **possible** (if $P$ cond. $X$-est., comp. $\delta$) | $O$가 극한 계산 가능하고 정규화 가중치를 쓰면 $\xi^O$의 조건부는 $\Delta^0_2$이므로(Wyeth25 Thm 28) `[verified: reflective_oracles_recent.md L118]` $X=\emptyset'$은 $\xi^O$의 조건부를 추정해 균일 $\varepsilon$-최적 **possible**; 반면 $P$가 모든 결정론적 $X$-계산 가능 상대를 덮으면 매칭 페니에서 $\delta$-독립 **impossible** `[inference]` |
| **measure completed by $O$** | **$O$-computable** (reflective $O$) | **possible** | **possible** | **LTF16 Theorem 22 & Corollary 24**, **Wyeth25 Theorem 18 & 20**: 정규화 가중치(또는 지배 정책 $\zeta$)와 계산 가능 할인 $0<\delta<1$에서 정확 베이즈 최적 정책이 $O$-계산 가능(후회 0) `[verified: reflective_oracles_recent.md L34, L41, L98]` |

---

## 5. Next targets

남은 진짜 경계인 **(1) 잔여 T2(0-보안 `(G1)–(G4)` 및 일반 MM 측도판)**, **(2) 비완성 $O$-반측도판(기계 선택판 증명 요약 + 임의 기계판 미결 진술)**, **(3) Task 3A(튜링 오라클 $X$ 상대화)**에 대한 정밀한 정리 진술이다.

### Target 1 (잔여 T2 — 0-보안 `(G1)–(G4)` 및 일반 MM 측도 사전에서의 $\delta$-독립 여부)
*(주: 매칭 페니와 모든 양수 보안가치 `RewardableZeroCounterGame`의 측도판은 §3·Objection 5의 $C_{\mathrm{sec}} \equiv q$ 증명으로 이미 $\delta, P$-독립 **불가능**이 확정되었다 `[inference]`.)*

> **Statement (Residual-T2-Fixed-Measure):**
> Let $m, n \ge 1$ and let $G$ be either (a) a zero-security `RewardableZeroCounterGame m n` (such as rows $(0,1,0)$, $(1,0,0)$ with $v=0, \gamma=1, \mu=1$), or (b) an arbitrary finite game satisfying Nachbar's MM condition ($M_1 < m_1$) without `(G1)–(G4)`. Let $P = \sum_i w_i \nu_i$ be any fixed simultaneous probability-measure prior giving every computable deterministic opponent positive weight (or history-wise multiplicative domination). Does there exist $\bar{\varepsilon}_{P,G} > 0$ such that for all $\delta \in [0, 1)$ and all computable randomized policies $\pi$, there exist a history $h$ and computable $\rho$ with $\pi.\mathrm{historyMass}(h) > 0$, $G.\mathrm{evidence}(P, h) > 0$, and $(1-\delta)V^P_\delta(\pi, h) + \bar{\varepsilon}_{P,G} < (1-\delta)V^P_\delta(\rho, h)$?

- **비고 및 예상 판정:**
  - **(a) 0-보안 `(G1)–(G4)`** 및 **(b) 일반 MM 단독** 모두 **OPEN (약 55% vs 45%)**: `B_revised.md` §3의 $4\times 2$ 지지-변동 반례가 보여주듯 `(G4)`나 `C_sec`가 빠지면 현 증명 전략이 직접 막히며, 정화 손실 $1/(1-\delta)$를 우회할지 타이트 반례가 나올지가 Nachbar 2005 Lemma 2와 1997 Remark 7의 남은 핵심 경계다 `[verified: B_revised.md §3 L180-L181; econ_learning_in_games.md Q1 L78-L82 + inference]`.

### Target 2 ($O$-완성 필요성: 비완성 $O$-반측도 사전에서의 $O$-에이전트)
양화사를 명확히 분리하여 두 진술로 나눈다 `[inference]`.

- **Target 2a (기계 선택판 `∃ U^O` — PROVED):**
  > For every fixed limit-computable reflective oracle $O$ (LTF16 Thm 6), there exists an adjunction-universal prefix-free machine $U^O$ over raw partial $O$-pTMs (with uncompleted semimeasure prior $P_{U^O}$ and `termination = 0`) such that on Matching Pennies $G_{\text{MP}}$, for $\bar{\varepsilon} = 1/16$, every computable $\delta \in [0, 1)$, and every $O$-computable policy $\pi \in \mathcal{P}^O_{\text{refl}}$, there exist a history $h$ ($\pi.\mathrm{historyMass}(h) > 0 \land G_{\text{MP}}.\mathrm{evidence}(P_{U^O}, h) > 0$) and $\rho$ with $(1-\delta)V^{P_{U^O}}_\delta(\pi, h) + \bar{\varepsilon} < (1-\delta)V^{P_{U^O}}_\delta(\rho, h)$.
  - **판정: TRUE (종이 증명 완료, 100%)** — Objection 7에 검증한 `0000` ($1/16$) + `{1, 01, 001, 0001}` ($15/16$) 복사본 및 $1^n 0$ 정지 가젯 구성이 모든 $\delta$에서 격차 $\ge 1/4$를 주며, 후회 $\le 1/16$이면 $\pi$가 유계 오차 $O$-정지 판정기를 유도해 고정 극한 계산 가능 $O$에 대한 LTF16 Cor 7 대각 논증과 모순된다 `[verified: reflective_oracles_recent.md L33 + inference]`.

- **Target 2b (임의 기계판 `∀ U^O` — OPEN):**
  > Let $O$ be a limit-computable reflective oracle and let $U^O$ be **any** prefix-free universal machine over raw partial $O$-pTMs satisfying `Def 2(i)–(ii)` on raw programs (inducing the uncompleted semimeasure prior $P_{U^O}$ with `termination = 0`). On Matching Pennies $G_{\text{MP}}$, does there exist $\bar{\varepsilon}_{U^O} > 0$ such that for every computable $\delta \in [0, 1)$ and every $\pi \in \mathcal{P}^O_{\text{refl}}$, uniform $\bar{\varepsilon}_{U^O}$-optimality fails at some reachable history?
  - **판정: OPEN (약 60%)** — `exists_pure_selector`가 Purity 위반으로 깨지므로 `t3_finite_proof`가 막히고, 임의의 원시 보편 혼합 $P_{U^O}$에서 가치 정보가 어떻게 노출되는지가 미결이다 `[inference]`.

### Target 3 (Task 3A — 임의의 결정론적 튜링 오라클 $X$로의 Theorem 4 상대화)
> **Statement (`T3FiniteStatementIn X`):**
> For every deterministic Turing oracle $X : \mathbb{N} \to \mathrm{Bool}$, every $m, n \ge 1$, and every $X$-relativized prefix-free universal machine $U^X : \mathrm{FinitePrefixFreeUTM}^X\;m\;n$ (whose `universal` and `prefixCompile` hold for `ComputableIn {X}`), there exists $\mathrm{kraft} : \mathrm{PrefixFreeKraft}\;U^X.\mathrm{dom}$ such that for every $G : \mathrm{RewardableZeroCounterGame}\;m\;n$, there exists $\varepsilon > 0$ such that for every $\delta \in [0, 1)$ and every $X$-computable randomized policy $\pi$ (`Policy.ComputableIn {X} π`), there exist $h : \mathrm{History}\;(\mathrm{Fin}\;m)\;(\mathrm{Fin}\;n)$ and an $X$-computable policy $\rho$ with $0 < \pi.\mathrm{historyMass}\;h$, $0 < G.\mathrm{evidence}\;(P_{U^X})\;h$, and $G.\mathrm{normalizedValue}\;P_{U^X}\;\pi\;\delta\;h + \varepsilon < G.\mathrm{normalizedValue}\;P_{U^X}\;\rho\;\delta\;h$.

- **예상 판정 및 확신도:** **TRUE, 98%** `[inference]`.
- **왜 상대화되는가 / 경계 및 Lean 형식화 장애:**
  1. **수학적 비장애성:** $X$는 결정론적 오라클이므로 `Policy.ComputableIn {X}`의 `approx^X`가 결정론적이며 `exists_pure_selector`도 결정론적 선택자 `select^X`를 준다(Purity 유지). `blockReplay^X` 역시 결정론적 `0/1` 성분으로 `historyMass ∈ {0,1}`을 보존하고, `finiteMarkerCut`은 $\Delta^0_1$이라 $X$와 무관하게 `U^X.prefixCompile`과 `forceAction_computable`이 그대로 성립한다 `[inference]`.
  2. **사전 상대화의 필수성:** $U$와 $P_U$를 $\Delta^0_1$으로 고정한 채 에이전트만 $X \ge_T \emptyset'$로 올리면, $0'$이 원시 프로그램의 정지 여부를 판정해 유한 지평 결합 질량을 추정하고 계산 가능 할인 $\delta$에서 균일 $\varepsilon$-최적 정책을 계산할 수 있으므로 거짓이 된다(LH15/18 Cor 22류와 대비) `[verified: 01_문헌별_정리.md §5 L140 + inference]`.
  3. **확률적/반사 오라클과의 경계:** 반사 오라클 $O$는 동률에서 무작위화해 Purity와 `{0,1}` 가능도를 깨뜨리지만, 결정론적 튜링 오라클 $X$에는 이 장애가 없다 `[inference]`.
  4. **Lean 4 형식화 현황:** Mathlib v4.36.0의 [RecursiveIn.lean#L61-L103](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/.lake/packages/mathlib/Mathlib/Computability/RecursiveIn.lean#L61-L103)과 [TuringDegree.lean#L44-L45](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/.lake/packages/mathlib/Mathlib/Computability/TuringDegree.lean#L44-L45)에 `RecursiveIn`, `ComputableIn`, `ComputableIn₂`, `TuringReducible`이 존재한다 `[verified: RecursiveIn.lean#L61-L103; TuringDegree.lean#L44-L45]`. 다만 [RecursiveIn.lean#L239-L265](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/.lake/packages/mathlib/Mathlib/Computability/RecursiveIn.lean#L239-L265)에는 `cond`/`nat_rec`/`list_getElem?` 같은 `ComputableIn` 조합 보조정리와 `OracleCode` 데이터타입이 없으므로, 추상 `FinitePrefixFreeUTMIn X` 본정리는 보조정리 추가만으로 이식되지만 `NonVacuityStatement`의 구체 `finiteCodeUTM^X` 인스턴스에는 `OracleCode` + `codeToBits` 추가 구현이 필요하다 `[verified: RecursiveIn.lean#L239-L265 + inference]`.

