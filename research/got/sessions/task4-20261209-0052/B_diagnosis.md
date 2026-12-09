<!-- B_diagnosis · gemini · 2026-12-09 01:02 -->

## 0. Verdict table

| item | survives relativization to O? (SURVIVES / BREAKS / UNCLEAR) | confidence % | one line |
|---|---|---:|---|
| Def 1 (computable π) | **SURVIVES** | 85% | `O`-estimable 조건부 확률이 되어 확률 1로 $2^{-n}$ 근사가 가능하지만, 이진 탐색 근사기 자체는 $O$의 동률 점에서 무작위화될 수 있음 `[verified: Wyeth25 Thm 15, 28 + inference]` |
| K simulates π | **BREAKS** | 95% | $\mathcal{P}^O_{\text{refl}}$이 Purity를 어겨 결정론적 `select`가 불가능하며, 확률적 $K^O$는 자기참조 동률 마커에서 질량을 분할해 `historyMass ∈ {0,1}`과 `marker_tree_evidence_floor`를 깸 `[verified: Wyeth25 §8 + inference]` |
| detection/certified support | **UNCLEAR** | 80% | 단일 이력의 `detect`/`base`/`cert` 부등식은 $O$-이진 탐색으로 확률 1로 성립하나, `blockReplay`가 `u.take i`를 재평가할 때 $O$-동률 무작위화로 라운드 간 불일치가 발생할 수 있음 `[inference]` |
| wrapper q (Def 2(ii)) | **BREAKS** | 90% | LTF16 Cor 24의 일반 l.s.c. 사전 $w$에는 비율 $2^{-\|q\|}$가 없고, $w(T)=2^{-\|T\|}$여도 비정지 $p$의 $O$-완성 $\bar{\lambda}^O_{q\mathbin{++}p}(\cdot\mid u)$는 $O(p,f(u),\cdot)$가 아닌 $O(q\mathbin{++}p,u,\cdot)$를 물어 불변성이 깨짐 `[verified: LTF16 §3.2 + inference]` |
| universality (Def 2(i)) | **SURVIVES** | 90% | LTF16 Prop 20 / Wyeth25 Thm 20의 보편 사전 $\xi^O$에서는 모든 $O$-계산 가능(확률적 포함) 상대가 양의 가중치를 가짐(단, 일반 l.s.c. $w$ 중 Ex 27류 dogmatic 사전은 제외) `[verified: LTF16 Prop 20, Ex 27]` |
| termination = 0 / evidence | **BREAKS** | 95% | $O$-완성이 모든 반측도를 $\sum_b \bar{\lambda}^O_T(b\mid h)=1$인 측도로 바꾸어 `termination = 0`과 정지형 hell-twin이 소멸함(`finite_evidence_step` 대수 부등식 자체는 등호로 유지) `[verified: LTF16 §3.2 + inference]` |
| (G1) | **SURVIVES** | 90% | `counter_zero` 자체는 게임 $G$의 성질로 유지되나, `termination = 0`이 사라진 측도 틀에서는 보수 평행이동 불변성 때문에 `(G1)`의 구조적 필수성이 사라짐 `[verified: FiniteGames.lean + inference]` |
| uniform optimality notion | **SURVIVES** | 95% | LTF16 Cor 24의 $\pi^*_\xi$는 모든 $\xi(h)>0$ 이력에서 후회 $0$인 정확 베이즈 최적 정책이므로, Theorem 4와 동일한 주관적 도달 이력 균일 기준에서 이미 충돌함 `[verified: LTF16 Thm 22, Cor 24]` |
| discounting | **SURVIVES** | 95% | 계산 가능한 유리수/실수 $\delta\in[0,1)$의 정규화 기하 할인은 LTF16 Assumption 17(계산 가능 합산 $\gamma$, 정규화 $\Gamma_t$) 및 Wyeth25 §6에 포함됨 `[verified: LTF16 Assump 17, Wyeth25 §6]` |
| ρ computable | **SURVIVES** | 90% | `C`와 `forceAction π h r`은 $O$-계산 가능성을 유지하고(`bestAct`만 동률 시 확률화 위험), 더구나 LTF16 $\pi^*_\xi$는 비계산적 $\rho$에 대해서도 후회가 $0$이므로 장애물이 아님 `[verified: LTF16 Cor 24 + inference]` |

---

## 1. Inventory

[FiniteGames.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean)의 `t3_finite_proof`(`L3419-3442`)와 주 보조정리 `utm_finite_dichotomy`(`L2808-2975`)에서 계산 가능성, 반측도 의미론, 접두 컴파일·보편성, $\rho$ 계산 가능성, (G1)–(G4)가 쓰이는 모든 지점은 다음과 같다 `[verified: FiniteGames.lean, Computability.lean, InitialBayes.lean]`.

1. **정책 계산 가능성 (Def 1, `Policy.Computable`)**:
   - [Computability.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L45-L51): 총 계산 가능 결정론 함수 `approx`가 모든 `(h.encode, a, n)`에서 `2^(-n)` 오차로 확률을 근사.
   - `Policy.Computable.exists_pure_selector`([Computability.lean#L147-L201](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Core/Computability.lean#L147-L201)): `meetsThreshold (4*m)`로 결정론적 계산 가능 선택자 `select : Enc m n → Fin m`을 생성하여 $\pi(s(h)\mid h) \ge p_0 := \frac{1}{2m}$ 보장(Nachbar의 Purity 조건).
   - `exists_bucket_approx`([FiniteGames.lean#L870-L897](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Games/FiniteGames.lean#L870-L897)) 및 `exists_computable_stage_tools`(#L899-1049): 유한 격자 `probabilityBucket`(#L807)을 통해 결정론적 계산 가능 함수 `detect`, `base`, `bestAct`, `bestOpp`와 인증 지지집합 `cert`를 생성.
   - `block_replay_computable`(#L1108-1180): `select`, `base`, `detect`, `bestAct`, `bestOpp`를 조합해 결정론적 계산 가능 상대 `blockReplay`(#L1063-1070)를 구성.

2. **반측도 의미론 (`termination = 0` 및 증거 단조성)**:
   - `utmKernel`(#L74-83): `U.eval p h.encode = Part.none`이면 모든 `b`에 `moveMass = 0`을 주어 결손 질량을 종료(보수 0)로 처리.
   - `utmKernel_historyMass_zero_or_one`(#L291-307): 결정론적 부분 프로그램이므로 모든 이력의 가능도가 `{0, 1}`.
   - `finite_predictReal_sum_le`(#L431-465) 및 `finite_evidence_step`(#L361-429): $\sum_b \mathrm{predictReal}\;P\;h\;b \le 1$, $\sum_b e(\mathrm{child}\;h\;a\;b) \le e(h)$.
   - `finite_replay_transfer`(#L1359-1597): $S$ 위에서 $\beta A \le F \le \beta A + (1-\beta)(1-\delta^N)$ 전이; 결손 질량 포함 잔여 $(1-\beta)$의 보수를 $\le 1$로 상계.

3. **보편성 (Def 2(i)) 및 접두 컴파일 (Def 2(ii))**:
   - `U.universal` → `marker_tree_evidence_floor`(#L1256-1307): `blockReplay`를 `U.dom`의 한 프로그램 $p$에 실어 $c := \inf_{\mathrm{MarkerTree}} e \ge w_p > 0$ 확보; `tree_late_marker`(#L1309-1357)로 $1 - a < c/e(h)$와 $\delta^j < a$를 만족하는 마커 $h$ 추출.
   - `finiteMarkerCut`(#L1601-1605), `finiteMarkerCut_computable`(#L1607-1656), `U.prefixCompile`(#L3423-3424): 보수 $>0$인 첫 제곱수 마커 직전으로 자르는 고정 접두 $q$ 확보($\lambda = 2^{-|q|}$).
   - `utm_wrapped_safe_child`(#L1708-1751) 및 `utm_wrapped_marker_value_lower`(#L1794-1880): $h_{\text{safe}}$와 일관된(`historyMass = 1`) 모든 프로그램 $p$의 $q\mathbin{++}p$ 복사본이 $h$ 이후 `(rStar, c(s))` 뒤에도 계속 $c(s)$를 출력함을 이용해 $W^C_\delta(h) \ge \lambda\mu\frac{e(h_{\text{safe}})}{e(h)}$ 증명(이탈 뒤 발산하는 hell-twin 우회).

4. **게임 가정 (G1)–(G4) (`RewardableZeroCounterGame`, `finite_game_floors` #L2780-2806)**:
   - **(G1)** `counter_zero`(#L115): (a) `exists_computable_stage_tools`(#L1023)에서 `detect = false`일 때 `stageReward G π h (base) ≤ 2τ + a` 보장(`undetected_safe_value` #L1882); (b) `marker_tree_invariants`(#L1215)에서 `markerClean` 보장(`finiteMarkerCut_prefix` #L1670); (c) `small_discount_marker_gain`(#L2180)에서 `forceAction π h s`의 $b_0=c(s)$ 보수를 $0$으로 억제.
   - **(G2)** `counter_best_pos`(#L117): $\mu > 0$ 하계 추출; `small_discount_marker_gain`(#L2175) 및 `utm_wrapped_marker_value_lower`(#L1823)에서 $r^*$의 지속 보상 $\ge \mu$ 및 `finiteMarkerCut_after_pos`(#L1683) 발동 조건($>0$) 제공.
   - **(G3)** `stageCap_bound`(#L120-121): `exists_computable_stage_tools`(#L1032-1035)에서 `stageReward G π w (base) ≤ v + a` 보장(`detected_replay_gain` 처벌 분기 상계 #L2372-2403).
   - **(G4)** `row_rewardable`(#L125): `exists_computable_stage_tools`(#L1044-1049)에서 정렬 경로상 `payoff bestAct bestOpp ≥ v + γ` 보장(`detected_replay_gain` #L2404-2424).

5. **비교자 $\rho$의 계산 가능성**:
   - `liftMarker`(#L2917-2937): `Policy.computable_pure`로 상수 정책 `C := fun _ => PMF.pure rStar`(#L2921), [InitialBayes.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/GrainOfTruth/Semimeasure/InitialBayes.lean#L170-L190)의 `ChronologicalPrior.forceAction_computable`로 `forceAction π h r`(#L2923) 생성(`normalized_first_action` #L741-802로 $\pi$와 비교).
   - 감지 분기(#L2954): `Policy.computable_pure bestAct hact`.

---

## 2. The break point(s)

LTF16/Wyeth25 설정(에이전트 $\pi,\rho \in \mathcal{P}^O_{\text{refl}}$, 사전 $w \in \Delta\mathcal{M}^O_{\text{refl}}$, $O$-완성 측도 $\bar{\lambda}^O_T$, 계산 가능 합산 할인)에서는 LTF16 Corollary 24가 모든 l.s.c. $w$에 대해 **모든 $\xi$-양수 이력에서 정확 베이즈 최적인(후회 0) $O$-계산 가능 정책 $\pi^*_\xi$**를 준다 `[verified: reflective_oracles_recent.md L34-41]`. 상대화된 `t3_finite_proof`는 정확히 **두 지점**에서 부러지며, 특히 제1 파단점은 $\delta = 0$ 또는 $\delta \le \mu/8$에서도 즉시 작동한다.

### 파단점 1 (근본적 · 전 $\delta$ 공통): Purity 위반과 $O$-동률 무작위화로 인한 `K simulates π` 붕괴
`utm_finite_dichotomy`는 작은 할인($\delta \le \mu/8$, 예: $\delta = 0$ 또는 $\delta = 1/16$)일 때 `finiteMarkerCut`, `prefixCompile`, `detected_mixture_loss`를 전혀 쓰지 않고도 **오직** `exists_pure_selector`, `marker_tree_evidence_floor`, `small_discount_marker_gain`만으로 모순을 낸다 `[verified: FiniteGames.lean#L2943-L2947]`. 따라서 $\delta = 1/16$인 매칭 페니(LTF16 Assumption 17 충족)에서조차 LTF16 Cor 24와 충돌하지 않으려면 이 구간이 먼저 부러져야 한다 `[inference]`.
- **원인**: $\mathcal{P}^O_{\text{refl}}$는 Nachbar의 Purity 조건을 위반한다. Wyeth25 §8의 대각 정책 $\pi_{\text{diag}}(\text{\ae}_{<t}) = 1 - \mathrm{flip}(O_1(T_t, \text{\ae}_{<t}, 1/2))$는 모든 순수(결정론적) $O$-계산 가능 선택자 $T_t$의 행동에 확률 $0$을 줄 수 있으므로, 결정론적 $O$-계산 가능 `select`가 존재하지 않는다 `[verified: 01_문헌별_정리.md §9 L229]`.
- **연쇄 붕괴**: 만약 `select`와 $K^O$를 확률적 $O$-기계(여전히 $\mathcal{M}^O_{\text{refl}}$ 원소)로 허용해 $O$에 이진 탐색을 질의하더라도, 정확한 동률 점에서 $O$가 무작위화되므로 $K^O$의 `historyMass`가 `{0,1}`에 머물지 못한다. 그 결과 `marker_tree_evidence_floor`의 하한 $c = \inf_{\mathrm{MarkerTree}} e(h)$가 $0$으로 붕괴하고, 단일 반격 열 `c(s)`에 질량 $> 1-a$가 모이지 않아 `small_discount_marker_gain`과 `undetected_safe_value`가 깨진다 `[inference]`.

**구체적 반례 (매칭 페니의 LTF 에이전트 $\pi^*_\xi$와 $\delta = 1/16$):**
대칭 보수 $u(a,b) = \mathbf{1}_{a=b}$ ($m=n=2$, $c(a)=1-a$, $\mu=1$, $v=1/2$, $\gamma=1/2$, $d=1/8$)와 $\delta=1/16$, $\xi^O$-최적 정책 $\pi^*_\xi$를 생각하자 `[inference]`.
LTF16 Theorem 22 증명에서 $\pi^*_\xi(h)$는 $\lambda^O_{T_{\text{val}}}(1\mid h) = \frac{Q^*_\xi(h,1) - Q^*_\xi(h,0) + 1}{2}$인 기계 $T_{\text{val}}$에 대해 $O(T_{\text{val}}, h, 1/2)$를 호출한다 `[verified: reflective_oracles_recent.md L37]`.
만약 `K`가 임의의 `MarkerTree` 마커 $h$에서 $c/e(h) > 1-a$인 고사후확률($\mathbb{P}_\xi(K\mid h) > 1-a$)을 얻는다고 가정하고, `select(h)`가 행동 $0$을 고를 확률을 $p_s \in [0,1]$이라 두자.
1. $K^O(h) = 1 - \mathrm{select}(h)$이므로 $K^O$는 열 $1$에 $p_s$, 열 $0$에 $1-p_s$를 둔다.
2. $\delta = 1/16$이므로 $p_s > 1/2 + a$이면 $\xi^O(1\mid h) > 1/2 \implies Q^*_\xi(h,1) > Q^*_\xi(h,0) \implies \pi^*_\xi(1\mid h)=1$, $p_s < 1/2 - a$이면 $\pi^*_\xi(0\mid h)=1$이 되어 어떤 결정론적 `select`($p_s \in \{0,1\}$)도 $\pi^*_\xi(\mathrm{select}(h)\mid h) \ge 1/4$를 만족할 수 없다.
3. 반사 오라클 $O$는 이 순환을 $p_s \approx 1/2$에서 **동률 무작위화**로 해소한다(`select`가 $0$과 $1$을 약 반씩 뽑고, $\pi^*_\xi$ 역시 $\xi^O(0\mid h)=\xi^O(1\mid h)=1/2$ 또는 `select` 문턱 $3/8$에서의 동률 무작위화로 평형을 이룬다; cf. Wyeth25 §7–8 `[verified: reflective_oracles_recent.md L101-104]`).
4. 이 고정점에서 $K^O$는 마커 $h$마다 열 $0, 1$을 약 $1/2$ 확률로 쪼개므로, `utmKernel_historyMass_zero_or_one`이 성립하지 않고 `small_discount_marker_gain`의 가정 $p(c(s)\mid h) > 1 - a$와 $c > 0$ 하한이 동시에 붕괴한다 `[inference]`.

### 파단점 2 ($\delta > d$, 미감지 분기): $O$-완성에 의한 `termination = 0` 소멸과 `wrapper q` (`Def 2(ii)`)의 의미론적 붕괴
설령 마커 $h$에서 $K$가 우연히 결정론적이었다고 가정해도, 미감지 분기의 `utm_wrapped_marker_value_lower`(`FiniteGames.lean#L1794-1880`)는 $\mathcal{M}^O_{\text{refl}}$에서 성립하지 않는다 `[inference]`.
- **원인**:
  1. LTF16 Cor 24는 임의의 l.s.c. 사전 $w$를 허용하므로 `prefixCompile`이 주는 고정 가중치 비율 $w_{q\mathbin{++}p} \ge \lambda w_p$가 없다(이 비율 없이 클래스 공통 마진이 거짓임은 $w_q$ 반례 `[verified: B_revised.md §1]`로 이미 확인됨).
  2. 더 근본적으로, 설령 $w(T) = 2^{-|T|}$인 접두 자유 $O$-UTM을 쓰더라도, $\mathcal{M}^O_{\text{refl}}$의 원소는 원시 기계 $\lambda^O_p$가 아니라 **$O$-완성 측도** $\bar{\lambda}^O_p$다 `[verified: reflective_oracles_recent.md L30]`. `hSafe`와 일관된 질량 `e(hSafe)`에는 $h$에서 정지 확률 $<1$이어서 $O(p, h, \cdot)$의 임의 배정 덕분에 `c(s)`에 질량을 얻은 비정지 기계 $p$들이 포함된다. 그런데 `q ++ p`는 $u = (h, r^*, c(s), \dots)$에서 `finiteMarkerCut u = h`를 실행하므로 동일하게 정지하지 않으며, 이때 $\bar{\lambda}^O_{q\mathbin{++}p}(\cdot\mid u)$는 $O(p, h, \cdot)$가 아니라 **$O(q\mathbin{++}p, u, \cdot)$**에 의해 완성된다 `[verified: LTF16 §3.2, MUPI §5 + inference]`. $O$는 비정지 기계의 서로 다른 코드 입력에 대해 독립·임의로 질량을 배분할 수 있으므로, `O(q ++ p, u, ·)`는 `counterMove r*`(보수 0)에 질량을 몰아줄 수 있고 `eval (q ++ p) u = eval p (f u)`의 완성판이 성립하지 않는다 `[inference]`.

---

## 3. Verdicts on H5 and B

### H5 판정: 원 진술은 **반박(REFUTED)**, 동률 무작위화 형태로 **부분 부활(REFINED)**
- **반박 이유 (수치 근사 가능성 / $O$-estimability)**: $O$-기계 $\pi \in \mathcal{P}^O_{\text{refl}}$의 확률을 $2^{-k}$ 정밀도로 근사하는 것 자체는 **깨지지 않는다**.
  - **계산**: $\pi$가 비정지 기계 $T_\pi^O$의 $O$-완성 $\bar{\lambda}^O_{T_\pi}$라면, 먼저 표준 $O$-완성 샘플러 $T'_\pi$를 구성한다(각 단계 $t$에서 공정 동전 $c_t \in \{0,1\}$을 던져 $b_t \leftarrow O(T_\pi, h, m_t)$와 비교해 $c_t \neq b_t$이면 즉시 정지하고 $1-c_t$를 출력; 매 스텝 정지 확률 $\ge 1/2$이므로 a.s. 정지하며 출력 분포는 $\mathbb{E}[p^*] = \bar{\lambda}^O_{T_\pi}(\cdot\mid h) = \pi(\cdot\mid h)$). 이제 $k+1$단계 이진 탐색으로 $m_t = (l_t+u_t)/2$에서 $O(T'_\pi, h, m_t)$를 질의하면, $q := \pi(a\mid h) > m_t$일 때 확률 1로 $1$, $q < m_t$일 때 확률 1로 $0$을 돌려주며, 정확히 $q = m_t$인 경우 $O$가 무작위화해도 $[m_t, u_t]$와 $[l_t, m_t]$ 모두 $q$를 포함한다. 따라서 귀납적으로 확률 1로 $q \in [l_{k+1}, u_{k+1}]$, 즉 중점 $\hat{p}$가 $|\hat{p} - q| \le 2^{-(k+2)} < 2^{-k}$를 만족한다(이는 Wyeth25 Thm 15, 28의 "$O$-estimable 조건부"와 정확히 일치) `[verified: Wyeth25 Thm 15, 28 + inference]`.
- **H5가 놓친 진짜 작동 지점**: 수치 오차는 통제되지만, $q = m_t$에서 $O$가 무작위화하므로 근사기 $\hat{p}$와 그 위의 문턱 판정(`select`, `detect`, `bestAct`) 자체가 **확률적 $O$-기계**가 된다. 특히 $\pi_{\text{diag}}$나 $\pi^*_\xi$ 앞에서는 어떤 결정론적 `select`도 불가능하며(Purity 위반 `[verified: Wyeth25 §8]`), $K^O$가 동률에서 무작위화되는 순간 `blockReplay`의 라운드 간 일관성과 `MarkerTree`의 $\{0,1\}$ 가능도가 붕괴한다 `[inference]`.

### B 판정: **부분 확인(PARTIALLY CONFIRMED) — 단독 설명으로는 불충분(INCOMPLETE)**
- **가설 B가 맞는 부분**: $O$-완성은 `termination = 0` 시맨틱스(`utmKernel`의 `Part.none` $\mapsto 0$)를 제거해 정지형 hell-twin(장애물 1)을 없애고, 비정지 기계 위에서 `prefixCompile`(`wrapper q`)이 완성 측도로 이행하는 것을 막으며, 보수 평행이동 불변성을 복원해 `(G1)`의 특수 필요성을 없앤다 `[verified: LTF16 §3.2 + inference]`.
- **가설 B가 불완전한 결정적 반증 (2가지)**:
  1. **매칭 페니 $\delta = 1/16$ (및 $\delta = 0$) 반례**: 매칭 페니는 `(G1)`이 성립하므로 반측도 없이 **측도**만으로도 이탈 후 영원히 `counterMove r*`를 두는 "살아 있는 hell-twin"을 가진다. 또한 $\delta = 1/16 \le \mu/8 = 1/8$에서 `utm_finite_dichotomy`는 `termination = 0`도 `prefixCompile`도 전혀 쓰지 않는다 `[verified: FiniteGames.lean#L2943-2947]`. 그럼에도 측도 + 계산 가능 에이전트는 $\delta = 1/16$에서 **불가능**하고(Nachbar 1997 Prop 5; 2005 Thm 1(2) `[verified: 01_문헌별_정리.md §2-3]`), LTF16 Cor 24는 **가능**하다 `[verified: reflective_oracles_recent.md L41]`. 따라서 완성만으로는 LTF16의 가능성이 나오지 않는다 `[inference]`.
  2. **LTF16/Wyeth25 자체의 명시적 증언**: Wyeth25 Thm 18은 이미 완성된 $O$-estimable **측도** $\nu$에서도 단순 정밀 근사(즉 H5 반론처럼 값 추정)만으로는 동률 판정이 안 되어 *"Instead we need to take advantage of $O$ access again"*라고 쓰며 `[verified: reflective_oracles_recent.md L98]`, §8은 $\mathcal{P}^O_{\text{refl}}$이 **Purity 위반**으로 Nachbar를 피한다고 밝힌다 `[verified: reflective_oracles_recent.md L102-103]`.
- **결론**: 반사 오라클 $O$의 본질적 역할은 **이중**이다: (1) 비정지 pTM의 측도 완성을 통한 유효 열거 가능 클래스 $\mathcal{M}^O_{\text{refl}}$ 구축(가설 B, Nachbar Remark 5 회피)과 (2) 정확 동률에서의 반사적 무작위화를 통한 Purity 위반(Wyeth25 §8·Thm 18, 매칭 페니 평형 구현). 따라서 T2(측도 믿음 + 계산 가능 무작위 + 인내심)는 완성이 되어도 "가능"으로 뒤집히지 않으며, $\delta$-의존 $\varepsilon \propto (1-\delta)$ 불가능성은 이미 Nachbar 2005 Thm 1(2)로 성립하고 오직 $\delta$-독립 $\bar{\varepsilon}$ 여부만 열려 있다 `[verified: 06_Nachbar_출판본_CS검증_로그.md §4.2 + inference]`.

---

## 4. Map

아래 표는 고정 보편/적격 grain-of-truth 사전(해당 에이전트 클래스의 상대를 모두 포괄하는 고정 사전)과 유한 대립 게임(예: 매칭 페니 / `RewardableZeroCounterGame`)에서, 균일 $\varepsilon$-베이즈 최적(또는 정확 최적) 에이전트 존재 여부를 정리한다. (`T2`의 $\delta$-의존/독립 구분을 병기했다.)

| beliefs | agents | myopic ($\delta=0$ or small $\delta$) | patient (all $\delta \in [0,1)$) | source / argument |
|---|---|---|---|---|
| **semimeasure** | **computable** ($\Delta^0_1$) | **impossible** | **impossible** | $\delta$-독립 $\bar{\varepsilon}$ 불가능 `[verified: FiniteGames.lean `t3_finite_proof` #L3419]` (단 `prefixCompile` 비율 없는 임의 양수 가중치의 사전별 마진은 `open` `[verified: B_revised.md §0]`) |
| **semimeasure** | **$X$-computable** (Turing oracle $X$) | **impossible** (vs $P_{U^X}$) | **impossible** (vs $P_{U^X}$) | $X$-상대화 보편 반측도 사전 $P_{U^X}$에서는 `t3_finite_proof` 전 단계가 그대로 상대화됨 (`X` 결정론으로 Purity 유지) `[inference]` *(주의: 사전을 $\Delta^0_1$ `P_U`로 고정한 채 $X=\emptyset'$를 주면 LH15 Cor 22로 $\varepsilon$-최적 **possible** `[verified: 01_문헌별_정리.md §5 L140]`)* |
| **semimeasure** | **$O$-computable** (reflective $O$) | **open** | **open** | $O$는 $O$-정지 문제를 못 풀고 `[verified: LTF16 Cor 7]`, 사전을 고를 수 있으면 LH15 Thm 25류 정지 가젯이 가능하나 `[inference]`, 고정 보편 비완성 반측도 사전에서는 Purity 실패로 `t3_finite_proof`가 막힘 `[inference]` |
| **measure** | **computable** ($\Delta^0_1$) | **impossible** | **open** ($\delta$-indep $\bar{\varepsilon}$, **T2**) / **impossible** ($\varepsilon \propto 1-\delta$) | 근시안: Nachbar 1997 Prop 5 `[verified: 01 §2]`. 인내심: $\Sigma^{\text{comp}}$가 CSP를 만족해 Nachbar 2005 Thm 1(2)로 $\delta$-의존 $\varepsilon$는 불가능 `[verified: 06_로그 §4.2 + inference]`, $\delta$-독립 $\bar{\varepsilon}$는 Lemma 5의 $1/(1-\delta)$ 손실 때문에 **open (T2)** `[verified: PLAN.md §4]` |
| **measure** | **$X$-computable** (Turing oracle $X$) | **impossible** (vs $X$-grain measure) | **open** ($\delta$-indep $\bar{\varepsilon}$) / **impossible** ($\varepsilon \propto 1-\delta$) | $X$-계산 가능 정책 집합도 $X$가 결정론적이므로 CSP(특히 Purity)를 만족해, 모든 $X$-계산 가능 상대를 포괄하는 측도 믿음에서 Nachbar 1997/2005가 동일하게 상대화됨 `[inference]` |
| **measure** | **$O$-computable** (reflective $O$) | **possible** ($O$-estimable $\xi$) / **open** (arbitrary non-$O$-est.) | **possible** ($O$-estimable $\xi$) / **open** (arbitrary non-$O$-est.) | 측도 혼합 $\xi$가 $O$-estimable이면 Wyeth25 Thm 18로 정확 최적 $\pi^*_\xi \in \mathcal{P}^O_{\text{refl}}$ 존재(Purity 위반으로 Nachbar 회피); 비-$O$-estimable 일반 측도는 $O$가 전 역량 열거 불가 `[verified: Wyeth25 Thm 18, §8 + inference]` |
| **measure completed by $O$** | **computable** ($\Delta^0_1$) | **impossible** | **open** ($\delta$-indep $\bar{\varepsilon}$) / **impossible** ($\varepsilon \propto 1-\delta$) | 보편 $\xi^O$는 $\Delta^0_1 \subset \mathcal{M}^O_{\text{refl}}$의 모든 계산 가능 상대를 포함하고 `[verified: Wyeth25 Thm 28]`, $\Delta^0_1$은 CSP를 만족해 Nachbar 1997/2005 적용(`[verified: 06_로그 §4.2 + inference]`); $\delta$-독립성만 미결 `[inference]` |
| **measure completed by $O$** | **$X$-computable** (Turing oracle $X$) | **impossible** (if $X \le_T O$) / **possible** (if $O$-est. $\le_T X$) | **open/impossible** ($X \le_T O$) / **possible** (if $O$-est. $\le_T X$) | 예컨대 $O \le_T \emptyset'$일 때 $\xi^O \in \Delta^0_2$이므로 `[verified: LTF16 Thm 6, Wyeth25 Thm 28]` $X \ge_T \emptyset'$이면 LH15 Cor 13으로 $\varepsilon$-최적 **possible**; 반면 $O$가 $X$-계산 가능 전략을 모두 덮으면($X \le_T O$) $X$-CSP + Nachbar 2005 적용 `[inference]` |
| **measure completed by $O$** | **$O$-computable** (reflective $O$) | **possible** | **possible** | **LTF16 Theorem 22 & Corollary 24**, **Wyeth25 Theorem 18**: 모든 l.s.c. 사전 $w \in \Delta\mathcal{M}^O_{\text{refl}}$과 계산 가능 할인에서 정확 베이즈 최적 정책이 $O$-계산 가능(후회 0) `[verified: reflective_oracles_recent.md L34, 41, 98]` |

---

## 5. Next targets

가장 중요한 미결 칸(**T2**: `measure × computable × patient`)과 관련 경계(비완성 반측도 vs $O$, 그리고 **Task 3A** 튜링 오라클 상대화)를 가르는 3개의 정밀한 정리 진술이다.

### Target 1 (T2 — 일반 고정 측도 사전에서의 $\delta$-독립 불가능성 여부, 핵심 미결 칸)
> **Statement (T2-Fixed-Measure):**
> Let $m, n \ge 1$ and let $G$ be a finite $m \times n$ `RewardableZeroCounterGame` (or more generally an antagonistic MM game with pure maxmin $M_1 <$ mixed minmax $m_1$). Let $\mathcal{C}_{m,n}$ be a countable class of computable probability-measure opponent strategies containing all computable deterministic opponents, and let $P = \sum_{i} w_i \nu_i$ be any fixed probability measure prior with $w_i > 0$ for all $\nu_i \in \mathcal{C}_{m,n}$ (equivalently, $\sum_b \nu_i(b\mid h) = 1$ everywhere). Then either:
> - **(Impossibility form):** $\exists \bar{\varepsilon}_{P,G} > 0,\; \forall \delta \in [0,1),\; \forall \pi\;\text{(computable randomized)},\; \exists h, \rho\;\text{(computable)}$ such that $\pi.\mathrm{historyMass}(h) > 0,\; G.\mathrm{evidence}(P, h) > 0$, and $(1-\delta)V^P_\delta(\pi, h) + \bar{\varepsilon}_{P,G} < (1-\delta)V^P_\delta(\rho, h)$; or
> - **(Tightness form, negation):** $\exists P,\; \forall \bar{\varepsilon} > 0,\; \exists \delta \in [0,1),\; \exists \pi\;\text{(computable)}$ achieving uniform $(1-\delta)$-normalized regret $\le \bar{\varepsilon}$ at all reachable $h$.

- **비고 및 예상 판정**:
  - 만약 $P$가 전체(total) 계산 가능 프로그램 위 `FinitePrefixFreeUTM`($U_{\text{total}}$, 비 c.e. 도메인)에서 나오면, `t3_finite_proof` 자체가 이미 $\delta$-독립 불가능성을 준다(100% **[확정/inference]**: `FinitePrefixFreeUTM` 공리는 `dom`의 c.e.성을 요구하지 않음 `[verified: FiniteGames.lean#L54-L71]`).
  - 반면 `prefixCompile` 비율 없는 **임의의** 고정 측도 사전 $P$에서는 **OPEN (부정형 혹은 긍정형 55% vs 45%)**: 정화 손실 $1/(1-\delta)$ 우회 또는 타이트 반례 어느 쪽이든 Nachbar 1997 Remark 7의 정규화 미결 문제를 직접 종결함 `[verified: 08_다음_타깃_브리프.md §6 L199 + inference]`.

### Target 2 (T2 구체 시험대 / $O$-완성 필요성: 비완성 $O$-반측도 사전에서의 $O$-에이전트)
> **Statement (Uncompleted-$O$-Semimeasure):**
> Let $O$ be a limit-computable reflective oracle (LTF16 Thm 6) and let $U^O$ be a standard prefix-free universal machine over $O$-pTMs (satisfying `Def 2(i)–(ii)` on raw partial $O$-programs before completion), inducing the **uncompleted** semimeasure prior $P_{U^O}$ with `termination = reward 0`. Then for Matching Pennies $G_{\text{MP}}$, does there exist $\bar{\varepsilon} > 0$ such that for every computable $\delta \in [0,1)$ and every $O$-computable policy $\pi \in \mathcal{P}^O_{\text{refl}}$, there exist a reachable history $h$ ($\pi.\mathrm{historyMass}(h) > 0 \land G_{\text{MP}}.\mathrm{evidence}(P_{U^O}, h) > 0$) and $\rho$ with $(1-\delta)V^{P_{U^O}}_\delta(\pi, h) + \bar{\varepsilon} < (1-\delta)V^{P_{U^O}}_\delta(\rho, h)$?

- **예상 판정 및 확신도**: **IMPOSSIBLE 쪽으로 TRUE (즉 LTF16이 $O$-완성을 본질적으로 필요로 함), 65%** (단, 사전을 $G$와 $O$에 맞춰 l.s.c. 반측도로 고를 수 있는 약화판에서는 $O$가 정지 문제를 못 푸므로 `[verified: LTF16 Cor 7]` LH15 Thm 25 환원으로 **90% IMPOSSIBLE** `[inference]`). 이 진술이 참이면 $O$-완성(가설 B)이 LTF16 가능성에 필수 조건임을 직접 입증한다.

### Target 3 (Task 3A — 임의의 결정론적 튜링 오라클 $X$로의 Theorem 4 상대화)
> **Statement (`T3FiniteStatementIn X`):**
> For every deterministic Turing oracle $X : \mathbb{N} \to \mathrm{Bool}$, every $m, n \ge 1$, and every $X$-relativized prefix-free universal machine $U^X : \mathrm{FinitePrefixFreeUTM}^X\;m\;n$ (whose `universal` and `prefixCompile` hold for `ComputableIn {X}`), there exists $\mathrm{kraft} : \mathrm{PrefixFreeKraft}\;U^X.\mathrm{dom}$ such that for every $G : \mathrm{RewardableZeroCounterGame}\;m\;n$, there exists $\varepsilon > 0$ such that for every $\delta \in [0, 1)$ and every $X$-computable randomized policy $\pi$ (`Policy.ComputableIn X π`), there exist $h : \mathrm{History}\;(\mathrm{Fin}\;m)\;(\mathrm{Fin}\;n)$ and an $X$-computable policy $\rho$ with $0 < \pi.\mathrm{historyMass}\;h$, $0 < G.\mathrm{evidence}\;(P_{U^X})\;h$, and $G.\mathrm{normalizedValue}\;P_{U^X}\;\pi\;\delta\;h + \varepsilon < G.\mathrm{normalizedValue}\;P_{U^X}\;\rho\;\delta\;h$.

- **예상 판정 및 확신도**: **TRUE, 98%** `[inference]`.
- **왜 상대화되는가 / 무엇이 방해할 수 있는가**:
  1. **수학적 비장애성**: $X$는 결정론적 오라클이므로 `Policy.ComputableIn X`의 `approx^X`가 결정론적이며, `exists_pure_selector` 역시 결정론적 $X$-계산 가능 선택자 `select^X`를 산출한다(Purity 유지). `blockReplay^X`도 결정론적 `0/1` 프로그램으로 $U^X$에 들어가고, `finiteMarkerCut`은 이미 $\Delta^0_1$이라 $X$와 무관하게 `U^X.prefixCompile`이 작동하며, `forceAction_computable`도 $X$에 대해 그대로 성립한다 `[inference]`.
  2. **잠재적 장애물 3가지**:
     - **(i) 사전 비상대화 함정**: $U$와 $P_U$를 $\Delta^0_1$으로 고정한 채 에이전트만 $X \ge_T \emptyset'$로 올리면 LH15 Cor 22(`Recursive AIXI` $\varepsilon$-최적 $\in \Delta^0_2$)에 의해 정리가 **거짓**이 된다 `[verified: 01_문헌별_정리.md §5 L124, L140 + inference]`. 반드시 사전 $U^X$도 $X$로 상대화해야 한다.
     - **(ii) 확률적/반사 오라클과의 경계**: $X$를 동일 입력에서 무작위화할 수 있는 확률적 오라클($O$)로 바꾸면 Purity와 `historyMass ∈ {0,1}`이 깨진다. 결정론적 튜링 오라클 $X$에서는 이 장애가 없다 `[inference]`.
     - **(iii) Lean 4 형식화 장애**: Mathlib v4.36.0의 [RecursiveIn.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/.lake/packages/mathlib/Mathlib/Computability/RecursiveIn.lean#L61-L103)에 `RecursiveIn`, `ComputableIn`, `ComputableIn₂`와 [TuringDegree.lean](file:///Users/ljyai/Desktop/RSI%20is%20REAL/GrainOfTruth/.lake/packages/mathlib/Mathlib/Computability/TuringDegree.lean#L44-L45)의 `TuringReducible`이 존재함이 확인된다 `[verified: Mathlib RecursiveIn.lean, TuringDegree.lean]`. 단, `RecursiveIn.lean`에는 `cond`/`nat_rec`/`list_getElem?` 같은 `ComputableIn` 보조정리와 `Nat.Partrec.Code`에 대응하는 `OracleCode` 데이터타입이 없어, 추상 `FinitePrefixFreeUTMIn X` 본정리는 보조정리 추가만으로 이식 가능하지만 `NonVacuityStatement`의 구체 `finiteCodeUTM^X` 인스턴스에는 `OracleCode` + `codeToBits` 보강이 추가로 필요하다 `[verified: RecursiveIn.lean#L239-L265 + inference]`.

