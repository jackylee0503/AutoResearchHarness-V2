# A1 핵심 보조정리 스펙 — `DETCAP` (유한 깊이 결정론 상한 붕괴)

날짜: 2026-12-12 (**v0.3** — 게이트 2 통과: 1차 REVISE 15건 + 재심 1건 반영. 변경 기록은 §7).
큐: Q2. 상위 목표: [PAPER3_DIRECTIVE.md](PAPER3_DIRECTIVE.md) A1. 계약: [paper3/LEDGER_0.md](paper3/LEDGER_0.md).
재사용할 Lean 파일: `ZeroSumGen.lean` Part 1b (`ZeroSumGenStatement`의 두 번째 conjunct)와 그 증명 보조정리(`value_window`, `point_loss`, `force_lower`, `security`, `stage_best`, `dom_real` 등).

---

## 1. 무엇을, 왜

A1: 같은 O의 전역 ε-최적 π, 임의 valid 접두 s, 유리수 t ∈ (ε, 1−ε)가 주어지면, s의 어떤 연장 h에서 p(h) = t이다.

**A1 = (Q1 부분, LEDGER_0 §5에서 종이 검증 완료) + (이 보조정리).** 
- Q1 부분이 주는 것: s의 깊이-N 영역에서 p ≠ t이면, C_t^s는 그 영역에서 **결정론적**이고 π의 단계 보수를 c = max(t, 1−t) 이하로 묶는다. 또한 ζ ≥ w_s · C_t^s이다.
- 이 보조정리가 주는 것: 그런 상황에서 π는 영역 안의 어떤 positive-evidence 히스토리에서 ε-최적이 아니다. 이것은 전역 ε-최적과 모순이므로, 영역 안에 p(h) = t인 h가 존재한다.

오라클이 전혀 등장하지 않는 순수 측도 사전 보조정리이므로 **기존 Lean 라이브러리만으로 진술하고 증명할 수 있다**. 기존 5.1(b)를 다음 세 방향으로 일반화한다.

| 기존 5.1(b) | DETCAP |
|---|---|
| 상대 = `stageExploiter G π₁` (정의상 모든 히스토리에서 상한 `stageCap`) | 임의 순수 상대 `opp`. 상한 c는 **가정**이며 **영역 안에서만** 요구한다 |
| 루트에서 시작 | 임의 valid 접두 s에서 시작 (조건부) |
| 전 깊이에서 지배 `DominatesPureGame` | 깊이 \|s\| + N까지, s를 하드코딩한 상대에 대해서만 지배 |
| 갭 `pureFloor − stageCap − ε` | 갭 `floor − c − ε` |

## 2. 정확한 진술 (종이)

**설정.** G ∈ 𝒢_{m,n}, floor ∈ ℝ, ∀b ∃a: floor ≤ u(a,b). P는 측도 커널 사전(모든 성분이 `IsMeasureKernel`), π는 정책, opp: History → Fin n은 순수 상대, s는 보상 일관 히스토리. c, δ, ε ∈ ℝ, w ∈ ℝ≥0∞, L ∈ ℕ.

**영역과 하드코딩.** 
- opp_s(u) := (|u| < |s|이면 s의 |u|번째 열 행동, 아니면 opp(u)).
- R_N(s) := { u : s ≤ u (접두), |u| ≤ |s| + N }.

**가정.**
- (H1) 0 < floor − c, 0 ≤ ε < floor − c, 0 ≤ δ < 1, 0 < L, δ^L ≤ (floor − c − ε)/4.
- N := (⌊ log(1/w) / ((floor − c − ε)/(8 m^L)) ⌋ + 1) · L.
- (H0, s 유효성) historyMass(ofPureOpponent opp_s)(s) = 1. 이는 s가 보상 일관이라는 것과 동치이다. opp_s가 s의 열을 재생하기 때문이다. 이 가정에서 w ≤ evidence(s) ≤ 1이 나오므로 w = ⊤도 배제된다. **[레드팀 #1: 이 가정이 없으면 진술이 거짓]**
- (H2, 영역 상한) |u| < |s| + N이고 **historyMass(ofPureOpponent opp_s)(u) = 1**인 u ∈ R_N(s)에서 Σ_a π(u)(a) · u(a, opp(u)) ≤ c. [#15: opp_s-일관 히스토리로만 제한해서 가정을 약화했다. 증명은 일관 히스토리만 쓴다.]
- (H3, 영역 조건부 지배) 0 < w이고, `historyMass (ofPureOpponent opp_s) u = 1`인 모든 u ∈ R_N(s)에서 w ≤ evidence_P(u).

**결론.** ∃ h, ρ: s ≤ h, |h| < |s| + N, 0 < evidence_P(h), V_P(π; h) + ε < V_P(ρ; h).

**주석.**
- (H3)는 지시문이 말하는 "s를 하드코딩한 뒤 C_t를 부르는 프로그램"의 지배를 그대로 옮긴 것이다. C_t^s(u) = 1이면 ζ(u) ≥ w_s이다. 루트 지배를 쓰지 않으므로 **C_t 자신이 s를 생성하지 않아도 된다**.
- (H0)과 (H3)에서 evidence(s) ≥ w > 0이 나온다.
- **c ≥ 0은 유도된다 [#4]:** (H2)를 u = s에 적용하면 N ≥ L > 0이므로 허용되고, c ≥ 단계 보수 ≥ 0이다. 따라서 floor − c ≤ 1이다(floor ≤ 1). 원래 `part_b`는 이것을 `cap_nonneg`에서 얻었다. 이식할 때는 명시적으로 유도해야 한다.
- **δ 범위 [#2]:** Lean 보조정리는 0 ≤ δ < 1에서 성립한다. 그러나 WHLT 다리(A1 본정리)는 **0 < δ < 1**로 제한한다. δ = 0이면 Γ_t = 0이 되어 WHLT의 최적성이 아무것도 요구하지 않는다.
- 결론의 h는 **π의 지지 밖일 수 있다** (5.1(b)와 같다). 따라서 A1은 **전역** ε-최적을 요구한다. 온패스 병합만으로 오프패스 결론을 내리지 않는다(지시문).
- "영역은 마지막 검사 블록 끝까지만" (지시문): 탐색하는 블록 시작점은 |s| + kL (k ≤ K := ⌊…⌋)이고 블록 끝은 ≤ |s| + (K+1)L = |s| + N이다. (H2)는 |u| < |s| + N에서, (H3)는 |u| ≤ |s| + N에서 필요하다. 그 밖의 꼬리는 δ^L 항으로만 들어간다.

## 3. 증명 개요 (실제 `part_b` 메커니즘에 맞춰 재작성 [#3])

1. **블록 시작 h에서 가치창 비교.**
   - η := (floor − c − ε)/(8m^L)로 둔다.
   - `value_window`를 π와 ρ := bestRow∘opp_s 양쪽에 적용한다. 그러면 둘 중 하나의 L-스텝 예측 손실이 ≥ η이거나, 둘 다 < η이다.
   - 둘 다 < η이면 다음이 성립하여 결론이 나온다(Δ := floor − c ≤ 1이 필요, #4):
     - V_P(ρ;h) ≥ floor(1−δ^L) − η·(…)
     - V_P(π;h) ≤ c(1−δ^L) + δ^L + η·(…)
     - 차이 ≥ Δ(1−δ^L) − δ^L − 2η ≥ ε + (Δ−ε)/4 > ε
2. **손실 ≥ η이면 하강.** `descend`가 **그 정책**(π 또는 ρ)의 최대손실 가지를 `avg_witness`로 따라간다. 그러면 opp_s-일관 연장 h′ (|h′| = |h| + L)에서 log evidence가 ≥ η만큼 떨어진다.
3. **블록 탐색.** evidence ≥ w (H3)이고 log e(s) ≤ 0이므로, 하강은 K = ⌊log(1/w)/η⌋회 이하다. 따라서 K+1번째 블록 시작(깊이 ≤ |s| + KL) 안에서 1의 결론이 성립한다.
4. **m^L 인자는 여유분**이다. 실제 증명은 균일 행 탐색을 쓰지 않는다. 지시문이 말한 "uniform row probing"은 상속한 증명의 메커니즘이 **아니다**. 지시문의 의도인 "played 가치와 deviating 가치를 같은 히스토리에서 이전"은 위 1–2가 달성한다. 상수 8m^L과 /4는 재감사 결과 충분하다(레드팀 확인).
5. **영역 사용 [#5]:**
   - `value_window`는 상한과 양의 증거를 깊이 |h|..|h|+L−1 ≤ |s|+N−1에서만 쓴다.
   - `descend`와 `log_step`은 지배를 |h|+L ≤ |s|+N까지만 쓴다.
   - 꼬리는 `normalized_bounds`로만 들어간다.
   - 따라서 (H2)는 |u| < |s|+N, (H3)는 |u| ≤ |s|+N이 정확히 필요한 범위다.

### 3.1 국소화 하위 보조정리 목록 (이식은 재사용이 아니라 재작성) [#5]
- `value_window_region`: 시작 깊이 |s| 오프셋. `he`와 상한을 "영역 ∧ opp_s-일관" 술어로 제한.
- `descend_region` / `log_step_region`: 지배 가정을 영역 제한판으로.
- `block_search_from`: 루트 `[]`와 `good_nil` 대신 s와 (H0). 절대 길이 `h.length = c*L` 대신 `h.length = s.length + k*L`.
- `dom_real_from`: `D.2 [] good_nil` 대신 (H0)과 (H3)을 s에 적용.
- `cap_nonneg_from`: #4의 c ≥ 0 유도.

## 4. Lean 진술 초안 (Target)

```lean
/-- `opp` with the column moves of `s` hard-coded on the prefix of length `|s|`. -/
noncomputable def hardcodeOpp {m n : ℕ} (s : History (Fin m) (Fin n))
    (opp : History (Fin m) (Fin n) → Fin n) : History (Fin m) (Fin n) → Fin n :=
  fun u => if h : u.length < s.length then (s.get ⟨u.length, h⟩).2.observation else opp u

def DetCapStatement : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n)
    (floor : ℝ) (_hf : ∀ b : Fin n, ∃ a : Fin m, floor ≤ (G.payoff a b : ℝ))
    (Index : Type) (P : FiniteSemimeasurePrior m n Index)
    (π : Policy (Fin m) (Fin n)) (opp : History (Fin m) (Fin n) → Fin n)
    (s : History (Fin m) (Fin n)) (c δ ε : ℝ) (w : ℝ≥0∞) (L : ℕ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    0 < floor - c → 0 ≤ ε → ε < floor - c →
    0 ≤ δ → δ < 1 → 0 < L → δ ^ L ≤ ((floor - c) - ε) / 4 →
    let N := (Nat.floor (Real.log (1 / w.toReal) /
                (((floor - c) - ε) / (8 * (m : ℝ) ^ L))) + 1) * L
    -- (H2) regional cap
    (∀ u : History (Fin m) (Fin n), s <+: u → u.length < s.length + N →
        G.historyMass (ofPureOpponent (hardcodeOpp s opp)) u = 1 →
        ∑ a : Fin m, (π u a).toReal * (G.payoff a (opp u) : ℝ) ≤ c) →
    -- (H3) regional conditional dominance of the hard-coded opponent
    -- (H0) s is reward-consistent (equivalently consistent with its own hard-coded columns)
    G.historyMass (ofPureOpponent (hardcodeOpp s opp)) s = 1 →
    0 < w →
    (∀ u : History (Fin m) (Fin n), s <+: u → u.length ≤ s.length + N →
        G.historyMass (ofPureOpponent (hardcodeOpp s opp)) u = 1 → w ≤ G.evidence P u) →
    ∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),
      s <+: h ∧ h.length < s.length + N ∧
      0 < G.evidence P h ∧
      G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h
```

- **Negation:** 같은 가정 아래 ∀ h ρ, (s <+: h ∧ |h| < |s|+N ∧ 0 < evidence h) → V(ρ) ≤ V(π) + ε.
- **s = [] 특수화 회귀 검사:** opp = stageExploiter, c = stageCap이면 (H2)는 `stage_exploited`, (H3)는 `DominatesPureGame`의 제한판이다. 따라서 **기존 1b가 따름정리로 재유도되어야 한다**. 이 재유도는 진술 감사 항목이다(가정이 몰래 강화되지 않았는지 확인).

## 5. NonVacuity / 날카로움

- **비공허:** MP(floor = 1), c = 1/2, π = 균일, opp ≡ 열 0, P = pointPriorOf(ofPureOpponent opp) (w = 1이므로 N = L), s = [], ε = 1/4, δ = 0, L = 1. 모든 가정이 성립하고 결론의 h = []에서 bestRow가 이긴다.
- **비공허 2 (새 기능 검증) [#6, 재심 #4 반영]:** MP, floor = 1, c = 1/2, ε = 1/4, δ = 0, L = 1, **w = 1/2를 먼저 고정**한다. 그러면 η = 1/64이고 N = (⌊64 ln 2⌋ + 1)·1 = 45 > L이다.
  - s = [(0, ⟨1, 0⟩)]: 행 0, 열 1, 보수 1[0=1] = 0이므로 (H0)이 성립한다.
  - π: |u| < |s| + N이면 균일, 그보다 깊으면 순수 행 0.
  - opp: |u| < |s| + N이면 열 1, 그보다 깊으면 열 0. 영역 밖에서는 단계 보수 1 > c이므로 **상한이 깨진다**.
  - P = ½·pointPrior(hardcodeOpp s opp) + ½·pointPrior(열 상수 1). opp_s-일관 u의 증거 ≥ ½이므로 (H3)가 w = ½로 성립한다.
  - 영역 안의 상한은 균일 π 덕분에 정확히 1/2이다.
  - NonVacuity.lean이 보이는 것: **가정의 동시 만족**(+ N > L). 결론의 h를 제시하는 것은 선택 사항이다.
  - Lean 증명 요령: N을 수치로 계산하지 말고 π와 opp를 `detcapDepth` 기호로 정의한다. N ≥ 2는 log 2 > 1/64에서 나온다.
- **ε 경계 날카로움:** ε = floor − c = 1/2이면, 위 인스턴스에서 균일 π는 모든 히스토리에서 정확히 1/2-최적이다. 결론이 거짓이 되므로 ε < floor − c는 필요하다. (5.1(b)의 sharpness witness 재사용.)
- **A1 연결 (종이, 논문 본문):** MP에서 c = max(t, 1−t), floor = 1이면 갭 1 − c − ε > 0 ⇔ t ∈ (ε, 1−ε). opp는 C_t를 영역에 제한한 것이고, w = w_s = 2^{−ℓ(C_t^s)}이다. 그러면 **최단 연장 길이 ≤ N(w_s, L, c, ε)**이다. ε = 0이면 모든 내부 유리수 t가 모든 부분트리에서 실현되므로 range가 조밀하다.

## 6. 게이트 체크리스트 (PAPER3_PLAN §3.1 + 지시문)

- [x] 게이트 2: 독립 레드팀 (1차 REVISE → 재심에서 진술 OK, 인스턴스 보강). 5대 공격 + 지시문 A1 파괴 시도 3종(도달 불가 접두, 완성이 검사 확률을 바꾸는 경우, 온패스에서만 정의된 전략).
- [ ] s = [] 회귀(1b 재유도)를 Lean 따름정리로 포함.
- [x] 상수 재감사 (레드팀 1차 확인: 차이 ≥ ε + (Δ−ε)/4, Δ ≤ 1 필요 → #4로 확보).
- [ ] 게이트 3–4: `--paranoid`, 공리 3개, replay, 승격.

## 7. 변경 기록
- v0.1 → v0.2 (레드팀 1차 REVISE, 15건):
  - #1 (H0) 추가: 없으면 진술이 거짓. 반례는 s의 보상 = 7.
  - #2 WHLT 다리는 δ > 0으로 제한.
  - #3 §3을 실제 `part_b` 메커니즘으로 재작성 (균일 탐색 주장 삭제).
  - #4 c ≥ 0 유도.
  - #5 국소화 하위 보조정리 목록 추가.
  - #6 비공허 2 추가.
  - #15 (H2)를 opp_s-일관으로 약화.
  - #7, #8 OK.
  - LEDGER 관련 #9–#14는 LEDGER_0 v0.2에 반영.
- v0.2 → v0.3 (레드팀 재심): 진술 OK. §5 비공허 2를 구체화(재심 #4). **게이트 2 통과로 판정** — 남은 지적은 비공허 인스턴스 명세뿐이었고 반영 완료.
