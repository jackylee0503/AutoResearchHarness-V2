# A3 L3 스펙 — `KLMERGE` (유한 지평 예측 병합의 TV² 합 상한)

날짜: 2026-12-12 (**v0.2 — 게이트 2 PASS**, 독립 리뷰어 2번; 선택 강화안 #5 채택). 큐 Q3. 상위: [A3_ACTUALPLAY_SPEC.md](A3_ACTUALPLAY_SPEC.md) L3.
계획상 4번 배치(PINSKER)에 해당한다. 오라클 층이 필요 없다.

## 1. 진술 (종이)

**설정.**
- G는 열이 2개인 m × 2 게임이다(A3의 MP 포함).
- P는 측도 커널 사전, ν는 측도 커널(참 상대), π는 임의 행 정책이다.
- 지배: ∀h, w · historyMass_ν(h) ≤ evidence_P(h), 그리고 0 < w (`DominatesKernelGame`).

**양.**
- d(h) := ½ Σ_b \|ν(b\|h) − q_P(b\|h)\|. 여기서 q_P = `predictReal`, 즉 사후 예측이다.
- S_k(h) := 참 과정 π × ν 아래에서 h부터 k 스텝 동안의 d² 합의 기댓값. 재귀로 정의한다:
  - S_0(h) = 0
  - S_{k+1}(h) = d(h)² + Σ_a Σ_b π(a\|h) ν(b\|h) S_k(h·(a,b))

**결론.** ∀k:
- (조건부) ν(h) > 0인 모든 h에서 **S_k(h) ≤ ½·ln(ev(h)/(w·ν(h)))**.
- (루트) **S_k([]) ≤ ln(1/w) / 2.**

조건부 형태는 A3의 L4–L5(H_n에서의 꼬리 합)에 직접 쓰인다(레드팀 #5).

**주의.**
- k에 대해 균일하다. 따라서 무한합 E Σ_n d_n² ≤ ln(1/w)/2는 단조수렴으로 따라온다(종이).
- 행 정책 π는 임의다. 행 행동은 예측의 "입력"이므로 결론은 π와 무관하다.

## 2. 증명 개요
1. **증거 연쇄:** 측도 커널이면 evidence(h·(a,b)) = nextMass(h,b)이다(보상 일관 자식). 그러므로 q_P(b\|h) = evidence(child)/evidence(h)이다.
2. **KL 연쇄:** K_k(h) := 기대 Σ KL(ν(·\|h_n) ‖ q_P(·\|h_n))로 두면 K_k([]) = E[ln(ν(h_k)·ev([]) / ev(h_k))] ≤ ln(ev([])/w) ≤ ln(1/w)이다. 지배에서 ν(h_k)/ev(h_k) ≤ 1/w이고 ev([]) ≤ 1이기 때문이다.
   - 텔레스코핑으로 증명한다: K_{k+1}(h) = KL_h + Σ π ν K_k(child)이고, ln 비율이 단계마다 더해진다.
   - Lean에서는 귀납 불변식 "S_k(h) ≤ ½·E_{π×ν}[ln(ν-mass ratio)]"를 h에서 시작하는 형태로 세운다. 즉 **ν(h)·S_k(h) ≤ ½ Σ_{깊이 k 자손} ν(h')(ln(ν(h')/ev(h')) − ln(ν(h)/ev(h)))** 꼴이 권장된다.
3. **이진 Pinsker:** p, q ∈ [0,1]에서 p ln(p/q) + (1−p) ln((1−p)/(1−q)) ≥ 2(p−q)². n = 2이면 d = \|p − q\|이다.
   - Mathlib에 없으므로 직접 증명해야 한다: f(q) := KL − 2(p−q)²에 대해 f(p) = 0이고, f′(q) = (q−p)(1/(q(1−q)) − 4)이므로 q ≶ p에서 부호가 맞다.
   - 또는 Mathlib `Real.klFun`(InformationTheory/KullbackLeibler/KLFun)의 볼록성과 보조 부등식을 활용한다.
   - 경계: 경우 분할은 "p = q, 아니면 q ∈ (0,1)"이다. q(b) = 0은 ν(b) > 0인 곳에서만 지배가 배제하고, p = q ∈ {0,1}은 허용되며 자명하다(레드팀 #6).
   - 권장 경로(레드팀 #3): q를 고정하고 p를 [0,1]에서 움직인다. g′(p) = logit p − logit q − 4(p − q)를 쓴다.
   - 귀납 불변식: S_k(h) ≤ ½(Φ_k(h) − L(h))와 Φ_k ≤ ln(1/w).

## 3. Lean 진술
`problems/KLMERGE/Target.lean` 참조. 핵심:
```lean
noncomputable def tvPred (G) (P) (ν) (h) : ℝ := (1/2) * ∑ b, |(ν.moveMass h b).toReal - G.predictReal P h b|
noncomputable def mergeSqSum (G) (P) (ν) (π) : ℕ → History (Fin m) (Fin 2) → ℝ
  | 0, _ => 0
  | k+1, h => tvPred G P ν h ^ 2 + ∑ a, ∑ b, (π h a).toReal * (ν.moveMass h b).toReal * mergeSqSum k (G.finiteChild h a b)
def KLMergeStatement : Prop := ∀ m [NeZero m] G Index P ν π w k,
  IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) → DominatesKernelGame G P ν w →
  mergeSqSum G P ν π k [] ≤ Real.log (1 / w.toReal) / 2
```

## 4. NonVacuity
1. **자명:** P = pointPriorOf ν, w = 1이면 우변 = 0이다. 모든 d = 0인 경우다.
2. **비자명 (거의 날카로움):** MP, ν ≡ 열 0, P = ½·point(ν) + ½·point(열 1), w = ½이면 가정이 성립한다.
   - **mergeSqSum 1 [] = 1/4**이다(루트 예측 (½, ½), TV = ½). 우변 ln 2 / 2 ≈ 0.347이므로 상수 ½이 1.39배 이내로 날카롭다.

## 5. 범위
- n = 2(이진)로 제한했다. A4의 k-행동 일반화에는 일반 Pinsker가 필요하며, 후속 배치에서 다룬다.
- 오라클과 무관한 순수 측도 정리이므로 Paper 3에서는 **보조정리**로 표기한다(지시문: "A corollary must be called a corollary"). 고전적 KL 병합 상한의 유한 게임 형식화이며 새 정리로 주장하지 않는다.
