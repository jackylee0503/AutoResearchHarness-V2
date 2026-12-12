# A3COUNT spec v0.1 — A3 L5 (counting step)

- 상태: 게이트 2 PASS(독립 리뷰어, 수정 0건; 힌트 3건 반영). `got-batch19` 실행.
- 상위: [PAPER3_DIRECTIVE.md](PAPER3_DIRECTIVE.md) A3, [A3_ACTUALPLAY_SPEC.md](A3_ACTUALPLAY_SPEC.md) (c).
- 선행(CLOSED): KLMERGE(`got-batch17`, L3), A3LOCAL(`got-batch18`, L2+L4).

## 설계 결정
- **추상 보조정리로 분리.** KLMERGE와 A3LOCAL은 둘 다 최상위 `tvPred`를 정의하므로 한 파일에서 둘 다 import할 수 없다.
  그래서 A3COUNT는 d, D를 임의 함수로 받고, 두 국소 부등식과 병합 상한을 **가정**으로 받는다.
  실제 결합(인스턴스화)은 A3 조립 배치에서 한다. 조립 전 승격 모듈의 이름 충돌(네임스페이스 부여)을 정리해야 한다.
- `pathSum`은 `mergeSqSum`과 같은 재귀 모양이다: `mergeSqSum G P ν π k h = pathSum G ν π (tvPred² ) k h` (k 귀납, 정의 전개).
- ν는 준측도만 요구(Σ ≤ 1); Jensen과 상한은 부분확률로 충분하다.
- 증명 경로: D² ≤ d²/(1−δ) + δE[D²] → S_k ≤ T_k/(1−δ) + δE[S_k] → 루트 반복, N → ∞ → 계수.
  M단 전개(반복 기대 연산자)보다 훨씬 가볍다.

## Lean 진술
```lean
noncomputable def pathSum {m n : ℕ} (G : RewardableZeroCounterGame m n)
    (ν : FiniteOpponentSemimeasure m n) (π : Policy (Fin m) (Fin n))
    (f : History (Fin m) (Fin n) → ℝ) : ℕ → History (Fin m) (Fin n) → ℝ
  | 0, _ => 0
  | k + 1, h => f h +
      ∑ a : Fin m, ∑ b : Fin n, (π h a).toReal * (ν.moveMass h b).toReal *
        pathSum G ν π f k (finiteChild G h a b)

/-- `A3COUNT` (Paper 3, directive A3 step L5, the counting step). Abstract tree-counting lemma.
Let `Good` be a set of histories closed under positive-weight children, `0 ≤ δ < 1`, `g > 0`. Suppose,
on `Good` histories, a nonnegative gap `D ≤ 1` obeys the one-step recursion `D ≤ d + δ·E[D(child)]`
(A3LOCAL part 1 shape) and every history in `NT` obeys `g ≤ (1 − δ)·d + D` (A3LOCAL part 2 shape),
and the expected squared-`d` path sum from `h₀` is at most `B` at every horizon (KLMERGE shape).
Then the expected number of `NT` rounds from `h₀` is at most `2·B·((1−δ)² + (1−δ)⁻²)/g²` at every
horizon. With `B = log(1/w)/2` this is the directive's `ln(1/w)((1−δ)² + (1−δ)⁻²)/g²`. -/
def A3CountStatement : Prop :=
  ∀ (m n : ℕ) (G : RewardableZeroCounterGame m n) (ν : FiniteOpponentSemimeasure m n)
    (π : Policy (Fin m) (Fin n)) (Good NT : Set (History (Fin m) (Fin n)))
    (d D : History (Fin m) (Fin n) → ℝ) (δ g B : ℝ) (h₀ : History (Fin m) (Fin n)),
    0 ≤ δ → δ < 1 → 0 < g → h₀ ∈ Good →
    (∀ h a b, h ∈ Good → 0 < (π h a).toReal → 0 < (ν.moveMass h b).toReal →
      finiteChild G h a b ∈ Good) →
    (∀ h ∈ Good, 0 ≤ D h ∧ D h ≤ 1) →
    (∀ h ∈ Good, D h ≤ d h + δ * ∑ a : Fin m, ∑ b : Fin n,
      (π h a).toReal * (ν.moveMass h b).toReal * D (finiteChild G h a b)) →
    (∀ h ∈ Good, h ∈ NT → g ≤ (1 - δ) * d h + D h) →
    (∀ k : ℕ, pathSum G ν π (fun h => d h ^ 2) k h₀ ≤ B) →
    ∀ k : ℕ, pathSum G ν π (NT.indicator (fun _ => (1 : ℝ))) k h₀ ≤
      2 * B * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) / g ^ 2

```

## 비공허성
- δ = 0, g = 1, B = ¼, Good = 전체, NT = {[]}, d = D = ½·1[루트], ν = 순수(열 0), π = 순수(행 0).
- 모든 가정 성립, 결론이 k ≥ 1에서 등호(1 = 1) → 상수 2B((1−δ)² + (1−δ)⁻²)/g²가 δ = 0에서 날카롭다.

## 조립 시 남는 의무 (A3 ASSEMBLY)
- Good = {historyMass ν h > 0 ∧ evidence P h > 0}의 양가중 자식 닫힘(지배 ⇒ ev ≥ w·ν).
- D = simGap ∈ [0,1] (`normalized_bounds`), A3LOCAL (1)(2)를 (ii)(iii)으로, KLMERGE 루트형을 (iv)로.
- g = (1−δ)/2 − ε > 0 (ε < (1−δ)/2), NT = {π(1|h) ≠ ½}, ν = C_{1/2} 임계 상대.
- ε-최적성을 Good 위 모든 h에서 가정(경로 위 ε-최적). "a.s. 결국 동률"은 기대 횟수 유한성의 **귀결(corollary)**로 표기.
