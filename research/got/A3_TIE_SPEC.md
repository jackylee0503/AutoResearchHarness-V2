# A3TIE spec v0.1 — A3 본정리 조립

- 상태: 게이트 2 리뷰 중. 실행 예정 `got-batch20`.
- 상위: [PAPER3_DIRECTIVE.md](PAPER3_DIRECTIVE.md) A3. 선행(CLOSED): KLMERGE(b17), A3LOCAL(b18), A3COUNT(b19).

## 패키징 (2026-12-12)
- 승격 원본 `Library/got-batchNN/*/root.lean`은 그대로 두고, 증명 축자 사본을 네임스페이스 모듈로 묶음:
  `Games/DetCapCollapse.lean` (`det_cap_collapse`), `Games/ActualPlayMerge.lean` (`kl_merge`),
  `Games/ActualPlayLocal.lean` (`actual_play_local`), `Games/ActualPlayCount.lean` (`actual_play_count`).
- 네 모듈 동시 import 가능(최상위 `tvPred`/`target` 충돌 해소), `VerifyPaper3.lean`에 등록, 모두 3공리.
- gate Library 잠금 재설정(PASS).

## Lean 진술
```lean
def A3TieStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (ν : FiniteOpponentSemimeasure 2 2)
    (π : Policy (Fin 2) (Fin 2)) (w : ℝ≥0∞) (δ ε : ℝ),
    IsMeasureKernel ν → (∀ i, IsMeasureKernel (P.kernel i)) →
    DominatesKernelGame matchingPenniesGame P ν w →
    GrainOfTruth.Games.ActualPlayLocal.ThresholdHalf π ν →
    0 ≤ δ → δ < 1 → ε < (1 - δ) / 2 →
    EpsOptimalOnPathGame matchingPenniesGame P δ ε π →
    ∀ k : ℕ, GrainOfTruth.Games.ActualPlayCount.pathSum matchingPenniesGame ν π
        ({h | (π h 1).toReal ≠ 1 / 2}.indicator (fun _ => (1 : ℝ))) k [] ≤
      Real.log (1 / w.toReal) * ((1 - δ) ^ 2 + 1 / (1 - δ) ^ 2) / ((1 - δ) / 2 - ε) ^ 2
```

## 증명 계획
`actual_play_count`를 Good = {π-도달 ∧ ν-일관 ∧ 증거>0}, NT = {π(1|h) ≠ ½}, d = tvPred, D = simGap,
g = (1−δ)/2 − ε, B = log(1/w)/2로 인스턴스화. 세부 의무는 문제 폴더 informal.md.

## 비공허성
P = δ_ν(w = 1), ν = 공정 동전, π = 균일, δ = ε = 0. 모든 가정 성립, 결론 0 ≤ 0.
결론이 양의 횟수로 작동하는 등호 인스턴스는 A3LOCAL·A3COUNT 수준에서 이미 있음.

## 디렉티브 대응
- A3의 Lean 형태 = 균일 기대 상한. "a.s. 결국 동률"은 귀결(corollary)로 표기.
- 오라클 층(ν = C_{1/2}가 O-계산가능, 반영 사전의 지배)은 가정으로 남음 → ORACLELAYER에서 조건부 연결.
