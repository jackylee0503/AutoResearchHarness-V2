# A1FORCE spec v0.1 — A1 본정리 (강제 정확 혼합, 추상 측도 형태)

- 상태: 게이트 2 리뷰 중. 실행 예정 `got-batch21` (풀: `pools.got-cc-codex.json`, 제미나이 없음).
- 상위: [PAPER3_DIRECTIVE.md](PAPER3_DIRECTIVE.md) A1. 선행(CLOSED): DETCAP(b16, `Games/DetCapCollapse.lean`).

## Lean 진술
```lean
noncomputable def thresholdOpp (π : Policy (Fin 2) (Fin 2)) (t : ℝ) :
    History (Fin 2) (Fin 2) → Fin 2 :=
  fun u => if (π u 1).toReal < t then 1 else 0

/-- `A1FORCE` (Paper 3, directive A1, abstract measure form). Matching pennies, measure prior `P`,
row policy `π` that is GLOBALLY `ε`-Bayes-optimal under `P` (at every positive-evidence history,
on or off `π`'s path), a valid (reward-consistent) prefix `s`, and a level `t` with `ε < t < 1 − ε`.
Suppose `P` gives evidence `≥ w > 0` to every history `u ⊒ s` (depth `≤ |s| + N`) that is consistent
with the threshold-`t` opponent hard-coded on `s` and along which `π` has not tied (`π(1|v) ≠ t` for
every strict prefix `v ⊒ s` of `u`) — the measure-level content of "the program `C_t^s` is in the
prior with weight `w`" (LEDGER_0 §5). Then some extension `h ⊒ s` of depth `< |s| + N` has
`π(1|h) = t` EXACTLY, with the explicit search depth `N = detcapDepth 2 w 1 (max t (1−t)) ε L`.
(`1 − max t (1−t) = min t (1−t)`, so the gap is `min(t, 1−t) − ε`.) -/
def A1ForceStatement : Prop :=
  ∀ (Index : Type) (P : FiniteSemimeasurePrior 2 2 Index) (π : Policy (Fin 2) (Fin 2))
    (s : History (Fin 2) (Fin 2)) (t δ ε : ℝ) (w : ℝ≥0∞) (L : ℕ),
    (∀ i, IsMeasureKernel (P.kernel i)) →
    0 ≤ ε → ε < t → t < 1 - ε →
    0 ≤ δ → δ < 1 → 0 < L → δ ^ L ≤ ((1 - max t (1 - t)) - ε) / 4 →
    -- global ε-optimality of π under P
    (∀ (h : History (Fin 2) (Fin 2)) (ρ : Policy (Fin 2) (Fin 2)),
      0 < matchingPenniesGame.evidence P h →
      matchingPenniesGame.normalizedValue P ρ δ h ≤
        matchingPenniesGame.normalizedValue P π δ h + ε) →
    -- (H0) s is a valid (reward-consistent) prefix
    matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (thresholdOpp π t))) s = 1 →
    -- dominance of the hard-coded threshold opponent along tie-free region histories
    0 < w →
    (∀ u : History (Fin 2) (Fin 2), s <+: u →
        u.length ≤ s.length + detcapDepth 2 w 1 (max t (1 - t)) ε L →
        matchingPenniesGame.historyMass (ofPureOpponent (hardcodeOpp s (thresholdOpp π t))) u = 1 →
        (∀ v : History (Fin 2) (Fin 2), s <+: v → v <+: u → v.length < u.length →
          (π v 1).toReal ≠ t) →
        w ≤ matchingPenniesGame.evidence P u) →
    ∃ h : History (Fin 2) (Fin 2), s <+: h ∧
      h.length < s.length + detcapDepth 2 w 1 (max t (1 - t)) ε L ∧ (π h 1).toReal = t
```

## 증명
DETCAP 귀류. 영역에 동률이 없으면 thresholdOpp가 단계 보수를 max(t,1−t) 미만으로 묶고(H2),
지배 가정의 동률 없음 조건이 자동 충족되어(H3) DETCAP이 ε-최적 위반을 낸다 → 전역 ε-최적과 모순.

## 비공허성
P = δ_{공정 동전}, π = 균일, s = [], t = ½, δ = ε = 0, L = 1, w = 1 (지배는 대부분 공허하게 성립).

## 디렉티브 대응
- 탐색 깊이 상한 N = detcapDepth 2 w 1 (max t (1−t)) ε L (지시서 "최단 연장 상한 선호").
- ε = 0 조밀 치역, 유한 격자 배제는 귀결(corollary).
- 지배 가정 = "C_t^s가 사전에 가중치 w"의 측도 수준 내용 → ORACLELAYER에서 조건부 연결.
