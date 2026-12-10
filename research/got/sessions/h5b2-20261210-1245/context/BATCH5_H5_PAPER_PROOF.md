# Batch 5 종이 증명 — H5-A (추상 충분성), H5-B1 (BR-닫힘 양립 불가), H5-A′ (샘플러 붕괴)

작성: 2026-12-10, Batch 3 실행 중. 잠금 전 초안.
선행: [3A 종이 증명](BATCH3_3A_PAPER_PROOF.md) §2–§3 (닫힘 C1–C5, 정리 R), [H5 완료 기준](H5_COMPLETION_CRITERIA_DRAFT.md), [문헌 16](literature/16_H5_선점확인_2026-12-10.md).

## 0. 요약

- **H5-A**는 3A 종이 증명의 정리 R을 Lean 정리 하나로 굳힌 것이다. 닫힌 클래스 𝒞를 *구조체 매개변수*로 받는다. 가정은 Purity가 아니라 **결정론적 𝒞-추정 가능성 DetEst**다(문헌 16 결과 4). Task1b2와 3A의 Target은 `𝒞 := Computable`, `𝒞 := ComputableIn (oracleSet X)`로 둔 따름정리가 된다.
- **H5-B1**은 H5-A에서 세 줄로 나온다. 정확히 베이즈 최적인 정책은 DetEst일 수 없다. 임의의 메커니즘에 대해 성립한다.
- **H5-A′**은 표준적인(folklore) 사실의 형식화다. 거의 확실하게 멈추는 계산 가능한 샘플러는 계산 가능한 행동 확률을 가진다. 새로움 주장 대상이 아니다.
- **새로움 위치 (문헌 16):** 헤드라인 "Purity ⊥ BR-닫힘"은 Nachbar 1997/2005, Wyeth 외 2025 §8에 이미 있다. 이 배치의 기여는 세 가지다. (i) 우리 가정 체계(SelfDom, 균일 ε, 일반 유한 게임)에서의 정식 정리, (ii) 계산 클래스에 무관한 형태, (iii) Lean 형식화. 진짜 열린 질문은 B2(반사 오라클이 우리 SelfDom을 만족하는가)에 있다.

## 1. 정의

**닫힌 클래스 구조체.** `ClosedClass`는 술어 `𝒞 : ∀ {α β : Type} [Primcodable α] [Primcodable β], (α → β) → Prop`와 다음 필드로 이루어진다.
- `of_computable : Computable f → 𝒞 f` (C1)
- `comp : 𝒞 f → 𝒞 g → 𝒞 (g ∘ f)` (C2)
- `pair : 𝒞 f → 𝒞 g → 𝒞 (fun a => (f a, g a))` (C3)
- `nat_rec : 𝒞 s → 𝒞 t → 𝒞 (fun (a, k) => Nat.rec (s a) (fun y acc => t (a, y, acc)) k)` (C5)

파생 규칙 D1–D5(cond, option_casesOn, list_map, vector_ofFn, 고정 리스트 탐색)는 이 필드들로 정리로서 증명한다. 증명은 3A 문서 §2와 같다.

**DetEst_𝒞(π)** :⇔ `∃ approx : Enc × A × ℕ → RationalCode, 𝒞 approx ∧ ∀ h a k, |approx(h.encode, a, k) − π(h)(a)| ≤ 2^{-k}`. 이 정의는 `Policy.Computable`의 𝒞판이다. `PolicyComputableIn X`는 𝒞 = 𝒞_X인 경우다.

**사전 가정.** `CoversPure_𝒞 P`, `SelfDom_𝒞 P`는 Task1b2 정의에서 `Computable`을 𝒞로 바꾼 것이다.

**BRClosed(Π, P, G, δ)** :⇔ ∃ π* ∈ Π, ∀ h ρ, (`0 < π*.historyMass h ∧ 0 < G.evidence P h`) → `V^ρ_δ(h) ≤ V^{π*}_δ(h)`. 여기서 V는 정규화 가치다.

## 2. H5-A (추상 충분성)

**정리.** ∀ (𝒞 : ClosedClass) m n [NeZero m] [NeZero n] Index (P : FiniteSemimeasurePrior m n Index), `CoversPure_𝒞 P → SelfDom_𝒞 P → ∀ G, ∃ ε > 0, ∀ δ ∈ [0,1), ∀ π, DetEst_𝒞 π → ∃ h ρ, DetEst_𝒞 ρ ∧ 0 < π.historyMass h ∧ 0 < G.evidence P h ∧ V^π_δ(h) + ε < V^ρ_δ(h)`.

**증명.** 3A 문서 §2의 정리 R과 같다. 그곳의 사용처 표 9줄이 각각 `ClosedClass` 필드와 파생 규칙 D1–D5로 재현된다. 차이는 R이 "증명 치환" 메타 논증이었다는 점이다. 여기서는 그 치환을 매개변수 𝒞 위에서 한 번 실제로 수행한다. 그래서 메타 논증이 필요 없어진다. ∎

**따름정리 (필수, 완료 기준 A).**
- `Computable`은 `ClosedClass`다. C1 = id, C2 = `Computable.comp`, C3 = `Computable.pair`, C5 = `Computable.nat_rec`. 따라서 `Task1b2Statement`가 따라 나온다.
- `ComputableIn (oracleSet X)`는 `ClosedClass`다. Batch 3 실행이 만드는 닫힘 계층을 그대로 쓴다. 따라서 `Task3ARelativizedStatement`가 따라 나온다.

**Lean 비용 메모.** Batch 3의 P1 증명은 X판 보조정리 8개를 `ComputableIn`에 대해 직접 썼다. 그것을 𝒞 매개변수로 일반화하는 작업은 기계적이다. 위험 요소는 실행 산출물이 어떤 구조로 짜였는지다. Batch 3이 끝나면 `Library/got-batch3/`를 보고 작업량을 다시 추정한다.

## 3. H5-B1 (BR-닫힘과 DetEst의 양립 불가, 임의 메커니즘)

**정리.** H5-A의 가정(𝒞, `CoversPure_𝒞 P`, `SelfDom_𝒞 P`, G) 아래, ∀ δ ∈ [0,1), ∀ π*, π*가 P에 대해 도달 가능한 모든 이력에서 정확히 최적이면 ¬ DetEst_𝒞 π*.

**증명.** DetEst_𝒞 π*라고 하자. H5-A에서 ε > 0, h, ρ가 나와 `V^{π*}(h) + ε < V^ρ(h)`이고, h는 π*에 대해 도달 가능하며 증거가 양수다. 그런데 π*의 정확 최적성에 의해 `V^ρ(h) ≤ V^{π*}(h)`이다. 모순이다. ∎

**해석 ("임의 메커니즘").** grain of truth를 주는 메커니즘이 무엇이든, 즉 클래스 Π가 P에 대한 정확한 베이즈 최적 응답을 포함하면, 그 응답은 P가 풍부한 모든 닫힌 𝒞에 대해 결정론적 𝒞-추정 불가능해야 한다. 반사 오라클의 동률 무작위화는 이 요구를 만족하는 한 가지 방법이다(B2의 증인). Nachbar Thm 1과의 차이는 세 가지다. Nachbar는 CS+Learnability를 쓰고 우리는 CoversPure+SelfDom을 쓴다. Nachbar는 Purity를 쓰고 우리는 DetEst를 쓴다. 우리 ε는 δ와 무관하다(Nachbar 1997은 작은 δ에서만 성립).

**DetEst 대신 Purity만 가정하는 판에 대하여.** 다른 정리이고 이번 범위 밖이다. Purity만으로는 stage tools의 근사 확률이 없다. Nachbar의 CS형 짝짓기(evil twin) 논증이 필요하다. 결과로는 `Open Problems`나 Batch 6 후보로 기록한다.

## 4. H5-A′ (샘플러 붕괴)

**정의.** 계산 가능한 샘플러는 `S : Enc × List Bool → Option A` (Computable)이고 다음 조건을 만족한다.
- (i) **접두 단조:** `S(u, c) = some a → S(u, c ++ d) = some a`.
- (ii) **거의 확실한 멈춤:** ∀ u, `lim_k |{c ∈ 𝔹^k : S(u,c) ≠ none}| / 2^k = 1`.

유도되는 정책은 `π_S(u)(a) := lim_k q_k(a|u)`이고, 여기서 `q_k(a|u) := |{c ∈ 𝔹^k : S(u,c) = some a}| / 2^k`이다.

**정리.** A가 유한하면 `π_S`는 확률분포이고 `Policy.Computable`이다.

**증명.**
1. (i) 때문에 `q_k(a|u)`는 k에 대해 단조 증가하고 1 이하다. 따라서 극한 `p(a|u)`가 존재한다. 행동들에 대해 합하면 `Σ_a q_k(a|u)`는 멈춘 비율이고, (ii)에 의해 1로 간다. 그러므로 `Σ_a p(a|u) = 1`이다.
2. 각 k에서 `q_k(a) ≤ p(a)`이다(하한). 또 `p(a) = 1 − Σ_{b≠a} p(b) ≤ 1 − Σ_{b≠a} q_k(b)`이다(상한). 구간의 폭은 `w_k(u) := 1 − Σ_b q_k(b|u)`이고, k가 커지면 0으로 간다.
3. `approx(u, a, n) := q_{k*}(a|u)`로 둔다. 여기서 `k* := μk. w_k(u) ≤ 2^{-n}`이다. (ii)에 의해 모든 u에서 이런 k가 존재하므로 μ-탐색은 전함수다. `q_k`는 2^k개 동전열을 유한 열거해서 얻으므로 (u, k)의 계산 가능 함수다. 따라서 approx는 Computable이다(`Nat.rfind`, 각 단계는 Primrec).
4. `|approx − p(a)| ≤ w_{k*} ≤ 2^{-n}`이다. ∎

**주의.**
- (ii)는 **모든** 이력 u에서 필요하다. 도달 가능한 이력에서만 성립하면 μ-탐색이 다른 u에서 멈추지 않는다. 그 경우는 범위 밖으로 둔다.
- 멈추지 않을 확률이 양수인 샘플러(부분확률 정책)도 범위 밖이다. 이 경우 `p`는 하반계산 가능일 뿐이고 Def 1이 정의되지 않는다. `Open Problems`로 둔다.
- 𝒞판(오라클 X를 쓰는 샘플러)도 같은 증명이다. 쓰는 것은 C1, C2, C5와 μ-탐색이다. μ-탐색은 `ClosedClass`에 없는 연산이라 X판에서는 `Nat.RecursiveIn.rfind`로 별도 처리한다. Lean 범위는 `Computable`판만으로 충분하다.

## 5. Lean 타깃 초안 (잠금 대상)

| PID | 진술 | NonVacuity (§6.1-3) |
|---|---|---|
| P1 `AbstractImpossibility` | §2 정리 (𝒞 : ClosedClass 매개변수) + 따름정리 2개를 같은 파일에 `theorem`으로 | `Computable`과 `ComputableIn (oracleSet X)`의 `ClosedClass` 인스턴스. 3A NonVacuity 사전이 `CoversPure ∧ SelfDom`을 만족. 비계산 X에서 두 인스턴스가 서로 다른 클래스(엄격성) |
| P2 `BRClosedIncompatible` | §3 정리 | `rpsGame`과 3A NonVacuity 사전에서, DetEst를 빼면 정확 최적 정책이 존재(`exists_exact_bayes_optimal`). 따라서 정리가 공허하지 않고 날카롭다 |
| P3 `SamplerComputable` | §4 정리 | 진짜 무작위 샘플러(공정 동전으로 행동 0/1 선택)가 조건을 만족하고, 유도된 정책이 비결정론적(`0 < π < 1`) |

**잠금 전 확인할 것.**
1. Batch 3 결과물의 구조. P1의 작업량이 여기에 달려 있다.
2. `ClosedClass`를 구조체로 정의하면 gate가 Target의 `structure` 선언을 어떻게 다루는지. Challenge 쪽 정의는 comparator가 비교한다. NonVacuity 파일 쪽에서는 `inductive`와 `structure`가 거부되는 문제가 있다(Batch 3에서 확인). 그래서 NonVacuity에는 구조체를 새로 선언하지 말고 Target의 것을 재선언 없이 쓰는 방법을 찾아야 한다.
3. gate의 `non_vacuity: null` 문제(Batch 2·3 모두 해당)를 고친 뒤에 잠근다.
