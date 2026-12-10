# 과제 3A 종이 증명 — 임의의 결정론적 튜링 오라클 `X : ℕ → Bool` 상대화 불가능성

작성: 2026-12-10 (Batch 3 `got-batch3` 잠금 전). 대상 진술: `runs/got-batch3/problems/{P1,P2}/Target.lean`.
선행: Batch 2 `Library/GrainOfTruth/Games/{Task1b2,LSCUniversalMixture,UniversalLSCImpossibility}.lean`.

## 0. 요약

- **결론:** 3A는 참이다. Batch 2의 두 정리(`Task1b2Statement`, `LSCUniversalMixtureBridgeStatement`)를 증명하는 데 쓴 "계산 가능" 개념은 아래 **닫힘 성질 C1–C5에만** 쓰인다. `X`-계산 가능 함수 클래스 `𝒞_X := ComputableIn (oracleSet X)`도 C1–C5를 만족한다. 따라서 Batch 2 증명이 `Computable ↦ 𝒞_X`로 바꿔도 그대로 성립한다(상대화 원리, 정리 R).
- **핵심 아이디어 (왜 오라클이 안 구해주나):** 정책 클래스가 `X`만큼 강해지면 상대 클래스도 정확히 같은 `X`만큼 강해진다. 증명의 대각화 상대(카운터 상대, 블록 리플레이 상대)는 `π`의 근사기 `approx`에서 C1–C5만으로 조립된다. 그러므로 `approx ∈ 𝒞_X`이면 대각화 상대도 `𝒞_X`에 들어가 `CoversComputablePureOpponentsIn X`가 그것을 덮는다. 결정론적 오라클은 Purity(결정론적 근사기 → 순수 선택기)를 깨지 못한다.
- **새로 증명할 것:** (i) `𝒞_X`의 닫힘 C2·C3·C5 (C1은 Mathlib `Computable.computableIn`) (§3), (ii) `Nat.RecursiveIn (oracleSet X)`의 코드 열거 (§5), (iii) 비공허성·엄격성 (§7, **Lean 완료**).
- **Lean 비용 (실측 근거, §9):** Mathlib의 `ComputableIn` API는 `const/id/fst/snd/unpair/succ/sumInl/sumInr`뿐이고 **`comp`·`pair`·`nat_rec`가 없다**. 기존 informal의 "~40–60줄, verbatim"은 과소추정이다. 닫힘 계층 + 8개 계산가능성 보조정리의 `X`판이 필요하다.

## 1. 진술

`O_X := {n ↦ some (if X n then 1 else 0)}`, `𝒞_X(f) :⇔ ComputableIn O_X f`.

- **P1 (`Task3ARelativizedStatement`).** ∀ X, ∀ m n ≥ 1, ∀ Index, ∀ P, `CoversComputablePureOpponentsIn X P` → `PreprocessorSelfDominatingIn X P` → ∀ G : `RewardableZeroCounterGame m n`, ∃ ε > 0, ∀ δ ∈ [0,1), ∀ π (`PolicyComputableIn X π`), ∃ h ρ, `PolicyComputableIn X ρ` ∧ `0 < π.historyMass h` ∧ `0 < G.evidence P h` ∧ `V^π_δ(h) + ε < V^ρ_δ(h)` (정규화 가치).
- **P2 (`Task3AUniversalMixtureBridgeStatement`).** ∀ X, ∀ m n ≥ 1, ∃ P : `FiniteSemimeasurePrior m n (List Bool)`, `CoversLSCOpponentsIn X P ∧ CoversComputablePureOpponentsIn X P ∧ PreprocessorSelfDominatingIn X P`.
- **E2E (런 이후 합성, Batch 2 `UniversalLSCImpossibility`와 같은 방식).** ∀ X, 모든 `X`-l.s.c. 확률 상대를 덮는 `ξ^X_lsc`에 대해 P1의 균일 불가능성이 성립한다.

양화 순서는 Batch 2와 같다: `ε`는 `(X, m, n, P, G)` 다음, `δ`와 `π` 앞. 계산 가능한 `X`나 특정 `X` 하나로의 축소는 없다(§6.2 Batch 3 게이트 충족).

## 2. 상대화 원리

**정의 (닫힌 클래스).** `𝒞`는 `Primcodable` 타입 사이 전함수들의 술어다. 아래를 만족하면 *닫혔다*고 한다.

| | 성질 | 내용 |
|---|---|---|
| C1 | 계산 가능 포함 | `Computable f → 𝒞 f` |
| C2 | 합성 | `𝒞 f → 𝒞 g → 𝒞 (g ∘ f)` |
| C3 | 쌍 | `𝒞 f → 𝒞 g → 𝒞 (fun a => (f a, g a))` |
| C5 | 매개 원시재귀 | `𝒞 s → 𝒞 t → 𝒞 (fun (a, k) => Nat.rec (s a) (fun y acc => t (a, y, acc)) k)` |

**파생 규칙** (C1–C3·C5에서 바로 나옴; 모든 함수가 전함수라 "선계산 후 선택"이 가능하다):
- D1 `cond`/`ite`: `cond (c a) (f a) (g a) = sel (c a, f a, g a)`, `sel`은 계산 가능(C1) → C3·C2.
- D2 `Option.casesOn o (b a) (fun i => k (a, i))`: `k (a, o.getD 0)`을 미리 계산하고 계산 가능한 선택으로 고른다. `k`의 인자로 쓰려면 `o.getD 0`이 C2로 `𝒞`에 있어야 한다.
- D3 리스트 사상 `List.map f` (`𝒞 f`이면): C5로 `M(l, k) := map f (take k l)`을 정의한다. 다음 단계는 `acc ++ [f (l.getD k d)]`이고, `f (l.getD k d)`는 C1–C3로 `𝒞`에 든다. `map f l = M(l, |l|)`이 C2. (`α`가 공이면 자명하다.)
- D4 고정 유한 묶음: `m`이 고정일 때 `Fin m → β` 벡터 `(f₀ a, …, f_{m-1} a)`는 C3를 m번 쓰면 된다. `Fin` 정의역 함수(`Primrec.dom_finite`)는 C1.
- D5 고정 리스트 위 유한 탐색 (`computable_select_of_list`): 테스트 값의 유한 묶음(D4) 뒤에 계산 가능한 선택(C1)을 둔다.

**정리 R (상대화 원리).** `Task1b2Statement`의 Batch 2 증명에서 `Computable`과 `π.Computable`을 닫힌 클래스 `𝒞`와 `π.Computable_𝒞`(`approx ∈ 𝒞`)로 바꾸고, 가정 두 개를 `𝒞`판으로 바꾸어도 증명은 성립한다.

*증명.* 증명에서 계산가능성이 **소비/생산**되는 곳은 아래가 전부다(`Task1b2.lean`·`FiniteGames.lean`·`Core/Computability.lean`·`Semimeasure/InitialBayes.lean` 전수 grep, 2026-12-10). 각각 C1–C5와 D1–D5로 재현된다. 가치·증거·마커 트리·할인 추정 같은 나머지 보조정리는 전부 의미론적이라(계산가능성 가정 없음) 그대로 쓴다.

| 사용처 | 무엇을 만드나 | `𝒞` 판 근거 |
|---|---|---|
| `Policy.Computable.exists_pure_selector` (counter_prediction L69, near_one L592, n8 L1008) | 순수 선택기 `select` | 테스트 `meetsThreshold ∘ approx ∘ (id, const)`: C1–C3. 선택은 D5 |
| `exists_bucket_approx` | `pHat : Enc → Fin m → Fin (M+1)` | `probabilityBucket ∘ approx ∘ (u, r, M)`: C1–C3. 벡터는 D4 |
| `exists_selector` (large_discount_bounded L1204) | `pick ∘ pHat` | `dom_finite pick` C1 + C2 |
| `exists_computable_stage_tools` | `detect, base, bestAct, bestOpp` | 각각 `(dom_finite g) ∘ pHat`: C1 + C2 |
| `block_replay_computable` | 블록 리플레이 상대 `moveSelect` | `firstDetection`과 `aligned`는 D3(range 위 사상) + Primrec 후처리(C1). `marker` 분기는 D1, `Option` 분기는 D2 |
| counter 상대 (L73, L594, L1363) | `G.counterMove ∘ select` | `dom_finite counterMove` C1 + C2 |
| `cut_computable`, `finiteMarkerCut_computable` | 자기지배에 넣는 전처리기 | 오라클 불필요: C1 |
| `ChronologicalPrior.forceAction_computable` (L1061, L1423) | `forceAction π h r` | `cond (u = h.encode) fixed approx`: D1 |
| `Policy.computable_pure` (L238, L699, L1058, L1087) | 비교자 `ρ`(상수 또는 `bestAct` 순수) | 근사기 `if a = select u then 1 else 0`: C1–C3 |

가정의 사용처는 모두 위 표의 함수들뿐이다. `cover`는 `counterMove ∘ select`와 `moveSelect`에, `hself`는 `cut`과 `finiteMarkerCut`에 쓰인다. 이 함수들이 `𝒞`에 있으므로 `𝒞`판 가정이 그대로 적용된다. 결론에 필요한 `ρ`의 계산가능성도 표의 마지막 두 줄로 `𝒞`판이 나온다. 사전 가중치에 대한 계산가능성 가정은 Task1b2에 없다(`HasComputableWeights` 미사용). ∎

**주의 (레드팀 포인트 R-1).** 위 전수표는 식별자 grep에 근거한다. `Computable` 또는 `.Computable`을 반환하는 다른 보조정리가 간접 호출로 끼어 있으면 표가 불완전할 수 있다. 다만 그런 경우에도 결론은 같다. Batch 2 증명은 `Code` 열거·보편성·s-m-n을 쓰지 않는다(P1은 UTM 없음). 그래서 `Computable`에 관한 사실은 결국 Mathlib의 닫힘 보조정리 조합이고, 그 조합은 C1–C5로 재현된다. Lean 단계에서 `X`판을 만들다 보면 빠진 것이 자동으로 드러난다.

## 3. `𝒞_X`는 닫혀 있다

표기: `F_f(n) := (decode n).bind (a ↦ some (encode (f a)))`. 정의상 `𝒞_X f ⇔ Nat.RecursiveIn O_X F_f`.

- **C1.** Mathlib `Computable.computableIn` (`Nat.Partrec.recursiveIn`의 귀결).
- **C2.** `Nat.RecursiveIn.comp`로 `n ↦ F_f(n) >>= F_g`를 얻는다. `decode n = some a`이면 `F_f(n) = some (encode (f a))`이고, `encodek`에 의해 `F_g(encode (f a)) = some (encode (g (f a)))`이다. `decode n = none`이면 양쪽 다 `none`이다. 따라서 `= F_{g∘f}`이고 `of_eq`로 끝난다.
- **C3.** `Nat.RecursiveIn.pair`로 `n ↦ Nat.pair <$> F_f n <*> F_g n`을 얻는다. `decode n = some a`이면 `some (Nat.pair (encode (f a)) (encode (g a))) = some (encode (f a, g a))`이다(`Prod`의 `Encodable`은 `Nat.pair`). `none`이면 둘 다 `none`이다.
- **C5.** `Nat.RecursiveIn.prec`는 `p ↦ let (a,k) := unpair p; k.rec (f a) (fun y IH => IH >>= i ↦ h (pair a (pair y i)))`를 준다.
  - `f := n ↦ decode n >>= a ↦ encode (s a)`는 C2로 X-재귀다.
  - `h := q ↦ (a, y, i) := (decode, id, decode) 해석 후 encode (t (a, y, i))`는 C2·C3와 Primrec 디코딩(C1)으로 X-재귀다.
  - `k`에 대한 귀납으로 `prec`의 값이 `some (encode (Nat.rec (s a) … k))`임을 보인다. 매 단계 `IH = some (encode acc)`이고 `decode (encode acc) = some acc`이므로 성립한다.
  - 마지막으로 입력 `(a, k) ↦ pair (encode a) k`(C1)와 합성(C2)한다.

  이는 Mathlib `Partrec.nat_rec`의 증명과 같은 구조다. 그 증명은 `Nat.Partrec`의 생성자와 원시재귀 접착만 쓰고, 그 생성자는 모두 `Nat.RecursiveIn`에 있다. ∎

## 4. P1 증명

`X`, `m n`, `P`, `G`를 고정하고 정리 R을 `𝒞 := 𝒞_X`에 적용한다(§3). `𝒞_X`판 가정은 정확히 `CoversComputablePureOpponentsIn X P`, `PreprocessorSelfDominatingIn X P`이고, `π.Computable_𝒞`는 `PolicyComputableIn X π`이다. 따라서 Batch 2와 같은 `ε := min(ε_small, ε_large)`가 나온다. 이 `ε`는 `G`(작은 할인 `βα/4`)와 `P`(큰 할인 쪽은 `cut`에 대한 자기지배 상수 `c`)에 의존하고 `δ`, `π`에는 의존하지 않는다. 경우 분해도 Batch 2와 같다.

1. **작은 할인** `δ < δ₀`: 카운터 예측. `select ∈ 𝒞_X`이므로 `counterMove ∘ select`가 덮이고, 한 단계 이득 `βα/4`가 나온다.
2. **큰 할인, `δ ≥ δ₁`, 결정론적 이력**: `cut` 자기지배와 카운터 상대(`task1b2_near_one_deterministic`).
3. **큰 할인, `δ ≥ δ₁`, 무작위 이력**: 블록 리플레이 상대 `moveSelect ∈ 𝒞_X`(D1–D3)와 마커 하한(`n6`/`n8`).
4. **큰 할인, `δ₀ ≤ δ < δ₁`**: `exists_selector` + `forceAction` 비교자 + 꼬리 안정성(`task1b2_large_discount_bounded`).

각 경우의 비교자 `ρ`는 상수 순수 정책, `bestAct` 순수 정책, `forceAction π h r` 중 하나다. 셋 다 `PolicyComputableIn X`이다(표 마지막 두 줄). ∎

**의미.** 결정론적 오라클은 아무리 강해도(`0'`, `0^(ω)`, 임의의 비계산적 `X`) 계산 가능한 진리의 알갱이를 되살리지 못한다. 오라클 강도가 정책과 상대에 대칭으로 들어가기 때문이다. 반사 오라클의 본질적 힘은 튜링 차수가 아니라 Purity 파괴(비결정적 동점 무작위화)라는 PLAN의 가설 B 수정판과 맞는다.

## 5. P2 증명 (`ξ^X_lsc` 존재)

Batch 2 `LSCUniversalMixture.lean`은 `Nat.Partrec.Code`를 아래 두 사실로만 쓴다. (a) `Encodable`한 코드 타입과 평가기, (b) `Computable f`이면 `f`를 계산하는 코드가 있다(`exists_run`). `X`판은 이렇다.

- **코드.** `X`-재귀 함수의 코드 타입 `C_X`와 평가기 `eval_X`를 둔다. `Nat.RecursiveIn O_X f`에 대한 귀납으로 `∃ c, eval_X c = f`를 보인다. 생성자마다 한 줄이고, oracle 경우는 `O_X`가 단원집합이라 `g`가 그 하나뿐이다.
  - 구현 메모: NonVacuity 파일에서는 gate가 `inductive` 선언을 거부하므로 Mathlib `Nat.Partrec.Code`를 재해석했다. `rfind' zero`를 oracle 질의로 읽고, rfind 경우는 `comp c (pair left right)`로 패딩해 겹침을 피한다. Library 쪽 증명에서는 전용 `inductive`를 써도 된다.
- **`run_X c x fb`**: `eval_X c (encode x)`를 디코딩하고 실패하면 `fb`. `𝒞_X f`이면 `∃ c, run_X c · · = f` (`exists_run`의 `X`판, `encodek`).
- **사전.** Batch 2와 같은 단항 접두 부호 `baseBits k`, `wrapBits k`와 Kraft 부등식을 쓴다.
  - `baseBits (encode c)`: `X`-l.s.c. 커널 `lscKernel_X c`. `safeVal` 단조 클리핑으로 반측도를 보장한다.
  - `wrapBits (encode c) ++ p`: `wrapKernel (run_X c) (kernel p)`.
  - 무게는 `2^{-|p|}`.
- **CoversLSCOpponentsIn X.** `ν`가 `X`-l.s.c.이면 근사기 `approx ∈ 𝒞_X`의 코드 `c`로 `lscKernel_X c = ν`가 된다. Batch 2 `exists_lscKernel`의 증명은 의미론적이다.
- **CoversComputablePureOpponentsIn X.** 순수 `move ∈ 𝒞_X`의 지시 근사기 `(u,b,t) ↦ if b = move u then 1 else 0`는 C1–C3로 `𝒞_X`에 든다. 따라서 `X`-l.s.c.이고 위 성질로 덮인다. (C2·C3가 여기서도 필요하다.)
- **PreprocessorSelfDominatingIn X.** `f ∈ 𝒞_X`의 코드를 `c`라 하고 `q := wrapBits (encode c)`로 둔다. `emb p := q ++ p`, `c_dom := 2^{-|q|}`이다. Batch 2 `prior_wrap`과 같다. ∎

## 6. E2E 합성

`ξ^X_lsc := P2가 주는 P`를 P1에 대입한다. ∀ X, ∀ m n, ∀ G, ∃ ε > 0, ∀ δ, ∀ `X`-계산 가능 π, 도달 가능한 이력에서 `ε`-열등이다. 비공허성 쪽 E2E로는 `ξ^X_lsc`가 진짜 확률 상대(`0 < moveMass < 1`)를 포함하고, RPS에서 `π`의 계산가능성을 빼면 정확한 베이즈 최적 정책이 존재함을 묶는다. Batch 2 `universal_lsc_non_vacuity_and_sharpness`를 따른다.

## 7. 비공허성 · 엄격성 · 날카로움 (P1 `NonVacuity.lean`, Lean 완료)

2026-12-10에 다시 썼다. 이전 판은 "오라클 비트가 `X`-계산 가능"과 "RPS 정확 최적 정책 존재"만 보였다. 그래서 P1의 가정이 만족 가능한지는 보이지 못해 §6.1-3 기준에 미달했다. 새 정리 `task3a_p1_non_vacuity`는 **모든** `X`(비계산적 포함)에 대해 다음을 보인다.

1. **가정 동시 만족.** ∀ m n ≥ 1, 구체 사전 `priorNV X m n`이 `CoversComputablePureOpponentsInNV X ∧ PreprocessorSelfDominatingInNV X`를 만족하고, 양의 무게를 가진 진짜 확률 성분(`moveMass = 1/(2n)`, `0 < · < 1`)을 포함한다. 위 §5의 코드 + 접두 부호 구성(l.s.c. 부분만 제외).
2. **정책 존재.** `X`-계산 가능 정책이 존재하므로 `∀ π`가 공허하지 않다.
3. **엄격성.** `¬ Computable X`이면 `X`-계산 가능하지만 계산 불가능한 순수 상대가 존재한다(`u ↦ if X |u| then 1 else 0`, `n ≥ 2`). 상대화된 상대 클래스가 원래 클래스를 진짜로 넘는다. 이것으로 3A가 Batch 2의 재진술이 아님을 Lean으로 확인한다.
4. **날카로움.** `rpsGame`과 `priorNV X 3 3`에서 `π`의 계산가능성을 빼면, 모든 `δ ∈ [0,1)`에 대해 정확한 베이즈 최적 정책이 존재한다.

검증: `lake env lean` 오류·경고 0, `sorry` 0, 공리 `[propext, Classical.choice, Quot.sound]`, gate `LakeBackend.check` → `ok`.

P2의 `NonVacuity.lean`(모든 `X`에서 균등 1/3 확률 상대가 `X`-l.s.c.)은 그대로 둔다. P2에는 가정이 없어서, 덮는 클래스가 비공허하다는 것으로 충분하다. 엄격성은 P1 쪽 3번이 맡는다.

## 8. 레드팀 체크리스트 (잠금 전 자체 점검)

| # | 질문 | 판정 |
|---|---|---|
| R-1 | 정리 R의 사용처 표가 완전한가 | grep 전수, 간접 호출 위험은 §2 주의 참조. Lean `X`판 작성 시 자동 검출 |
| R-2 | `oracleSet X`가 표준 `X`-계산가능성인가 | 특성함수 오라클(전함수 0/1). `Nat.RecursiveIn`은 Mathlib 표준 정의 |
| R-3 | 약한 corollary 기각 기준 (§6.1) | 게임 `∀ m n G`, 가정 제거 없음, `ε`는 `δ`·`π` 앞, `NonVacuity` sorry 0, 도달 가능 이력·정규화 가치 유지 |
| R-4 | `∀ X`인가 | 예. 계산 가능 `X`로 제한 없음. 비계산 `X`에서 비공허·엄격성 Lean 증명 |
| R-5 | `ε`가 `X`에 의존해도 되나 | 진술상 `∃ ε`가 `X` 뒤에 있으므로 허용(Batch 2와 동일 형태). `X`-균일 `ε`는 이 배치의 주장이 아님 |
| R-6 | P2 없이 P1 가정이 공허할 위험 | §7-1로 해소 (P2와 독립) |
| R-7 | `Nat.RecursiveIn`의 `rfind`가 증명에 필요한가 | 닫힘 C1–C5에는 불필요하다. 코드 열거(§5)에서만 생성자로 등장 |

갭: 없음(자체 점검). 독립 레드팀 교차검증은 아직 안 했다. §6.2 기준상 Lean으로 닫히면 종이 레드팀 PASS가 필수는 아니다.

## 9. Lean 작업 계획 (무인 루프 안내, `P1/informal.md`에 반영)

1. **닫힘 계층** (`ComputableIn O`): C2 `comp`, C3 `pair`, C5 `nat_rec`, 파생 D1 `cond`, D2 `option_casesOn`, D3 `list_map`(또는 `range_map`), D4 `vector_ofFn`. 예상 150–300줄. `Nat.RecursiveIn.of_eq`와 `Encodable.encodek`가 주 도구다.
2. **`X`판 보조정리 8개**: `exists_pure_selector_in`, `exists_bucket_approx_in`, `exists_selector_in`, `exists_stage_tools_in`, `block_replay_computableIn`, `forceAction_computableIn`, `policy_pure_in`, 그리고 `cut`/`finiteMarkerCut`(C1). 원본 증명의 `Computable.*`를 1번 계층으로 기계적으로 치환한다.
3. **Task1b2 본문**: 의미론 보조정리는 `Library.GrainOfTruth.Games.Task1b2`·`FiniteGames`에서 import해 재사용하고, 가정·계산가능성이 걸린 보조정리만 `X`판으로 다시 쓴다.
4. **P2**: 코드 열거 + `exists_run_in` + Batch 2 구성 치환. 1번의 C2·C3가 `pure_is_lsc_in`에 필요하다.
