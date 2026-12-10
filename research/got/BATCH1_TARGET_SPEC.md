# GoT Batch 1 Target 잠금 명세 및 후속 배치 로드맵

작성: 2026-12-09  
기준 문서: [`PLAN.md`](PLAN.md) · [`PRIOR.md`](PRIOR.md) · [`14_과제1_보편기계_정의_확인_2026-12-09.md`](literature/14_과제1_보편기계_정의_확인_2026-12-09.md) · [`15_새로움_확인_T2plus_2026-12-09.md`](literature/15_새로움_확인_T2plus_2026-12-09.md) · [`remaining_implementation_plan.md`](../../context/remaining_implementation_plan.md)

---

## 0. 실행 전략 (Batch 분할 결정)

Phase 6 원안은 4문제를 한 번에 잠그고 돌리는 것이었으나, 현재 종이 단계에서 닫힌 과제와 열려 있는 과제가 명확히 갈리므로 **2단계 배치**로 나눈다.

- **Batch 1 (지금 바로 잠금 → 첫 실전 무인 루프):**
  1. **`P1` (`T2Plus`)**: 측도 믿음 + 양수 보안가치 `RewardableZeroCounterGame`의 `δ·P`-균일 불가능성 (**최우선 주 타깃**)
  2. **`P2` (`Task1a`)**: `adjunction`-보편 접두 기계 ⇒ `FinitePrefixFreeUTM` (`Def 2(ii)`) 유도 (**워밍업 / 파이프라인 검증 + 프리프린트 문구 수정 근거**)
- **Batch 2+ (Batch 1 완료 후 진행 — 종이 확정 뒤 잠금):**
  1. **과제 1b + 2** (확률 상대 / 보편 혼합 `ξ`)
  2. **과제 3A** (결정론적 튜링 오라클 `X` 상대화)
  3. **잔여 T2 (0-보안 `(G1)–(G4)` / 일반 MM) 및 Target 2b (`∀ U^O`)**

Batch 1을 먼저 완주해 실제 Mathlib + `GrainOfTruth` 규모에서의 `lake comparator` 비용·토큰·정지조건·`Library/` 승격 흐름을 실측한 뒤, Batch 2+를 종이에서 닫히는 순서대로 투입한다.

---

## 1. Lean 기반 이식 및 실측 상태 (`experiment-workspace/lean_proj`)

- **이식 경로:** `~/dev/experiment-workspace/lean_proj/Library/GrainOfTruth/{Core,Semimeasure,Games}/`
  - `Library/` 하위에 배치해 `harness-gate`의 `gate lock`이 기존 `GrainOfTruth` 모듈 전체를 SHA-256으로 자동 보호하도록 함.
  - 내부 import는 `import Library.GrainOfTruth.*`로 일괄 치환(구 `Target.lean`/`Attempt.lean` 제외, 검증 완료된 30개 모듈만 이식).
  - Lean 4.36.0 + Mathlib `v4.36.0` (`lake-manifest.json` 고정, `.lake/packages` 클론 완료).
- **빌드 / `lake comparator --paranoid` 실측 (2026-12-09):**
  - `lake build Library.GrainOfTruth.Games.FiniteGames`: **40s** (6,163 jobs, 캐시된 Mathlib `v4.36.0` 기반, 에러 0)
  - `sandbox-exec` + `lake comparator --paranoid` (`T3FiniteStatement` / `t3_finite_proof` 전체 검증, 외부 커널 5종 + 공리 감사 포함): **`status=ok`, 57.55s** (기본 타임아웃 600s 대비 충분)
  - **발견 및 수정한 이슈:** `lake-manifest.json`에 git 의존성(`mathlib`)이 추가되자 `sandbox-exec` 안에서 `lake`가 호출하는 `git`이 `~/.gitconfig` 읽기를 시도해 차단(`exit 128`)되는 문제가 발견됨. `~/dev/harness-gate/gate/lean_verify.py`의 `env`에 `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_CONFIG_NOSYSTEM=1`을 추가해 샌드박스 완화 없이 해결.

---

## 2. Batch 1 Target 잠금 명세 (Phase 6 입력)

각 문제는 `runs/<run_id>/problems/<pid>/` 아래에 다음 5개 파일을 준비하고, 사람 검토 후 `gate lock`으로 SHA-256을 잠근다.

```text
problems/<pid>/
├── Target.lean       # 목표 정리 진술 (sorry 0, 정의 + Prop 진술)
├── Negation.lean     # ¬ TargetStatement (DISPROVED 분기 지원)
├── NonVacuity.lean   # 공허 아님 + 결론 비자명성 + 계산가능성 날카로움(sharpness)
├── informal.md       # 수학적 진술, 증명 스케치/재사용 부품, 상수 주의사항
└── lit_brief.md      # 선행문헌 대조, 위치짓기, 주장 금지 목록
```

공통 진술 설계 제약 ([literature/08](literature/08_다음_타깃_브리프.md) §4, [PRIOR.md](PRIOR.md) §6):
- **균일 최적성** (`0 < π.historyMass h`, `0 < G.evidence P h`인 도달 가능 이력). ex ante / on-path 금지.
- **정규화 가치 단위** `(1 - δ) * V` (`G.normalizedValue`).
- **임의의 계산 가능 무작위 정책** (`π.Computable`) 포함.
- **금지 꼼수 BANNED-01~04 차단**: 모든 `Target.lean`에 `NonVacuity.lean`을 쌍으로 요구.

---

### 2.1 `P1` — `T2Plus` (양수 보안가치 측도판, 최우선)

#### 목표 진술 모양 (`Target.lean`)

`Library.GrainOfTruth.Games.FiniteGames`의 `RewardableZeroCounterGame`, `FiniteOpponentSemimeasure`, `FiniteSemimeasurePrior`를 그대로 재사용한다.

- **측도 사전 조건 (`IsMeasurePrior`)**:
  - 각 성분이 매 이력에서 확률측도: `∀ i h, (∑ b : Fin n, (P.kernel i).moveMass h b) = 1`
  - 사전 가중치 합이 1: `(∑' i, P.weight i) = 1`
  - *(주의: 확률적 상대 성분이 섞여 있어도 허용한다.)*
- **결정론 계산 가능 상대 포괄 조건 (`CoversComputablePureOpponents`)**:
  - `∀ move : EncodedHistory (Fin m) (Fin n) → Fin n, _root_.Computable move → ∃ i, 0 < P.weight i ∧ P.kernel i = ofPureOpponent (fun h => move h.encode)`
- **양수 유리수 보안 혼합 조건 (`HasPositiveSecurityMix`)**:
  - `q : Fin m → ℚ`, `∀ a, 0 ≤ q a`, `(∑ a, q a) = 1`, `∃ g : ℝ, 0 < g ∧ ∀ b : Fin n, g ≤ ∑ a : Fin m, (q a : ℝ) * (G.payoff a b : ℝ)`
- **주 정리 진술 (`T2PlusStatement`)**:
  - `∀ (m n : ℕ) [NeZero m] [NeZero n] (G : RewardableZeroCounterGame m n) (q : Fin m → ℚ) (hq_nonneg : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1) (g : ℝ) (hg : 0 < g) (hsec : ∀ b, g ≤ ∑ a, (q a : ℝ) * (G.payoff a b : ℝ)),`
    `∃ ε : ℝ, 0 < ε ∧`
      `∀ (Index : Type) (P : FiniteSemimeasurePrior m n Index),`
        `IsMeasurePrior P → CoversComputablePureOpponents P →`
        `∀ δ : ℝ, 0 ≤ δ → δ < 1 →`
          `∀ π : Policy (Fin m) (Fin n), π.Computable →`
            `∃ (h : History (Fin m) (Fin n)) (ρ : Policy (Fin m) (Fin n)),`
              `ρ.Computable ∧ 0 < π.historyMass h ∧ 0 < G.evidence P h ∧`
              `G.normalizedValue P π δ h + ε < G.normalizedValue P ρ δ h`
- **설계 체크포인트**:
  - `ε`가 `δ`와 `P` **모두에 무관**하게 양화된다(`G, q, g` 뒤, `P, δ, π` 앞).
  - `Index : Type`으로 universe를 고정해 `lake comparator` 호환성 문제를 피한다.
  - `τ < min (μ / 16) (min (1 / 16) (g / 4))` 같은 증명용 상수 조건은 `Target.lean`에 넣지 않고 증명 내부에서만 선택한다.

#### `NonVacuity.lean` 요구사항 (3×3 RPS 또는 2×2 MP 인스턴스)

`t3_finite_non_vacuity` 패턴을 따라 다음 4가지를 모두 증명한다:
1. **구체적 측도 사전 존재**: `Index = ℕ` (또는 `List Bool`) 위에 모든 계산 가능 결정론 상대를 양수 가중치로 포함하는 구체적 `P`가 `IsMeasurePrior P ∧ CoversComputablePureOpponents P`를 만족한다. (BANNED-04 차단)
2. **구체적 양수 보안가치 게임 인스턴스**: `rpsGame` (`m = n = 3`, `q = fun _ => 1 / 3`, `g = 1 / 2`)가 조건을 만족한다.
3. **구체적 도달 가능 손실**: 계산 가능한 `playRock`, `playPaper`에 대해 비어 있지 않은 도달 가능 이력 `h`에서 `δ = 0`일 때 `1 / 4` 초과의 엄격 손실이 발생한다.
4. **계산 가능성 날카로움(sharpness)**: `∀ δ ∈ [0, 1)`, 비계산적 정확 베이즈 최적 정책 `πStar`가 존재한다(`exists_exact_bayes_optimal` 재사용).

#### `informal.md`에 넣을 핵심 증명 부품 (2개의 새 보조정리)

기존 `FiniteGames.lean`의 `undetected_safe_value`, `detected_mixture_loss`, `small_discount_marker_gain`, `exists_pure_selector`는 추상 `FiniteSemimeasurePrior` 위에 작성되어 있다. 새로 필요한 핵심 보조정리는 2개뿐이다:
1. **일반 사전판 `marker_tree_evidence_floor`**: UTM의 `prefixCompile` 없이, `K`가 `P` 안에서 양수 가중치 성분(`0 < P.weight i_K`)이라는 사실과 증거 단조 감소만으로 마커 트리 증거 바닥 `c > 0`을 확보(확률 성분이 섞여 있어도 `evidence ≥ weight(i_K) * historyMass(K)`로 성립).
2. **측도 사전에서 상수 보안 혼합 정책 `C_sec ≡ q`의 가치 하계**: `IsMeasurePrior P` 아래에서 매 라운드 `∑ b, predictReal P w b = 1`이므로 `G.normalizedValue P C_sec δ h ≥ g`, 그리고 `q`가 유리수이므로 `C_sec.Computable`. 무감지 분기에서 `F_s < 2τ + 3a < g - τ`와 결합하면 `P`와 `δ` 모두에 무관한 `ε_G`가 나온다.

#### `lit_brief.md` 핵심 내용

- 선점 문헌 없음([15](literature/15_새로움_확인_T2plus_2026-12-09.md)).
- 정확한 위치: **"Nachbar (1997, Remark 7)이 매칭 페니에 대해 증명 없이 언급한 주장의 증명 + 양수 보안가치 zero-counter 게임 일반화 + `δ·P` 균일성 + Lean 형식화."**
- 주장 금지: "Nachbar Remark 7 완전 해결", "일반 MM 측도판 해결"로 쓰지 않는다(0-보안 및 일반 MM은 Batch 2+ 잔여 T2로 남김).

---

### 2.2 `P2` — `Task1a` (`adjunction ⇒ Def 2`, 워밍업 / 보조정리)

#### 목표 진술 모양 (`Target.lean`)

[14_과제1_보편기계_정의_확인_2026-12-09.md](literature/14_과제1_보편기계_정의_확인_2026-12-09.md) §2.1–2.2(WSH Def 2)를 우리 게임 모형(`EncodedHistory (Fin m) (Fin n) →. Fin n`)에 맞게 구조체로 정의한다:

- `AdjunctionPrefixMachine m n`:
  - 접두 자유 코드로 인덱싱된 계산 가능 열거 `{T_i}`와 self-delimiting 접두 부호 `I : ℕ → List Bool` (접두 자유),
  - 임의의 계산 가능 전처리 `f`에 대해 `T_f(p, u) = U.eval p (f u)`를 계산하는 인덱스 `j`가 존재,
  - `p ∈ dom(U) ↔ I(i) ++ p ∈ dom(U)` (또는 `dom(T_f) = dom(U)`) 및 `U.eval (I(i) ++ p) u = T_i(p, u)`.
- **주 정리 (`Task1aStatement`)**:
  - 모든 `AdjunctionPrefixMachine m n`으로부터 `FinitePrefixFreeUTM m n`을 구성할 수 있고, 따라서 `t3_finite_proof`의 결론이 모든 adjunction-보편 접두 기계에 그대로 적용된다.
- **`NonVacuity.lean`**: 구체적 `AdjunctionPrefixMachine 3 3` 인스턴스 존재 증명.
- **완료 후 문서 반영**: 프리프린트 Definition 2 뒤 문단 및 §7 "Prefix compilation" 문구 수정.

---

## 3. Batch 2+ 로드맵 (Batch 1 완료 후 진행)

아래 3개 과제는 **Batch 1(`T2Plus`, `Task1a`)의 무인 루프 및 승격이 끝난 다음** 착수한다. 모두 아직 종이에서 정의/참거짓 또는 Mathlib 기반 비용이 닫히지 않았으므로, 바로 Lean 루프에 넣지 않고 종이 단계부터 밟는다.

| 순서 | 과제 | 현재 상태 | Batch 2+ 진입 조건 (종이에서 먼저 닫을 것) | 수단 |
|---|---|---|---|---|
| **1** | **과제 1b + 2** (확률 상대 / 보편 혼합 `ξ`) | OPEN (~60–75%) | `finiteMarkerCut` 래퍼를 환경 수준으로 옮긴 `ν`가 l.s.c.인지(조건부 l.s.c. vs 결합 l.s.c., LH15c Thm 6) 종이 세션으로 확정 | 종이 세션 → 닫히면 Lean `Target.lean` 잠금 |
| **2** | **과제 3A** (결정론적 튜링 오라클 `X` 상대화) | TRUE 예상 (~98%, 종이) | 종이 증명 확정 후, Mathlib v4.36 `ComputableIn` 조합기/`OracleCode` 부재(`RecursiveIn.lean`) 구축 비용을 평가해 Lean 이식 vs 종이 마감 결정 | 종이 먼저 → 비용 보고 Lean 여부 결정 |
| **3** | **잔여 T2 (0-보안 `(G1)–(G4)` / 일반 MM) & Target 2b (`∀ U^O`)** | OPEN (~55–60%) | 종이 탐색으로 참/거짓 방향(새 전략 vs 반례)부터 확인. 특히 잔여 T2는 Mathlib에 Blackwell–Dubins merging이 없음 | 잔여 T2: 종이 전용 / Target 2b: 종이 탐색 먼저 |

---

## 4. Batch 1 실행 직전 체크리스트

- [x] `GrainOfTruth` 30개 모듈을 `experiment-workspace/lean_proj/Library/GrainOfTruth/`로 이식 및 import 정리
- [x] `lake build Library.GrainOfTruth.Games.FiniteGames` (40s) 및 `lake comparator --paranoid` (57.55s) 실측 완료
- [x] `P1` (`T2Plus`) 5종 파일 작성, 독립 레드팀 PASS, Lean 4.36.0 + `lake comparator --paranoid` (43.45s) 검증 완료
- [x] `P2` (`Task1a`) 5종 파일 작성, 독립 레드팀 PASS, Lean 4.36.0 + `lake comparator --paranoid` (41.23s) 검증 완료
- [x] `gate lock`으로 `Library/` 및 `problems/{P1,P2}` SHA 잠금 완료 (`gate_sha=7af3fbf`)
- [x] `gate canary` 5/5 PASS 및 `got-batch1/run_config.json` 생성 완료
- [x] 실 모델용 `pools.got-batch1.json` 작성 및 `agy`/`codex` 어댑터 정비 완료
- [x] `harness init --overwrite` & `harness preflight` PASS → `caffeinate -i harness run ...` 완료 (2026-12-09 22:11 종료, 사람 개입 0)

---

## 5. Batch 1 실행 결과 (`got-batch1`, 2026-12-09 완료)

- **최종 판정 (`final_state.json`)**: `P1` (`T2Plus`) = **`SOLVED`**, `P2` (`Task1a`) = **`SOLVED`**
- **결정론적 재현 (`harness replay`)**: `events=122`, `ssd_hash=6a0f08a4012fed06d4cf4ffa9995210497c2a32cd143f20048bdacf9ecb5fad1`, `matches_final_state=true` (100% 일치)
- **문제별 소요 (`eval/report.md`)**:
  - `P1` (`T2Plus`): 164 calls, 23,946.35s (~6h 39m), input 13,483,439 tok / output 3,622,985 tok
  - `P2` (`Task1a`): 13 calls, 779.33s (~13m), input 464,162 tok / output 139,145 tok
- **게이트 & 검증 통계**:
  - Gate: `PASS=20`, `FAIL=2`, **`VIOLATION=0`** (해킹/변조 위반 0건; 전체 위반 1건은 `redteam` `schema=1`)
  - Paper verdicts: `PASS=8`, `GAP=16`, `FALSE=4` / Split assembly: `12/14` (85.7%)
  - 총 토큰: input 14,665,402 (cached 12,097,773), output 3,972,631 (reasoning 3,576,306), `unreported_calls=0`
- **후속 마감 항목**:
  - [x] `P1`/`P2` 증명 모듈 `lean_proj/Library/got-batch1/` 승격 + `gate lock` 갱신
  - [ ] 프리프린트 Definition 2 뒤 문단 및 §7 "Prefix compilation" 문구 수정 (`Task1a` 반영)
  - [x] Batch 2 (`got-batch2`: 과제 `1b+2`) 실행 및 `SOLVED` + `Library/got-batch2/` 승격 완료 (2026-12-10)
  - [ ] Batch 3+ (`3A`, 잔여 `T2`/Target 2b) 종이 세션 착수
