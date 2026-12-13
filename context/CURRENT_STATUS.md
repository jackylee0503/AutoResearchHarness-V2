# Current Project & Experiment Status

마지막 갱신: 2026-12-12 (CET)  
브랜치: `phase2-walking-skeleton`

---

## 1. Harness v2.1 현재 상태

`got-batch1` 실전 운영 중 드러난 병목을 해결하기 위해 v2.1 리팩토링을 완료·배포했다(`4f6dceb`, `14b4094`, pytest 194 passed).

- **Lean 정의 자동 주입** (`src/harness/dag/lean_context.py`): `TaskPacket`과 `redteam` 입력에 `lean_stmt`가 참조하는 로컬 `structure`/`def` 정의(0-hop + 1-hop)를 자동 첨부 → 정의 블라인드성 가짜 GAP 제거.
- **페이퍼 세션 v2.1** (`src/harness/roles/paper.py`):
  - `sketchA || sketchB` 병렬 실행 (`ThreadPoolExecutor`, 스레드 안전 `ArchiveStore`/`Router`).
  - 별도 `attackA/B` 제거, `redteam`이 직접 공격+판정 통합.
  - 1회 현장 수정 루프(`REVISE` → `prompts/paper_revise.md` → `redteam` 재판정).
  - Stage 1 체크포인트(`dram/paper_checkpoint.json`)로 `redteam` 일시 실패 시 스케치 재사용.
- **단순 리프 Fast-track** (`src/harness/runner.py`, `runner_proving.py`): `depth >= 3`, `attempts == 0`, 8줄/600자 이하 리프는 페이퍼 없이 Lean 1회 직행 → 실패 시 에러를 `FailureRecord(GATE_FAIL)`로 넘겨 페이퍼 진입.
- **라우터/어댑터 안정화**:
  - 활성 풀이 2개뿐일 때 2번째 스케치가 `redteam` 풀을 뺏지 않도록 방지(1-스케치 graceful degrade).
  - `agy` 빈 `SUCCESS` 응답 → `RATE_LIMITED` 폴백 처리.
  - `pools.got-batch1.json`의 `gemini` 풀을 `gemini-4-neon-medium`으로 전환.
- **루트 게이트 경로 수정 (2026-12-11)** (`src/harness/runner_proving.py`): 루트 노드(`root_kind` 있음)를 `verify-leaf` 대신 `verify-root --side target|negation`으로 검사한다. 이전에는 잠긴 `NonVacuity.lean`이 무인 실행에서 한 번도 검사되지 않았다(Batch 2·3·3b 게이트 기록 `non_vacuity: null`). Batch 2·3의 NonVacuity는 이후 수동 `verify-root`/합성 정리로 따로 확인됨. pytest 202 passed.
- **실시간 SVG DAG 대시보드** (`scripts/watch_lab.py`, http://127.0.0.1:8787):
  - 계층형 SVG DAG, 마우스 드래그 이동(Pan) + `⌘/Ctrl`+휠 줌 + 갱신 시 스크롤 위치 유지.
  - `dram/active_calls.json` 기반 실시간 작업 중 배너 + DAG 노드 하이라이트.

---

## 2. GoT 연구 배치 현황 (`~/dev/experiment-workspace/runs/`)

### Batch 1 — `got-batch1` (**완료**, `SOLVED` × 2)
- **`P1` (`T2Plus`, H4 제거):** 양수 보안가치 게임 측도판 `δ·P`-균일 불가능성 — **Lean 4 (`--paranoid`) 완증명** (49 cycles, 19 nodes proved, `sorry` 0, `VIOLATION` 0).
- **`P2` (`Task1a`, H1 보강):** `adjunction`-보편 접두 기계 ⇒ `FinitePrefixFreeUTM` — **Lean 4 (`--paranoid`) 완증명** (cycle 1).
- **마무리:** `harness replay` (`matches_final_state: true`), `eval/report.md` 생성, `harness promote`로 20개 증명 `Library/got-batch1/` 승격 + `gate lock` 완료.

### Batch 2 — `got-batch2` (**CLOSED**, `SOLVED` × 2 + E2E 합성 완료, H1·H2 완결)
- **`P1` (`Task1b2Statement`):** UTM·결정론 제약을 모두 뺀 자기지배 확률적 반측도 혼합(`CoversComputablePureOpponents ∧ PreprocessorSelfDominating`)에서의 균일 불가능성 — **Lean 4 (`--paranoid`) 완증명** (42 calls, ~2h 35m, 10 nodes proved, `sorry` 0, `VIOLATION` 0).
- **`P2` (`LSCUniversalMixtureBridgeStatement`):** 모든 조건부 l.s.c. 확률 상대 반측도를 포괄하는 보편 혼합 `ξ_lsc`가 `CoversLSCOpponents ∧ CoversComputablePureOpponents ∧ PreprocessorSelfDominating`을 만족한다는 존재/연결 정리 — **Lean 4 (`--paranoid`) 완증명** (5 calls, ~7.6m, 1-shot `PROVED`).
- **End-to-End 합성 & 마무리:** `harness replay` (`events=53`, `matches_final_state: true`), Split assembly `6/6` (100%), Gate `PASS=11 / FAIL=0 / VIOLATION=0`, `Library/got-batch2/` 11개 모듈 승격 완료. `Library/GrainOfTruth/Games/UniversalLSCImpossibility.lean`에서 `universal_lsc_stochastic_impossibility` + `universal_lsc_non_vacuity_and_sharpness` 합성·빌드(6,169 jobs, 에러 0)·공리 감사(`[propext, Classical.choice, Quot.sound]`)·`gate lock` 완료 → **H1·H2 최종 `CLOSED`**.

### Batch 3 — `got-batch3` / `got-batch3b` (수동 조립 후 **CLOSED**, 오라클 X 완결)
- **`P2` (`Task3AUniversalMixtureBridgeStatement`):** 모든 `X`-l.s.c. 확률 상대를 포괄하는 상대화 보편 혼합 — `SOLVED`.
- **`P1` (`Task3ARelativizedStatement`):** 무인 실행은 `PARTIAL`(65 calls, 3h 22m). 원인은 청사진: near-one 노드 `n11`이 `n ≥ 3`·밀집 가정을 쓰지 않아 모든 `n`을 덮었는데 `n = 2` 칸이 따로 남음. 재실행 `got-batch3b`(토큰 측정, 57 calls, 1h 23m, 입력 7.96M / 출력 0.31M)도 `PARTIAL`.
- **수동 조립 (2026-12-11):** `n11`(가정 제거) + `n2` → `target` 전체 증명, `gate verify-root` PASS(paranoid·공리·NonVacuity). [research/got/lean/Task3A_target_manual.md](../research/got/lean/Task3A_target_manual.md).
- **End-to-End & 마무리:** `harness promote` 9개 → `Library/got-batch3/`. `Library/GrainOfTruth/Games/OracleXImpossibility.lean`에 `oracle_relativized_impossibility`(∀ `X : ℕ → Bool`) + `oracle_x_non_vacuity_and_sharpness`. `lake build Library` 6,298 jobs 에러 0, 공리 `[propext, Classical.choice, Quot.sound]`, 두 정리 `lake comparator --paranoid` PASS, `gate lock --library` 완료 → **오라클 X `CLOSED`**.

### H5 (종이)
- B2 2라운드 종이 세션(`research/got/sessions/h5b2r2-20261210-2226/`): `∃O ∀δ∈[0,1)` 반박(Lemma T: `D_π`가 가산), 가산 `S`에 대한 양성형만 성립 → H5 최대 `PARTIAL`. Lemma T 독립 재검토 PASS, 기준 문구(l.50/l.55) 확정(2026-12-11).

### Batch 5 — `got-batch5` (H5 Lean, 2026-12-11)
- **`P2` (H5-B1, `BRClosed → ¬Purity_𝒞`):** `SOLVED` (루트 1회, `non_vacuity: true`).
- **`P3` (H5-A′, 샘플러 → `Policy.Computable`):** `SOLVED`.
- **`P1` (H5-A, 추상 닫힌 클래스 𝒞 불가능성):** `PARTIAL` (52 calls, 2h 26m). 유계 할인 `n2`와 near-one 결정론 `n4` 등 6개 노드 증명. near-one **혼합 정책** 칸(`n10`, `n15`)이 30사이클 무진척으로 정지, `n12`는 레드팀 FALSE(균일 커널 반례), `n15` 분할은 깊이 6 초과. 진단: Task3A의 `task3a_near_one_all`(l.992)은 결정론/혼합을 나누지 않고 `exists_bucket_approx_in`(l.394)으로 π의 확률을 근사해 한 번에 처리하는데, 스케줄러가 결정론/혼합으로 쪼개면서 혼합 칸이 고립됨.
- 검증 결과 8개 `Library/got-batch5/`로 승격, `lake build Library` 6,318 jobs 에러 0, `gate lock --library`.
- 병렬 실행 사고: `got-batch6`과 같은 `lean_proj`를 써서 P1.n2 Lean 시도 1회가 거짓 VIOLATION으로 소모됨(재시도 PASS, 결과 해시·컴파일 확인).

### Batch 6 — `got-batch6` (H4-a, 2026-12-11) → **H4 `CLOSED`**
- **`H4A` (`MeasurePriorExistsStatement`):** 모든 성분이 확률측도이고 `CoversComputablePureOpponents ∧ PreprocessorSelfDominating`이며 `1 < n`이면 확률 성분을 갖는 사전 존재. 무인 실행 `SOLVED`(5 calls, 4.8m).
- **결과 파일 사고와 수리:** `got-batch5`의 롤백이 게이트 도중 Attempt를 codex의 첫 초안으로 되돌려, 게이트는 올바른 371행 증명에 PASS했지만 `ssd/results`에는 깨진 366행 초안이 저장됨(하네스 TOCTOU). 수정 내용은 로그에 없어 `eval_measure`의 두 곳(`split` 전 `change`, 재귀 호출의 타입 명시와 `decreasing_by`)을 수동 수리 → `gate verify-root` PASS(paranoid·공리·NonVacuity). 하네스는 `266cc77`에서 수정(게이트가 본 바이트를 저장, 변경 시 FAIL, `lean_proj` 런 잠금).
- **End-to-End:** `Library/GrainOfTruth/Games/H4MeasurePrior.lean` + `H4MeasureImpossibility.lean`의 `measure_prior_impossibility`(측도 사전 + `Task1b2.target`: 0-보안 포함 모든 게임에서 균일 불가능). 빌드 에러 0, 공리 `[propext, Classical.choice, Quot.sound]`, `lake comparator --paranoid` PASS, `gate lock --library`. H4-b(T2+)는 Batch 1 완료 → **H4 `CLOSED`**.

### Batch 7 — `got-batch7` (H5-A near-one, 2026-12-11) → **H5 `PARTIAL` 확정**
- **`H5AN` (`NearOneStatement`):** near-one 절반만 분리한 문제. 안내문에 Task3A의 혼합 정책 처리 경로(확률 하한 1/(2m) 선택자 + 첫 행동 평균 항등식 + 귀류)를 종이 수준으로 명시. 1회 `SOLVED` (4 calls, 12m, 분할 없음, 1,110행). 저장본을 클론에서 다시 `gate verify-root` → PASS, 해시 일치.
- **End-to-End:** `Library/GrainOfTruth/Games/H5AbstractImpossibility.lean`의 `H5Abstract.abstract_impossibility` (near-one + `got-batch5` `n2` 유계 할인, `ε = min`). `H5Corollaries.lean`에서 `computableClass`·`oracleClass X`로 `task1b2_of_abstract`·`task3a_of_abstract` 재유도(기존 `target` 미사용). 공리 3개, `lake comparator --paranoid` PASS, `lake build Library` 6,324 jobs 에러 0, `gate lock --library`.
- H5 기준: (A)·(B1)·(A′) Lean 완료, (B2)는 Lemma T로 반증 → 미리 정한 `PARTIAL`.

### Paper 1 & Paper 2 최종 완성 (2026-12-11, 커밋 `1ed3c29` 푸시 완료)
- **Paper 1 (Baseline — 100% Lean 4):** [research/got/paper1/paper1_preprint.pdf](../research/got/paper1/paper1_preprint.pdf) (`amsart` 표준 수학 논문 형식, Opus High 레드팀 반영, 레퍼런스 19건 전수 교정).
- **Paper 2 (Assumption Decomposition Map — 100% Lean 4):** [research/got/paper2/paper2_preprint.pdf](../research/got/paper2/paper2_preprint.pdf) (`H1`, `H2`, `H4-a/b`, `Oracle X`, `H5-A/B1/A′` 12개 헤드라인 정리 전부 Lean 4 검증; 구 Lemma T 종이 증명 제거 후 Opus High 2차 레드팀 `Critical: None` 반영).
- **Lean 라이브러리 정리 & 클린 클론 검증 (`lean_proj` 커밋 `e3769f4`):**
  - `got-batch*` 내부명 제거 → 독립 `Games/` 모듈 3개 추가(`AdjunctionUTM.lean`, `PositiveSecurityMeasureImpossibility.lean`, `H5SamplerCollapse.lean`) + `H5BRClosedIncompatible.lean` + `Verify.lean`.
  - 클린 클론 빌드 6,197 jobs 에러 0, `lake env lean Verify.lean` 12개 정리 전부 `[propext, Classical.choice, Quot.sound]`, `lake comparator --paranoid` 94/94 PASS, `gate lock --library --replace` PASS.

---

## 3. Paper 3 — 반사 오라클 심판편 ([research/got/PAPER3_PLAN.md](../research/got/PAPER3_PLAN.md))

선행연구 검토: [research/got/literature/18_Paper3_반사오라클_선행연구_2026-12-11.md](../research/got/literature/18_Paper3_반사오라클_선행연구_2026-12-11.md).

### Batch 8 — `got-batch8` (`LEMMAT`: Lemma T + Theorem R1, 2026-12-11) → **`DISPROVED` (기둥 2A `CLOSED`)**
- **결과:** `LEMMAT: DISPROVED` (2사이클, 39분, `LEMMAT.neg` 원샷 `PASS`, `lake comparator --paranoid` PASS, `axioms_ok: true`, `VIOLATION=0`).
- **내용:** 6×10 게임 + 일반 반측도 사전(오프서포트 처벌 허용) + 부분 지지 정책 $\pi$에서 단일 $\pi$가 비가산 구간 $\delta \in [15/16, 1)$ 전체에서 정확 베이즈 최적임을 Lean 4로 반증. `Library/GrainOfTruth/Games/OffSupportDiscountCounterexample.lean` 승격 + `gate lock --library` 완료(`lean_proj` `05682fe`).

### Batch 9 — `got-batch9` (`LEMMAT2X2`: 2×2 매칭 페니 측도 사전 Lemma T, 2026-12-11) → **`SOLVED` (기둥 2B `CLOSED`, 기둥 2 전체 `CLOSED`!)**
- **결과:** Cycle 1(15분)에 결정론적 사후비율 스파인 + 멱급수 일치 정리로 `LemmaT2x2Statement` 완증명(`NonVacuity.lean`의 `private lemma` 5건 정리 후 `gate verify-root` 6/6 전부 `true`, `--paranoid` PASS, 공리 3개).
- **내용:** 2×2 매칭 페니 + 측도 사전(`IsMeasureKernel`) + `CoversCounterBlock` 아래에서는 `(OptimalDiscounts matchingPenniesGame P π).Countable`이며 어떤 가산 정책 클래스도 $[0, 1)$을 덮을 수 없음. `Library/GrainOfTruth/Games/MatchingPenniesDiscountCountability.lean` 승격 + `gate lock --library` 완료(`lean_proj` `785eea2`).
- **이로써 Paper 3 기둥 2(할인율 가산성 이분법: 2A 반례 + 2B 복원) 전체 `CLOSED`!**

### Batch 10 — `got-batch10` (`ORACLEMISMATCH`: 정량 오라클 불일치 $O_1 \ne O_2$, 2026-12-11) → **`SOLVED` (기둥 1 `CLOSED`!)**
- **결과:** `ORACLEMISMATCH: SOLVED` (1사이클 원샷, 10분 9초, `gate` 6/6 `--paranoid` PASS, `harness replay` `matches_final_state: true`, 공리 3개).
- **내용:** (1) 단기 착취자 $\pi_2$ 대비 $\gamma < 1/2$ Nash 붕괴, (2) 날카로운 $\varepsilon < 1/2$·$\delta$-무관·명시적 라운드 상계 GoT 붕괴, (3) $\pi_1$-도달 온폴리시 $\varepsilon < (1-\delta_1)/2$ GoT 붕괴, (4) 공리적 `ReflectiveOracleSystem` $O_1 \ne O_2$ 따름정리 + `NonVacuity`($\varepsilon = 1/2$ 정확 날카로움). `Library/GrainOfTruth/Games/OracleMismatchImpossibility.lean` 승격 + `gate lock --library` 완료.
- **이로써 Paper 3 기둥 1 & 기둥 2 모두 `CLOSED`!**

### Batch 11–14 & 원고 (2026-12-12)
- `got-batch11`(APPROXBOUNDARY), `got-batch12`(RATIONALMETAGOT), `got-batch13`(ZEROSUMGEN), `got-batch14`(METAGOTREGRESS) 모두 원샷 `SOLVED` → `Library` 승격, `VerifyPaper3.lean` 7개 헤드라인 3공리 PASS. 상세는 [PAPER3_PLAN.md](../research/got/PAPER3_PLAN.md) §2.2.
- 원고 `research/got/paper3/paper3_preprint.{tex,pdf}`: 최종 레드팀 **MAJOR REVISION**(치명 5건). 16:43 빌드에 반영했지만 재심사는 안 받았고, git에도 아직 커밋되지 않았다. **기준선으로 동결.**

### ★ Paper 3 종료조건 교체 (2026-12-12)
- 새 종료조건은 [research/got/PAPER3_DIRECTIVE.md](../research/got/PAPER3_DIRECTIVE.md)("What does reflective Bayesian play force?", 원문 고정)다. 해석·진단·필요 자원은 [PAPER3_PLAN.md](../research/got/PAPER3_PLAN.md) §0에 있다.
- 최소 정지선은 0 원장 + A1(같은-O 정확 혼합 강제) + A3(C_{1/2} 상대 실제 플레이 동률 수렴) + (A2 또는 A4) + 선행연구 감사 + 경계 예다. 이 경로에서는 knife-edge 헤드라인을 쓸 수 없다.
- knife-edge 헤드라인을 유지하려면 B0 + B1 + 대조군 + 양성 회복 정리가 필요하다.
- 1차 진단:
  - Lean 오라클 층(`ReflectiveOracleSystemGen`)에는 질의 의미론도 같은-O 컴파일도 없다. 인스턴스는 장난감뿐이다. 그래서 A1·A3·B가 진술조차 안 되며, Q1(WHLT 전사 + 의미론 층)이 병목이다.
  - A3는 미완성 샘플러를 질의하면 동률이 구간으로 넓어져 깨진다. 완성 샘플러 질의가 필수다.
  - A1이 성립하면 Thm 4.4의 `randBellmanPolicy`는 같은 오라클 안에서 구현될 수 없다.

### Paper 3 디렉티브 진행 — 2026-12-13 새벽 갱신
- **오라클 층 CLOSED (조건부):** OLINST (`got-batch23`, `OracleLayer.semantic_interface_consistent` — "semantic interface consistency"로만 표기), OLCOND (`got-batch24`, `OracleConditional.oracle_conditional`, 따름정리 `conditional_headlines`). 남은 다리 = `ReflectiveBridge` (WHLT Thm 11/43 + 18 + 20 + C3 + LEDGER_0 §5), Lean 미확립 → 헤드라인은 **조건부 형식화**. VerifyPaper3에 17개 정리, 전부 3공리.
- **경계 예 CLOSED:** A3SHARP (`got-batch25`, `ActualPlaySharp.actual_play_sharp`) — A3 문턱 (1−δ)/2 양쪽 날카로움 (ε = (1−δ)/2 정확히는 열림).
- **선행연구 감사 CLOSED v1 (2026-12-13):** [research/got/paper3/PRIOR_WORK_AUDIT.md](../research/got/paper3/PRIOR_WORK_AUDIT.md). 판정: A1·A2 NEW (직관 출처 WHLT §8 l.1155–1160 인용 필수), A3 질적("결국 정확 동률")은 KL93/LTF16 병합 + 국소 손실 하한의 **따름정리**, A3 계수 경계는 강화(Hutter+Pinsker 기법), A3SHARP NEW(초등적), OLINST 형식화, OLCOND 조건부 따름정리. 미확인: Nachbar97·Jordan93 전문.
- **원고 draft v0.1 (2026-12-13):** [research/got/paper3/forced_mixing_preprint.tex](../research/got/paper3/forced_mixing_preprint.tex) (+ PDF, 8쪽, tectonic 빌드). 옛 knife-edge판 `paper3_preprint.tex`는 베이스라인으로 동결. PLAN 머리말도 forced mixing 테제로 개정했다.
- **0 원장 v0.3 (2026-12-13):** 교대 레드팀 2차의 REVISE 8건을 반영했다. 핵심은 다리에서 S.ζ가 WHLT ζ 단일 성분 점 사전이어야 한다는 것이다(Lean 가치는 혼합 예측이고, WHLT 각주 9에 따라 ζ의 조건부는 혼합 비율과 다를 수 있음). 그 밖에 C2 증명, 정리별 가정 원장, 존재 인용 정정(Thm 11/43 → App C)을 반영했다. 원고도 같이 고쳤다. A2와 A3SHARP는 외부 객체 판본으로만 주장한다. Lean docstring 정정은 다음 패키징 때 한다.
- **최소 종료선 남은 것:** 출시 게이트(클린 클론 빌드, 헤드라인별 독립 진술 감사).
- 선택: A1/A2 지배가 경계에서 걸리는 2성분 NonVacuity, A3 (c) ε=0 공정성, A4.

### Paper 3 디렉티브 진행 (2026-12-12 저녁 기준)
- **Lean CLOSED (모두 원샷, 3공리, `VerifyPaper3.lean` 등록, Games/ 네임스페이스 모듈):**
  - A1 핵심 DETCAP (`got-batch16`, `DetCapCollapse.det_cap_collapse`)
  - A3: KLMERGE (b17, `ActualPlayMerge.kl_merge`), A3LOCAL (b18, `ActualPlayLocal.actual_play_local`), A3COUNT (b19, `ActualPlayCount.actual_play_count`), **A3 본정리** (b20, `ActualPlayTie.actual_play_tie`)
  - **A1 본정리** (b21, `ForcedMixing.forced_mixing`), **A2** (b22, `MovingTarget.moving_target`)
  - 전부 **추상 측도 형태**: "C_t가 사전에 가중치 w로 있음"과 π의 전역 최적성을 가정으로 받음 → 오라클 층 다리 필요.
- **풀:** 제미나이 없는 `configs/pools.got-cc-codex.json` (codex + claude_code + 레드팀 전용 claude_code_rt). 사용자 지시로 개인 쿼터 하한 0.
- **다음 실행 (순서대로, 한 번에 하나 — 공유 lean_proj):**
  1. **OLINST (`got-batch23`)** — 문제 파일 5개 + 힌트 완료, 게이트 2 PASS. 할 일: `harness init --run-id got-batch23` → `gate lock --pid OLINST` → `run_unattended.sh --pools configs/pools.got-cc-codex.json` → 검증·승격·`Games/OracleLayer` 패키징(구조체 `ThresholdSemantics`가 OLCOND에서 import됨).
     표기 조건(리뷰어): "semantic interface consistency"로만 부를 것. 선택: thr 필드에 0 ≤ t ≤ 1 가드 또는 각주.
  2. **OLCOND (`got-batch24`)** — 진술: π, S : ThresholdSemantics π, 0<δ<1, π가 S.ζ 아래 전역(정확) 최적 ⇒ (A1) 유효 접두 s·유리수 t∈(0,1)마다 ∃h⊒s, π(1|h)=t; (A3) 진짜 상대 thr [] ½에 대한 비동률 기대 횟수 ≤ log(1/wt)((1−δ)²+(1−δ)⁻²)/((1−δ)/2)². 필요한 보조정리: tie-free·hardcodeOpp-일관 u에서 historyMass (thr s t) u = 1 (라운드 귀납, thr_replay/below/above). 가능하면 브리지 Prop `∃ π S, 전역최적`을 명시. 헤드라인 표기: "conditional on WHLT Thm 11/43 + 18 + 20 + C3 + LEDGER §5".
  3. 이후: (선택) A1/A2 지배가 경계에서 걸리는 2성분 NonVacuity, A3 (c) ε=0 공정성 귀결, A4, 선행연구 감사, 경계 예, 원고 반영, 리뷰어 교대 감사.
- 진행표: [PAPER3_PLAN.md](../research/got/PAPER3_PLAN.md) §0.5.

### (구) 다음 단계 (Paper 3) — 2026-12-12 종료조건 교체로 대체됨
1. **기둥 3 (`got-batch11` 후보):** 비완성 반측도 $U^O$ (`Target 2b`) & 확률적 $\eta$-근사 오라클 비견고성 종이 설계 → Opus High 레드팀 → Lean 잠금 → 하네스 실행.
2. **최종 감사 & Paper 3 집필:** `VerifyPaper3.lean` 클린 클론 빌드(3공리 확인) + `amsart` 집필 + Opus High 레드팀.

---

## 4. 완료 정지조건 & 약한 Corollary 차단 규칙

Paper 2 기준: [`research/got/PLAN.md`](../research/got/PLAN.md) §6. Paper 3 기준: [`research/got/PAPER3_PLAN.md`](../research/got/PAPER3_PLAN.md) §3. 요약:
- **약한 Corollary 즉시 기각:** 단일 자명 인스턴스 축소, 제거 대상 가정 되살리기, `ε(δ)` 약화, `NonVacuity` 누락, End-to-End 합성 정리 누락 시 **`CLOSED` 선언 금지**.
- **Paper 3 최종 정지조건 (구, 대체됨 → `PAPER3_DIRECTIVE.md`):** 기둥 1($O_1 \ne O_2$), 기둥 2(할인율 이분법), 기둥 3(완성·근사 비견고성) 중 최소 2개 `CLOSED` + 나머지 1개 `CLOSED` 또는 `PARTIAL` 확정 + 모든 Lean 정리 `lake comparator --paranoid` `VIOLATION=0` + 클린 클론 `VerifyPaper3.lean` 3공리 확인 + `harness replay` 100% 일치 시 논문 집필 진입.
