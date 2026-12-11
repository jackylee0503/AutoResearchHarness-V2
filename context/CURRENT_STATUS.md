# Current Project & Experiment Status

마지막 갱신: 2026-12-11 (CET)  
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
- B2 2라운드 종이 세션(`research/got/sessions/h5b2r2-20261210-2226/`): `∃O ∀δ∈[0,1)` 반박(Lemma T: `D_π`가 가산), 가산 `S`에 대한 양성형만 성립 → H5 최대 `PARTIAL`. Lemma T 독립 재검토, 기준 문구(l.50/l.55) 결정, Lean (A)/(B1)/(A′) 남음.

### 다음 단계
1. **H5:** Lemma T 재검토 → 기준 문구 확정 → Lean (A)/(B1)/(A′) 배치(게이트 `structure` 지원 필요).
2. **H4:** 0-보안·일반 MM 완료 기준 정하기.
3. **Batch 4 (종이 마무리):** 잔여 T2 (0-보안/일반 MM), 과제 1c (임의 가중치 사전), Target 2b (`∀ U^O`), 과제 3C (최적성 사다리) + 프리프린트 `Def 2`/`§7` 수정.

---

## 3. 완료 정지조건 & 약한 Corollary 차단 규칙

상세 기준은 [`research/got/PLAN.md`](../research/got/PLAN.md) §6 참조. 요약:
- **약한 Corollary 즉시 기각:** 단일 게임(MP/RPS) 축소, 제거 대상 가정(결정론 상대·고정 UTM 등) 되살리기, `ε(δ)` 약화, ex ante/on-path 약화, `NonVacuity` 누락, 추상 인터페이스만 풀고 End-to-End 합성 정리 누락 시 **`CLOSED` 선언 금지**.
- **전체 연구 최종 정지조건:** 핵심 5칸(**`H1`, `H2`, `H4`, `H5`, `오라클 X`**)이 모두 `PLAN.md` §6.2 게이트를 통과해 `CLOSED` + Lean 4 `--paranoid` `VIOLATION=0` + `replay` 100% 일치 시 논문 집필 진입 (미해결 잔여 칸은 `Open Problems`로 명시하고 정지).
