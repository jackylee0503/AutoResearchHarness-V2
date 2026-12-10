# Current Project & Experiment Status

마지막 갱신: 2026-12-10 08:40 (CET)  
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

### 다음 단계 (Batch 3+)
1. **Batch 3 (과제 3A):** 임의의 결정론적 튜링 오라클 `X : ℕ → Bool` 상대화 불가능성. 종이 증명 완료([BATCH3_3A_PAPER_PROOF.md](../research/got/BATCH3_3A_PAPER_PROOF.md)), P1 `NonVacuity` 강화, `got-batch3` 잠금 → 무인 실행 대기.
2. **Batch 4 (종이 마무리):** 잔여 T2 (0-보안/일반 MM), 과제 1c (임의 가중치 사전), Target 2b (`∀ U^O`), 과제 3C (최적성 사다리) + 프리프린트 `Def 2`/`§7` 수정.

---

## 3. 완료 정지조건 & 약한 Corollary 차단 규칙

상세 기준은 [`research/got/PLAN.md`](../research/got/PLAN.md) §6 참조. 요약:
- **약한 Corollary 즉시 기각:** 단일 게임(MP/RPS) 축소, 제거 대상 가정(결정론 상대·고정 UTM 등) 되살리기, `ε(δ)` 약화, ex ante/on-path 약화, `NonVacuity` 누락, 추상 인터페이스만 풀고 End-to-End 합성 정리 누락 시 **`CLOSED` 선언 금지**.
- **전체 연구 최종 정지조건:** 핵심 5칸(**`H1`, `H2`, `H4`, `H5`, `오라클 X`**)이 모두 `PLAN.md` §6.2 게이트를 통과해 `CLOSED` + Lean 4 `--paranoid` `VIOLATION=0` + `replay` 100% 일치 시 논문 집필 진입 (미해결 잔여 칸은 `Open Problems`로 명시하고 정지).
