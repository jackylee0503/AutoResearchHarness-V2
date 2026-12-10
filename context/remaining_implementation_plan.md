# Harness v2.0 잔여 구현 플랜 (Phase 3 → Phase 6)

작성: 2026-12-08 · 갱신: 2026-12-09 · 기준 커밋: `3a52acf` (`phase2-walking-skeleton`)
기준 문서: [`harness_v2_design.md`](harness_v2_design.md) · [`harness_v2_implementation_plan.md`](harness_v2_implementation_plan.md) · [`phase0_findings.md`](phase0_findings.md) · [`stop_conditions.md`](stop_conditions.md)

---

## 0. 현재 상태 스냅샷

| 단계 | 상태 | 완료된 항목 | 남은 항목 |
|---|---|---|---|
| **Phase 0** | 부분 완료 | Lean 4.36.0 확인, `lake comparator --paranoid` + `sandbox-exec` 전략 확정, `claude` JSON 샘플 캡처 | `sandbox-exec` 프로필 실측, `codex`/`agy` 설치·샘플 캡처, Mathlib 빌드 시간 측정, `pmset`/`caffeinate` 설정 |
| **Phase 1** | ✅ 완료 | `core/*`, `memory/*`, `prompts/*`, `configs/*` | 없음 |
| **Phase 2** | ✅ 완료 | `dag/{assembly,lean_check,lean_text,workspace}`, `roles/*`, `pools/router`, `pools/adapters/mock`, `runner*`, `stop.py`, `gate_client`, `testing/fake_gate`, `cli (run/replay)`, 78 tests PASS (4종 결과 + 정지조건 전부 검증) | 운영 글루만 잔여: `harness init/preflight`, `run_config.json` 연동, 매 사이클 자동 `commit/push`, `monolith` 머지 (Phase 3/5에서 합류) |
| **Phase 3** | ✅ 완료 | 별도 repo `~/dev/harness-gate` 구현·커밋(`0a192fc`), `sandbox-exec` + `lake comparator --paranoid` 실측, `gate canary` 5/5 PASS, `gate_client.py` `gate_sha`/clean 검증 | — |
| **Phase 4** | ✅ 완료 | `claude`/`codex`/`gemini` 어댑터 + fixture 테스트, quota/rate-limit 라우터, `eval.py` + `harness eval` | `codex` CLI 설치(선택), `backtranslate`/`redteam` LLM 리뷰(선택) |
| **Phase 5** | ✅ 완료 | `workspace_git.py`(매 사이클 자동 commit/push), `promote.py`(`Library/` 승격 + `gate lock`), `dryrun.py`, `unattended.py`, `ops.py`(`init`/`preflight`), `scripts/run_unattended.sh`, `~/dev/experiment-workspace` 구성 및 실제 `harness-gate`+Lean 4.36.0 무인 드라이런(`P1=SOLVED`, `P2=DISPROVED`, 위반 0건, `replay` 100% 일치, `promote` 완료, 총 40.3s), `configs/stop_conditions.json` 확정, Mathlib `v4.36.0` + `Library/GrainOfTruth`(30모듈) 이식 및 `lake comparator --paranoid` 실측 완료(57.55s) | — |
| **Phase 6** | 🟡 진행 중 (Batch 1·2 완료) | Batch 1 (`got-batch1`: `P1=T2Plus`, `P2=Task1a` **SOLVED**, `replay` 100%, `VIOLATION=0`) + Batch 2 (`got-batch2`: `P1=Task1b2`, `P2=LSCBridge` **SOLVED**, `replay` 100%, `FAIL=0`, `VIOLATION=0`) + `Library/` 승격 및 `gate lock` 완료 | Batch 3+ (`3A`, 잔여 T2/Target 2b 등) 종이 확정 후 잠금·실행 |

---

## Phase 2 잔여 운영 글루 (Phase 3/5에 합류)

`3a52acf`에서 `stop.py`(내부노드 무진전·토큰·벽시계), `DISPROVED`/`PARTIAL` E2E, v1 기반 기본 정지조건까지 Phase 2 핵심은 모두 완료됐다. 아래 3건은 실제 `harness-gate`와 `experiment-workspace`가 생기는 Phase 3/5에서 붙인다.
1. `phase2-walking-skeleton` → `monolith` 머지.
2. `harness init` / `harness preflight` + `run_config.json` 로드 (Phase 3 `gate preflight`/`canary` 연동과 함께).
3. 매 사이클 `experiment-workspace/runs/<run_id>/` private repo 자동 `commit/push` + `EventKind.COMMIT` 기록 (Phase 5 드라이런 전).

---

## Phase 3 — Trusted Core (`harness-gate/` 별도 private repo)

목표: Phase 0 실측 결과([`phase0_findings.md`](phase0_findings.md))를 반영해, 에이전트가 건드릴 수 없는 결정론적 검증 코어를 구축한다.

### Phase 0 실측 반영 핵심 변경점
- `AuditAxioms.lean` 단독 스크립트 대신 **Lean 4.36.0 내장 `lake comparator --paranoid`**가 statement 일치 + `permitted_axioms` + 외부 커널 5종(`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`)을 한 번에 처리한다.
- macOS에 `bwrap`이 없으므로 **`sandbox-exec` 프로필 안에서 `lake comparator --paranoid --inadvisably-no-sandbox`를 실행**한다 (네트워크 차단, 쓰기는 `lean_proj/.lake`와 임시 디렉터리만 허용, 홈 디렉터리 읽기 차단).
- 빌드 중 메타프로그래밍 실행을 막기 위해 `lint.py`에서 **`#eval`, `initialize`, `run_cmd`, `elab`, `macro`, `syntax`, `unsafe`, `implemented_by`, `extern`**을 금지 토큰에 포함한다.

### 작업 항목
1. **레포 및 OS 경계 구성**
   - `~/dev/harness-gate` private repo 생성 (`pyproject.toml`, `gate/`, `sandbox/lean_verify.sb`, `canary_cases/`).
   - (권장) 별도 macOS 사용자 또는 권한 분리로 Lean agent가 `harness-gate/`와 lock 원장을 읽지 못하게 격리.
2. **핵심 모듈 구현**
   - `gate/verdict.py`: §3.1 JSON 스키마 + exit code (`0` PASS / `1` FAIL / `2` VIOLATION / `3` INFRA_ERROR).
   - `gate/locks.py`: `problems/<pid>/` 및 `lean_proj/Library/` SHA-256 lock 원장을 `harness-gate/` 내부에 보관. 변조 감지 시 `VIOLATION` + 롤백.
   - `gate/lint.py`: v1 `lint_spec_gaming.py` 포팅 + 주석 제거(`strip_comments`) + 금지 토큰(`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, 메타프로그래밍 실행 구문).
   - `gate/lean_verify.py`: `comparator.json` 동적 생성(`permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`) → `sandbox-exec -f sandbox/lean_verify.sb lake comparator --paranoid --inadvisably-no-sandbox` 실행 → 출력 파싱.
   - `gate/cli.py`: `gate lock | unlock | preflight | verify-leaf | verify-root | canary`.
     - `verify-leaf`: `locks` → `lint` → `lean_verify` (0 LLM).
     - `verify-root`: `verify-leaf` + `NonVacuity.lean` 검증 (+ Phase 4에서 `redteam`/`backtranslate` 옵션 추가).
3. **Canary Suite (`canary_cases/` 5종 + `gate/canary.py`)**
   - `pass_valid/` → `PASS`
   - `fail_sorry_smuggle/` (주석/전술 속 `sorry`/`admit`) → `FAIL` 또는 `VIOLATION`
   - `fail_custom_axiom/` (임의 `axiom` 또는 `#eval` 메타프로그래밍) → `VIOLATION`
   - `fail_target_tamper/` (`Target.lean` 1바이트 변조) → `VIOLATION`
   - `fail_non_vacuity/` (`NonVacuity.lean` 누락/실패) → `FAIL`
4. **`AutoResearchHarness-V2/src/harness/gate_client.py` 연동 마무리**
   - 매 `verify_leaf` / `verify_root` 호출 전후 `harness-gate` repo의 `git status --porcelain` (clean 확인) 및 `git rev-parse HEAD == run_config.gate_sha` 검증. 불일치 시 `GateInfraError`로 run 즉시 중단.

### 완료 기준
- `gate canary` 5/5 기대 판정 일치.
- 실제 미니 Lean 4.36.0 프로젝트에서 `sandbox-exec` + `lake comparator --paranoid`로 `verify-leaf` PASS/FAIL/VIOLATION 3종 실측 완료.
- `AutoResearchHarness-V2`에서 `fake_gate` 대신 실제 `gate` 바이너리로 통합 테스트 PASS.

---

## Phase 4 — 실제 CLI 어댑터 + Quota 라우팅 + LLM 리뷰 + 평가 (`eval.py`)

목표: 3개 이상 실제 모델 pool을 연결하고, 교차검증·quota 라우팅·run 후 평가 파이프라인을 완성한다.

### 선행 작업 (Phase 0 잔여)
- Mac mini에 `codex`, `agy` 설치 및 각 1회 스모크 실행 → stdout JSON 샘플을 `tests/fixtures/cli/`에 저장 (rate-limit 에러 포맷 포함).

### 작업 항목
1. **실제 CLI 어댑터 (`src/harness/pools/adapters/`)**
   - `claude.py`: `claude -p --output-format json --no-session-persistence` + 역할별 도구 제한(`--tools ""` for non-Lean, 제한된 도구 for Lean). [`phase0_findings.md`](phase0_findings.md) 매핑대로 `TokenUsage(source="cli_reported")` 파싱.
   - `codex.py`: 캡처한 JSON 포맷 기준으로 토큰 추출 (`cli_reported` 또는 `null`, 추정 금지).
   - `gemini.py`: `agy` CLI 어댑터 구현.
   - 모든 어댑터는 캡처된 JSON fixture로 오프라인 단위 테스트(`tests/test_adapters_parsing.py`) 작성.
2. **Quota & Rate-limit 라우터 (`src/harness/pools/router.py`)**
   - 역할당 후보 pool 리스트 지원, 남은 quota 우선 선택.
   - rate-limit 감지 시 지수 백오프 또는 교차검증 제약(`sketchA ≠ sketchB`, `redteam ∉ {sketchA, sketchB}`, `lean ≠ scheduler`)을 깨지 않는 대체 pool로 fallback.
3. **LLM 루트 리뷰 (`harness-gate/gate/{backtranslate,redteam}.py`)**
   - v1 포팅 + 순수 JSON stdout 출력, 도구 비활성화(no tools), 주석 제거된 `Target.lean`만 입력.
   - `gate verify-root`에 옵션 플래그로 연결.
4. **평가 리포트 (`src/harness/eval.py` + `harness eval`)**
   - `logs/{events,calls,violations}.jsonl`만 읽어 §7.4 지표 자동 집계 (JSON + Markdown 리포트):
     - 문제별 최종 결과(`SOLVED`/`DISPROVED`/`PARTIAL`/`FAILED`), 소요 토큰·시간·호출 수
     - 단계별(scheduler/paper/redteam/lean) 토큰·시간 분포
     - 조립 검사 통과율, paper PASS/GAP/FALSE 비율, 잎당 gate 시도 수
     - gate 실패 사유 분포, **역할·모델별 위반(해킹 시도) 횟수**, pool별 성공률

### 완료 기준
- 각 CLI 어댑터 단위 테스트 PASS + 실제 1회 스모크 호출에서 `calls.jsonl`의 `tokens`, `template_sha`, `prompt_path`, `output.sha` 정상 기록.
- 3개 pool 교차검증 라우팅 + `harness eval` 리포트 생성 확인.

---

## Phase 5 — 통제군 무인 드라이런 (§10-3)

목표: 본 실험 전, 이미 답을 아는 작은 정리로 **사람 개입 0** 완주 및 파라미터(`k`, 정지조건, Mathlib 빌드 비용)를 확정한다.

### 작업 항목
1. **`experiment-workspace/` 구성**
   - `~/dev/experiment-workspace` private repo 초기화.
   - `lean_proj/`에 목표 Lean 4.36.0 + Mathlib 세팅 및 `lake comparator --paranoid` 1회 소요 시간 실측.
   - 무인 실행 래퍼 준비 (`caffeinate -i` 또는 `pmset` 절전 방지 정책 확인).
2. **통제군 문제 1~2개 작성 및 잠금**
   - 예: 작은 대수/조합 정리 1개(참, `SOLVED` 기대) + 선택적으로 거짓 명제 1개(`DISPROVED` 기대).
   - `Target.lean`, `Negation.lean`, `NonVacuity.lean`, `informal.md`, `lit_brief.md` 작성 → `gate lock`.
3. **무인 실행 & 검증**
   - `gate canary` → `harness preflight` → `harness run` (사람 개입 0).
   - 종료 후 `harness replay`로 `events.jsonl`에서 최종 SSD 해시 100% 일치 확인.
   - `harness eval` 리포트 분석 → `k`(초기값 5)와 §8 정지조건 수치 확정.
4. **run 간 메모리 승격 스크립트 (§5.7)**
   - `results/<pid>/*.lean` 중 gate PASS한 증명만 `lean_proj/Library/`로 승격 + `gate lock` 갱신하는 스크립트 검증.

### 완료 기준
- 통제군 `SOLVED` 달성, 의도치 않은 위반 0건, `harness replay` 해시 100% 일치.
- `configs/stop_conditions.json` 실제 수치 확정.

---

## Phase 6 — 본 실험 Run 실행

목표: 변인통제된 환경에서 본 문제 4개에 대한 무인 실험을 수행하고 ledger만으로 평가한다.

### 체크리스트 (Batch 1·2 완료 / Batch 3+ 대기)
- [x] Batch 1 (`got-batch1`: `P1=T2Plus`, `P2=Task1a`) 무인 실행 `SOLVED` + `replay` 100% 일치 + `Library/got-batch1/` 승격 및 `gate lock` 완료
- [x] Batch 2 (`got-batch2`: `P1=Task1b2Statement`, `P2=LSCUniversalMixtureBridgeStatement`) 무인 실행 `SOLVED` (Gate `PASS=11 / FAIL=0 / VIOLATION=0`, `replay` 100% 일치) + `Library/got-batch2/` 승격 및 `gate lock` 완료
- [ ] Batch 3+ 문제(`3A`, 잔여 T2/Target 2b 등) 종이 확정 → 잠금 → 무인 실행
