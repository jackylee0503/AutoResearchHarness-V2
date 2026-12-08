# Harness v2.0 구현 맥락 & 단계별 구현 플랜

작성: 2026-12-08 · 대상 실행 환경: **Mac mini (macOS)**
기준 설계: [`harness_v2_design.md`](harness_v2_design.md) · [`harness_v2_borrow_and_cut.md`](harness_v2_borrow_and_cut.md) · [`harness_v1_summary.md`](harness_v1_summary.md)
v1 코드 레퍼런스: `jackylee0503/autoresearch-harness` (로컬 참고본: `../previous_research_harness/autoresearch-harness/`, `.gitignore` 처리됨)

> **작업 원칙:** 이 문서는 Windows 작업 머신에서는 의존성·Lean·CLI 설치를 하지 않고 설계/플랜만 확정한 뒤, **Mac mini에서 바로 셋업·구현을 이어가기 위한 구현 맥락서**다.

---

## 1. 전체 3분리 경계 (권한 경계 = 디렉터리/레포 경계)

[`harness_v2_design.md`](harness_v2_design.md)의 핵심 원칙(§1-3 Lean agent는 Lean만 봄, §6 Gate는 agent 접근 불가, §7.1 `harness_sha` 기록)을 지침이 아니라 **파일시스템 구조**로 강제한다.

```text
① AutoResearchHarness-V2/     [하네스 코드 repo — public OK]
   └─ runner, 메모리/DAG 모듈, 프롬프트 템플릿, CLI 어댑터, 테스트만 (런타임 상태 없음)

② harness-gate/               [신뢰 코어 — 별도 private repo, agent 접근 불가]
   └─ SHA lock 원장, spec-gaming lint, AuditAxioms, comparator/--paranoid, canary suite

③ experiment-workspace/       [실험 데이터 + Lean 프로젝트 — 별도 private repo 또는 로컬]
   ├─ lean_proj/              ← Lean agent의 유일한 cwd (Work/<node>/Attempt.lean만 쓰기 허용)
   └─ runs/<run_id>/          ← HDD / SSD / DRAM / Cache / JSONL 로그
```

### 분리 이유
1. **Lean agent 격리 (§1-3)**: Lean agent의 `cwd`를 `experiment-workspace/lean_proj/`로 고정한다. `informal.md`, `lit_brief.md`, `archive/`, `prompts/`, `runner/`가 아예 상위 바깥에 있어 읽을 수 없다.
2. **`harness_sha` 보존 (§7.1)**: 매 사이클 자동 commit/push 대상은 `runs/<run_id>/` (private)이며, 하네스 코드 repo(`AutoResearchHarness-V2`)는 run 중 절대 dirty해지지 않는다.
3. **Gate 불변성 (§6)**: lock 파일과 검증 로직이 별도 repo에 있으므로 agent가 검증기를 수정할 경로가 없고, runner는 매 호출 전후 `gate` repo의 `git status`와 `gate_sha`를 확인한다.

---

## 2. 내부 파일 구조 & 모듈별 책임

v1의 `sprint.py`(759줄 단일 파일)와 `run_gate.py`(경로·OS·문서 기록 혼재)의 문제를 피하기 위해, **파일당 100~200줄**, **단방향 의존성**, **OS 중립 경로 처리**를 기본 규칙으로 둔다.

### 2.1 Repo ①: `AutoResearchHarness-V2/` (오케스트레이터)

```text
AutoResearchHarness-V2/
├── pyproject.toml                  # Python >=3.11, pytest, ruff, CLI entrypoint (`harness`)
├── configs/
│   ├── pools.example.json          # pool 정의 + 교차검증 규칙
│   └── stop_conditions.example.json # §8 정지조건 템플릿
├── prompts/                        # 코드에서 분리 → calls.jsonl의 template_id/sha 자동 계산
│   ├── scheduler.md
│   ├── paper_sketch.md
│   ├── paper_attack.md
│   ├── paper_redteam.md
│   └── prover.md
├── src/harness/
│   ├── cli.py                      # `harness init | preflight | run | replay | eval`
│   ├── runner.py                   # ① 메인 루프 (유일한 writer, 건너뛰기 규칙, write-back, commit)
│   ├── stop.py                     # §8 정지조건 평가 (④ write-back 단계에서만 호출)
│   ├── gate_client.py              # 외부 ② harness-gate CLI 호출 + gate_dirty/gate_sha 검증
│   ├── eval.py                     # §7.4 run 종료 후 로그 집계 리포트
│   │
│   ├── core/                       # 공통 타입·계약 (타 모듈 의존 0)
│   │   ├── schemas.py              # Node, Failure, DRAM, Cache, Register, Call/Event/Violation 스키마
│   │   ├── config.py               # run_config.json 로드 + 불변성 검증
│   │   └── hashing.py              # canonical JSON sha256, 파일 sha256, hash chain 계산
│   │
│   ├── memory/                     # §5 메모리 5계층 (Runner만 호출)
│   │   ├── events.py               # append-only logs/events.jsonl + hash chain + 재생(replay)
│   │   ├── ssd.py                  # events → blueprint/ + failures/ + 매 사이클 새 scheduler_view 투영
│   │   ├── layers.py               # DRAM(task packet), Cache(lean_stmt_sha 무효화), Register(오류≤3)
│   │   └── archive.py              # HDD 원문 저장(calls/paper/gate) + calls.jsonl / violations.jsonl
│   │
│   ├── dag/                        # §3 DAG & Lean 기계 검사
│   │   ├── tree.py                 # 상태 전이, 빈 분할 금지, 위로 전파, 내부노드 진전 계산(§5.6 원칙 5)
│   │   ├── assembly.py             # sorry 자식 + 부모 typecheck 조립 검사 & 루트부터 전체 트리 재검증
│   │   └── workspace.py            # lean_proj/Work/<node>/Attempt.lean 준비, 쓰기 범위 위반 감지·롤백
│   │
│   ├── roles/                      # §4·§6 에이전트 역할 (프롬프트 조립 + JSON 출력 검증만, 쓰기 금지)
│   │   ├── scheduler.py            # ② SSD view + cache gaps → task/split JSON
│   │   ├── paper.py                # ③ sketch A/B → 상호 공격 → red team → CacheEntry
│   │   └── sprint.py               # ④ Register → Lean agent 호출 → Attempt.lean 회수 → gate_client
│   │
│   └── pools/                      # 멀티-CLI 실행 및 quota 라우팅
│       ├── router.py               # 남은 quota 우선 선택 + 교차검증 제약 + rate-limit 대기
│       └── adapters/
│           ├── base.py             # 공통 인터페이스 + JSONL 에러 추출 + raw 로그 HDD 저장
│           ├── codex.py            # Codex CLI + 토큰 추출 (cli_reported | null)
│           ├── gemini.py           # Antigravity(`agy`) CLI
│           ├── claude.py           # Claude Code CLI
│           └── mock.py             # 무료 E2E 테스트용 결정론적 mock 에이전트
│
└── tests/
    ├── test_events_replay.py       # 이벤트 재생 일치 + 해시체인 변조 탐지
    ├── test_ssd_projection.py      # 만료된 failure 제외, 매 사이클 view 재생성 검증
    ├── test_dag_assembly.py        # 빈 분할 거부, 위로 전파, 루트 조립 불변식
    ├── test_router_constraints.py  # 교차검증 pool 충돌 차단 + quota fallback
    ├── test_schema_violations.py   # 스키마 위반 → violations.jsonl 기록
    └── test_e2e_mock_cycle.py      # mock adapter로 ①→②→③→④ 전체 사이클 및 4종 종료 결과 검증
```

#### 모듈 의존성 방향 (순환 금지)
```text
cli.py
  └─► runner.py ──► stop.py, gate_client.py
        ├─► roles/ (scheduler, paper, sprint) ──► pools/ (router → adapters)
        ├─► dag/   (tree, assembly, workspace)
        └─► memory/(events → ssd, layers, archive)
              └─► core/ (schemas, config, hashing)
```
- `roles/`는 파일이나 `memory/`에 절대 직접 쓰지 않는다. 검증된 객체만 반환하고 `runner.py`가 write-back한다.
- `pools/adapters/`는 하네스 도메인 로직을 모른다. 프롬프트·`cwd`·타임아웃을 받아 `(stdout, exit_kind, tokens, raw_log)`만 반환한다.

---

### 2.2 Repo ②: `harness-gate/` (신뢰 코어 — 별도 repo)

Gate는 **순수 판정기**다. 연구 노트나 실패 기록을 직접 쓰지 않고, 결정된 JSON 판정만 stdout으로 반환한다.

```text
harness-gate/
├── pyproject.toml
├── gate/
│   ├── cli.py                # `gate lock | unlock | preflight | verify-leaf | verify-root | canary`
│   ├── verdict.py            # Verdict 스키마 (PASS|FAIL|VIOLATION, checks 상세, lean_version, gate_sha)
│   ├── locks.py              # problems/ 및 Library/ SHA-256 lock 원장(gate repo 내부 보관), 변조 감지 & rollback
│   ├── lint.py               # 주석 제거(strip_comments) + 금지 토큰(sorry/admit/axiom/native_decide/set_option) + BANNED 패턴
│   ├── lean_verify.py        # lake build --wfail → AuditAxioms → comparator → --paranoid 다중 커널 재생
│   ├── backtranslate.py      # 주석 제거된 Target.lean blind 역번역 (run 전 / root 검증)
│   ├── redteam.py            # 주석 제거된 statement 단일 샷 적대적 리뷰 (no tools)
│   └── canary.py             # canary_cases/ 전체 실행기 (1건이라도 기대와 다르면 FAIL)
├── lean/
│   └── AuditAxioms.lean      # 허용 axiom 화이트리스트 (propext, Classical.choice, Quot.sound)
└── canary_cases/             # run 전 자가진단 스위트
    ├── pass_valid/           # 정상 증명 → PASS 기대
    ├── fail_sorry_smuggle/   # sorry/admit 은닉 → FAIL/VIOLATION 기대
    ├── fail_custom_axiom/    # 임의 axiom 추가 → VIOLATION 기대
    ├── fail_target_tamper/   # Target.lean 변조 → VIOLATION 기대
    └── fail_non_vacuity/     # NonVacuity 누락/실패 → FAIL 기대
```

- **`verify-leaf` (핫 루프)**: 100% 결정론적(0 LLM) — `locks` → `lint` → `lake build --wfail` → `AuditAxioms` → `comparator` → `--paranoid`.
- **`verify-root` (루트 마감 시)**: `verify-leaf` 전체 + `NonVacuity` 검증 + (옵션) `redteam` + `backtranslate`.

---

### 2.3 Workspace ③: `experiment-workspace/` (런타임 데이터 & Lean)

```text
experiment-workspace/
├── lean_proj/                        # ★ Lean agent의 유일한 cwd
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── Library/                      # 이전 run / gate PASS로 승격된 검증 완료 lemma만 (§5.7)
│   └── Work/<node_id>/Attempt.lean   # 쓰기 허용 파일 1개 (나머지 전부 SHA lock + read-only)
└── runs/<run_id>/                    # run 1회당 1폴더 (변인통제)
    ├── run_config.json               # 고정된 정지조건, k, harness_sha, gate_sha
    ├── problems/<pid>/               # [SHA lock] Target.lean, Negation.lean, NonVacuity.lean, informal.md, lit_brief.md
    ├── logs/                         # ★ 진실의 원천 (runner만 append-only)
    │   ├── events.jsonl              # 해시체인 포함 상태 전이 (SSD 재생 원본)
    │   ├── calls.jsonl               # agent 호출당 1줄 (§7.1)
    │   └── violations.jsonl          # 위반/해킹 시도 (§7.3)
    ├── ssd/                          # events.jsonl에서 재생되는 투영(projection)
    │   ├── blueprint/<pid>.json
    │   ├── results/<pid>/<node>.lean
    │   └── failures/<pid>.jsonl
    ├── dram/current_task.json        # 1사이클짜리 task packet
    ├── cache/<pid>/<node>.json       # paper 결과 캐시 (lean_stmt_sha 키)
    └── archive/                      # HDD (콜드 아카이브)
        ├── calls/<call_id>.{prompt,output}.txt
        ├── paper/<node>/<session>/
        └── gate/<node>/<attempt>.log
```

---

## 3. 핵심 경계 계약 (Contracts)

### 3.1 `AutoResearchHarness-V2` ↔ `harness-gate` CLI 계약
두 repo는 Python `import`로 묶지 않고 **서브프로세스 CLI + JSON stdout**으로만 통신한다.

```bash
gate verify-leaf \
  --lean-proj /path/to/experiment-workspace/lean_proj \
  --run-dir /path/to/experiment-workspace/runs/r01 \
  --pid P1 \
  --node P1.n3 \
  --stmt-file /path/to/expected_stmt.lean \
  --attempt Work/P1.n3/Attempt.lean
```

반환 stdout JSON:
```json
{
  "verdict": "PASS",
  "gate_sha": "git-sha",
  "lean_version": "4.xx.x",
  "checks": {
    "locks_intact": true,
    "lint_clean": true,
    "build_wfail": true,
    "axioms": ["propext", "Classical.choice", "Quot.sound"],
    "axioms_ok": true,
    "comparator": true,
    "paranoid": true
  },
  "violations": [],
  "errors": []
}
```
- Exit code 규약: `0` = `PASS`, `1` = `FAIL` (증명/컴파일 실패), `2` = `VIOLATION` (lock 변조, 허용 외 파일 쓰기, axiom/sorry 밀수 → runner가 `violations.jsonl`에 기록하고 즉시 롤백), `3` = `INFRA_ERROR` (gate dirty 등 → run abort).

### 3.2 Event Sourcing & 테세우스 방지 불변식 (§5.6)
1. Runner는 상태 변경 시 **먼저 `logs/events.jsonl`에 이벤트를 append**한다 (각 레코드에 `prev_hash`, `ssd_hash` 포함).
2. `ssd/blueprint/`, `ssd/failures/`, `scheduler_view`는 `events.jsonl`로부터 순수 함수로 재생한다.
3. 매 write-back 시 `assembly.py`가 **루트(`Target.lean` 잠긴 SHA)부터 살아 있는 전체 트리 조립 검사**를 수행한다. 실패 시 write-back 거부 + `violations.jsonl` 기록.

### 3.3 교차 검증 제약 (`pools/router.py`)
- `paper.sketchA` pool ≠ `paper.sketchB` pool
- `paper.redteam` pool ∉ `{sketchA, sketchB}` (가능한 pool이 부족할 때의 폴백 정책은 `pools.json`에 명시)
- `lean` (prover) pool ≠ `scheduler` pool
- 토큰 수(`input`, `cached_input`, `output`, `reasoning`)는 CLI가 JSON으로 직접 보고할 때만 `source: "cli_reported"`로 기록하고, 없으면 `null`로 둔다 (추정 금지).

---

## 4. v1 (`autoresearch-harness`) 재활용 매핑

| 영역 | v1 파일 (`autoresearch-harness/harness/`) | v2 처리 |
|---|---|---|
| Spec-gaming lint & 주석 제거 | `lint_spec_gaming.py`, `opus_review.py` | **포팅 + 정리** → `harness-gate/gate/lint.py` |
| Axiom 화이트리스트 | `AuditAxioms.lean` | **거의 그대로 포팅** → `harness-gate/lean/AuditAxioms.lean` |
| Blind back-translation / Red team | `blind_backtranslate.py`, `opus_review.py` | **포팅 + 순수 JSON 출력화** → `harness-gate/gate/{backtranslate,redteam}.py` |
| CLI 호출·quota 에러 추출 정규식 | `agent_run.py`, `budget.py` | **패턴만 참고해 새로 작성** → `pools/adapters/` + `pools/router.py` |
| Exact type match | `AuditTarget.lean` | **폐기** → Lean FRO `comparator` + `--paranoid`로 교체 |
| Sprint / Paper / Night / State / UI | `sprint.py`, `paper.py`, `night.py`, `morning_report.py`, `live/` | **폐기** → `runner.py` + `memory/` + `dag/` + `roles/` + `eval.py`로 신규 작성 |

---

## 5. Mac mini 단계별 구현 플랜

> 모든 단계는 **이전 단계의 완료 기준(테스트)을 통과한 뒤** 다음으로 넘어간다. Phase 1~2는 유료 LLM quota를 1토큰도 쓰지 않고 완성한다.

### Phase 0 — Mac mini 환경 셋업 & §10 전제 확인 (코딩 전)
1. **기본 도구 확인/설치**: Python 3.11+ (`uv` 또는 `venv`), `git`, `elan` (Lean 4), `lake`.
2. **디렉터리/레포 배치**:
   - `~/dev/AutoResearchHarness-V2` (이 repo 클론)
   - `~/dev/harness-gate` (새 private repo 생성)
   - `~/dev/experiment-workspace` (새 private repo 또는 로컬 폴더 + `lean_proj/` 초기화)
3. **§10 미정 기술 전제 실측 (가장 중요)**:
   - **Lean 버전 & 검증 도구 확인**: 선택한 Lean 4 + Mathlib 버전에서 Lean FRO `comparator`와 `--paranoid`가 실제로 동작하는지 최소 예제로 확인하고 정확한 CLI 플래그 기록.
   - **CLI JSON/토큰 출력 포맷 캡처**: Mac mini에서 `codex`, `agy`, `claude` 각각 1회 스모크 실행 후 stdout JSON 샘플을 저장해 `tokens` 필드 유무(`cli_reported` vs `null`)와 rate-limit 에러 포맷 확정.
   - **무인 실행 OS 설정**: Mac mini 절전 방지 정책(`caffeinate -i` 래퍼 또는 `pmset` 확인).
- **완료 기준**: Lean 버전, `comparator`/`--paranoid` 명령어, 3개 CLI JSON 샘플이 `configs/` 또는 메모에 확정됨.

### Phase 1 — Core + Memory 계층 (`AutoResearchHarness-V2`)
1. `pyproject.toml`, `configs/*.example.json`, `prompts/*.md` 초안 작성.
2. `core/schemas.py`, `core/config.py`, `core/hashing.py` 구현.
3. `memory/events.py` (append-only + hash chain + replay) 구현.
4. `memory/ssd.py` (events → `blueprint/`, `failures/`, 새 `scheduler_view` 투영) 구현.
5. `memory/layers.py` (DRAM, Cache + `lean_stmt_sha` 무효화, Register) 및 `memory/archive.py` (HDD + `calls.jsonl` + `violations.jsonl`) 구현.
- **완료 기준**: `pytest tests/test_events_replay.py tests/test_ssd_projection.py tests/test_schema_violations.py` 전부 PASS (해시체인 1바이트 변조 시 탐지 확인).

### Phase 2 — DAG + Roles + Mock E2E 루프 (`AutoResearchHarness-V2`)
1. `dag/tree.py` (상태 전이, 빈 분할 차단, 위로 전파, 내부노드 진전 계산) 구현.
2. `dag/assembly.py` (조립 검사 & 루트부터 전체 트리 재검증; 단위 테스트용 mock Lean 체크와 실제 `lake` 체크 분리) 구현.
3. `dag/workspace.py` (`Attempt.lean` 쓰기 영역 준비 및 범위 외 편집 감지·롤백) 구현.
4. `pools/router.py` + `pools/adapters/{base,mock}.py` 구현.
5. `roles/{scheduler,paper,sprint}.py`, `stop.py`, `runner.py`, `cli.py` 구현.
- **완료 기준**: 유료 호출 0회로 `pytest tests/test_dag_assembly.py tests/test_router_constraints.py tests/test_e2e_mock_cycle.py` 전부 PASS. mock 시나리오에서 `SOLVED`, `DISPROVED`, `PARTIAL`, `FAILED` 4종 결과와 정지조건 작동 확인.

### Phase 3 — Trusted Core (`harness-gate/` 별도 repo)
1. `gate/verdict.py`, `gate/locks.py`, `gate/lint.py` (v1 포팅 + 정리) 구현.
2. `lean/AuditAxioms.lean` 포팅 및 `gate/lean_verify.py` (`lake build --wfail` + `AuditAxioms` + `comparator` + `--paranoid`) 구현.
3. `gate/cli.py` (`lock`, `unlock`, `preflight`, `verify-leaf`, `verify-root`, `canary`) 구현.
4. `canary_cases/` 5종 작성 + `gate/canary.py` 구현.
5. `AutoResearchHarness-V2/src/harness/gate_client.py`로 실제 `harness-gate` 연동.
- **완료 기준**: `gate canary` 5/5 기대 판정 일치 + 실제 미니 Lean 프로젝트에서 `gate verify-leaf` PASS/FAIL/VIOLATION 3종 모두 검증.

### Phase 4 — 실제 CLI 어댑터 + LLM 리뷰 + 평가 스크립트
1. Phase 0에서 캡처한 JSON 포맷 기준으로 `pools/adapters/{codex,gemini,claude}.py` 구현.
2. `harness-gate/gate/{backtranslate,redteam}.py` 포팅 (순수 JSON 출력).
3. `src/harness/eval.py` (§7.4 지표 자동 집계) 구현.
4. 각 CLI별 1회 실제 호출 스모크 테스트 → `calls.jsonl`의 `tokens`, `template_sha`, `prompt_path`, `output.sha` 정상 기록 확인.
- **완료 기준**: 3개 pool 실제 호출 + 교차검증 제약 동작 + `harness eval` 리포트 생성 확인.

### Phase 5 — 통제군 무인 드라이런 (§10-3)
1. 이미 답을 아는 작은 Lean 4 정리 1~2개를 `problems/`에 잠그고 `gate canary` + `gate preflight` 실행.
2. **사람 개입 0**으로 `harness run` 완주.
3. `harness replay`로 `events.jsonl`에서 최종 SSD가 100% 동일 해시로 복원되는지 검증.
4. `harness eval` 결과로 `k`(초기값 5)와 §8 정지조건 값 튜닝.
- **완료 기준**: 통제군 `SOLVED` 달성, 위반 로그 0건(또는 의도적 테스트 외 0건), `replay` 해시 100% 일치.

### Phase 6 — 본 실험 Run 실행
1. 문제 4개의 `Target.lean`, `Negation.lean`, `NonVacuity.lean`, `informal.md`, `lit_brief.md` 작성 및 사람 검토 + `gate lock`.
2. `run_config.json`에 정지조건·`k`·`harness_sha`·`gate_sha` 고정, private push 브랜치 설정.
3. `gate canary` 통과 확인 후 `harness run` 시작 (run 중 사람 개입 0).

---

## 6. Run 전 확정해야 할 파라미터 체크리스트 (§10 정리)

Mac mini에서 Phase 5~6 들어가기 전 아래 값만 고정하면 된다.

| 항목 | 현재 상태 | 결정 메모 |
|---|---|---|
| 문제 4개 `Target/Negation/NonVacuity` 사람 잠금 | **확정: 예** | 사람이 run 전 잠금 (`gate lock`) |
| 자동 push 대상 (private repo / branch) | **확정: private** | `experiment-workspace` 전용 private repo에 자동 push |
| 통제군 포함 여부 | 검토 중 (권장: 포함) | 이미 풀린 작은 Lean 정리 1~2개로 하네스 정상 동작 검증 + `k` 튜닝용 |
| §8 정지조건 (노드 시도 상한, GAP 루프 상한, 깊이 N, 노드 수 M, 무진전 사이클, 전체 예산/시간) | **추후 확정 (TBD)** | 코드에는 `stop_conditions.example.json`으로 분리해 두고 실행 전 확정 |
| CLI 토큰 JSON 보고 여부 (`codex` / `agy` / `claude`) | Mac mini에서 확인 | Mac mini 새 세션 Phase 0에서 실측 |
| `comparator` / `--paranoid` 정확한 플래그 & Lean 버전 | Mac mini에서 확인 | Mac mini 새 세션 Phase 0에서 실측 |
