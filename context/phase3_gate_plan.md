# Phase 3 구현 플랜 — `harness-gate` 레포

작성: 2026-12-09 · 대상: `~/dev/harness-gate` (로컬 `git init`만 됨, 커밋 0개)
기준: [`remaining_implementation_plan.md`](remaining_implementation_plan.md) Phase 3 · [`phase0_findings.md`](phase0_findings.md) §1 · 테스트 계약 `~/dev/harness-gate/tests/README.md`

> **상태 (2026-12-09):** 이 플랜보다 먼저 `0a192fc`에서 구현이 끝나 있었다(`lean_verify`는 스테이징 대신 `lean_proj/Work/_GateTmp_*`에 challenge를 잠시 쓰고 지우는 방식). 오프라인 테스트 167개와 실제 Lean 통합 테스트 12개(canary 5/5, verify-leaf PASS/FAIL/VIOLATION) 모두 PASS. private 레포 `jackylee0503/harness-gate`에 push 완료. 남은 것: Step 8(`AutoResearchHarness-V2` 연동), 스테이징 방식 전환 여부 결정.

**원칙: 테스트가 먼저 있다.** 테스트 179개(gate) + 9개(`AutoResearchHarness-V2/tests/test_gate_client.py`)가 이미 계약을 고정했다. 구현은 테스트를 바꾸지 않고 통과시킨다. 테스트가 틀렸다고 판단되면 고치기 전에 사람에게 묻는다.

---

## 0. 실측으로 확정된 사실 (`lake comparator --help`, Lean 4.36.0)

| 사실 | 설계 영향 |
|---|---|
| 설정은 `--config=<file>` (기본값: cwd의 `comparator.json`) | gate가 임시 디렉터리에 `comparator.json`을 만들고 `--config=`로 넘긴다 |
| 프로젝트에 `lake-manifest.json`이 **미리** 있어야 함 (샌드박스 안에서는 프로젝트 디렉터리에 못 쓴다는 전제) | `preflight`가 `lean_proj/lake-manifest.json` 존재를 확인. canary 케이스용 manifest는 Step 6에서 생성해 커밋 |
| `challenge_module`, `solution_module`은 **프로젝트 안의 모듈 이름** | challenge 원문을 어딘가에 모듈로 놓아야 함 → 아래 "스테이징 프로젝트" |
| `lake check --paranoid` = 기본 타깃 빌드 + export + 커널 재생 + 비표준 axiom 거부 | `NonVacuity.lean` 검사(`backend.check`)에 사용 |
| `--challenge-from-export`, `--solution-from-export`로 export 파일을 직접 넘길 수 있음 | 지금은 안 씀. challenge 빌드 비용이 문제되면 Step 7에서 검토 |
| 툴체인에 외부 커널 5종 동봉 (`leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) | `--paranoid`만 켜면 됨. `external_kernels`는 config에 넣지 않음 (테스트가 강제) |

### 핵심 설계 결정: 스테이징 프로젝트
gate는 `lean_proj`에 아무것도 쓰지 않는다 (`test_backend_leaves_no_files_outside_lake`). 검증마다:

```text
WORK_TMP/<job_id>/proj/
├── lakefile.toml, lean-toolchain, lake-manifest.json   ← lean_proj에서 복사
├── Library/                                            ← lean_proj에서 복사 (잠금 검증된 것)
├── Work/<node>/Attempt.lean                            ← 검증 시점 스냅샷 복사
├── GateChallenge.lean                                  ← stmt 원문 (gate가 작성)
├── .lake/packages → lean_proj/.lake/packages           ← symlink (Mathlib 빌드 결과 재사용, 읽기 전용)
└── comparator.json
```

- 장점: `lean_proj` 무변경, 검증 중 Attempt 변경(TOCTOU) 차단, challenge를 호출자가 고칠 경로 없음.
- `lakefile.toml`에 `GateChallenge` 모듈이 빌드 대상에 들어가도록 gate가 스테이징 사본의 lakefile에 `[[lean_lib]] name = "GateChallenge"`를 덧붙인다 (원본 lakefile 무변경).
- 비용: 매번 `Library/` + Attempt 재빌드. Mathlib은 symlink라 재빌드 없음. Step 7에서 실측.
- 샌드박스 쓰기 허용: `WORK_TMP` (스테이징 전체) + `LEAN_PROJ/.lake` (테스트 계약상 허용; 실제로는 안 쓰는 게 목표).

---

## 1. 모듈 & 의존 방향

```text
cli.py ──► canary.py ──► cli (in-process 호출)
  ├─► verdict.py          (의존 0)
  ├─► lint.py             (의존 0)
  ├─► locks.py            (의존 0)
  └─► lean_verify.py ──► lint.strip_comments (declared_names용)
sandbox/lean_verify.sb    (데이터)
```
파일당 100~200줄. `cli.py`가 커지면 `gate/commands.py`(verify 체인)로 분리.

---

## 2. 단계별 작업 (순서 = 의존 순서)

각 단계는 해당 테스트가 전부 통과해야 끝난다. `uv run pytest tests/<file>` 기준.

### Step 1 — `gate/verdict.py` (~60줄) · `test_verdict.py` (12)
- `Result(StrEnum)`, `EXIT_CODES`, frozen `Verdict` dataclass.
- `__post_init__` 불변식: `VIOLATION ⇔ violations` 비어 있지 않음, `PASS ⇒ errors == []`.
- `to_dict()`, `to_json()` (`separators` 고정, `ensure_ascii=False`, 한 줄).
- 헬퍼: `Verdict.infra(errors, gate_sha, lean_version)` — CLI 곳곳에서 씀.

### Step 2 — `gate/lint.py` (~150줄) · `test_lint.py` (47)
- `strip_comments`: 문자 단위 상태 기계. 상태 = 코드 / 문자열(`"…"`, `\"` 이스케이프) / 문자 리터럴(`'x'`) / 줄 주석 / 블록 주석(깊이 카운터). 주석 문자는 공백으로, `\n`은 유지 → 줄 번호 보존.
  - 주의: `'`는 식별자 안(`h'`)에도 나오므로 문자 리터럴은 `'` 다음 1글자(+이스케이프) 뒤 `'`일 때만.
- 토큰 검사용 텍스트 = `strip_comments` 결과에서 문자열 리터럴 **내용**을 공백으로 바꾼 것.
- 매칭: `(?<![\w'!?])TOKEN(?![\w'!?])` (`\w`는 유니코드). 앞에 `.`은 허용 → `Lean.ofReduceBool` 잡힘, `Nat.unsafe_like_name`은 뒤의 `_` 때문에 안 잡힘.
  - `#eval`은 뒤의 `!` 허용 (`#eval!`).
  - `@[init`: 별도 정규식 `@\[\s*(?:init|builtin_init)\b`.
- 결과: `Finding(token, line)`을 원문 위치 순으로 정렬. `errors`={sorry, admit}, 나머지 `violations`.
- v1 `lint_spec_gaming.py` 참고본은 로컬에 없음 (`previous_research_harness/`에 코드 없음) → 테스트 기준으로 새로 작성.

### Step 3 — `gate/locks.py` (~150줄) · `test_locks.py` (12)
- 저장 형식 (`state_dir/`):
  - `locks/<quoted-name>.json`: `{"name", "root", "files": {rel: {"kind": "file"|"symlink", "sha256"?, "target"?}}}`
  - `blobs/<sha256>`: 내용 사본 (content-addressed, 확장자 없음 → `*.json`만 dict라는 테스트 조건 충족)
- `lock`: `root.resolve()` 기준 `state_dir.resolve()`가 root 안이면 `ValueError`. 재귀 순회, symlink는 따라가지 않고 `kind=symlink`로 기록. 쓰기는 임시 파일 → `os.replace` (원자적).
- `verify`: 현재 트리 스캔과 비교 → 변경·삭제·추가 rel 경로 정렬 반환.
- `rollback`: 대상 경로를 지우고(파일/symlink) 원장에 있으면 blob에서 복원, 없으면(추가된 파일) 삭제. 빈 디렉터리 정리는 하지 않아도 됨.
- 이름 → 파일명: `urllib.parse.quote(name, safe="")`.

### Step 4 — `gate/lean_verify.py` 순수 함수부 (~120줄) · `test_lean_verify.py` (30)
- `module_name`: `PurePosixPath` 검증(절대경로·`..`·빈 컴포넌트·`.lean` 아님 → `ValueError`), `.`이 든 컴포넌트는 `«»`.
- `declared_names`: `strip_comments` 후 줄 단위 스캔. `namespace X.Y` push / `end X.Y` pop (이름 있는 `section`도 `end`로 pop해야 하므로 스택에 종류 기록). 선언 정규식: 선택적 `@[…]`, 수식어(`private|protected|noncomputable|partial|nonrec`) 뒤 `theorem|lemma` → 정리, `def|abbrev` → 정의.
- `comparator_config`, `comparator_argv`, `interpret`, `LeanOutcome`, `PERMITTED_AXIOMS`.
  - `comparator_argv`: `["sandbox-exec","-f",profile,"-D",f"HOME=…","-D",f"LEAN_PROJ=…","-D",f"WORK_TMP=…","lake","comparator",f"--config={cfg}","--paranoid","--inadvisably-no-sandbox"]`.
  - `interpret`: rejected/infra일 때 stdout+stderr 마지막 ~40줄을 `errors`에.
- `LeanBackend` = `typing.Protocol`.

### Step 5 — `gate/cli.py` (~200줄, 넘으면 분리) · `test_cli_verify_leaf.py` (19), `test_cli_verify_root.py` (10), `test_cli_admin.py` (14)
- `GateContext` (mutable dataclass), `default_context()`:
  - `gate_repo` = `Path(gate.__file__).parents[1]`; `gate_sha()` = `git rev-parse HEAD` + `git status --porcelain` 비어 있는지.
  - `state_dir` = `$GATE_STATE_DIR` 또는 `<gate_repo>/state` (gitignore됨 → dirty로 안 잡힘).
  - `lean_version()` = `lean --version` 파싱; `backend` = `LakeBackend`; `sandbox_profile` = `<gate_repo>/sandbox/lean_verify.sb`.
- `main(argv, *, ctx=None)`: argparse 서브커맨드. 인자 오류는 argparse의 `SystemExit` 그대로 (verify-root의 `--stmt-file`, 잘못된 `--side` 테스트가 이를 기대). 그 외 예외는 전부 잡아 `INFRA_ERROR` JSON → exit 3.
- **verify 체인** (leaf/root 공통 함수 하나, 각 단계 실패 시 즉시 반환, 미실행 check는 `None`):
  1. `gate_sha()` dirty → INFRA
  2. `lean_proj` 디렉터리 존재, `attempt == f"Work/{node}/Attempt.lean"` (문자열 정확히 일치) → 아니면 INFRA
  3. 잠금: `problem:<pid>` 없음 → INFRA. `Library/` 있는데 `library` 잠금 없음 → INFRA. 변조 → rollback 후 VIOLATION (`violations`에 `"locked file changed: problems/P1/Target.lean"` 형식)
  4. challenge 결정: leaf = `--stmt-file` 내용, root = 잠긴 `Target.lean`/`Negation.lean` (negation 파일 없음 → INFRA)
  5. Attempt 없음 → FAIL
  6. lint: violations → VIOLATION, errors → FAIL
  7. `backend.compare` → ok: `comparator/paranoid/axioms_ok=True` / rejected: FAIL, `comparator=False` / infra: INFRA
  8. root+target: `NonVacuity.lean` 없음 → FAIL (`non_vacuity=False`, 오류에 "NonVacuity"), 있으면 `backend.check` 결과
- `lock`/`unlock`: dirty → INFRA. `lock --pid`는 `problems/<pid>/Target.lean` 존재 필수. 이미 잠김 + `--replace` 없음 → FAIL + errors.
- `preflight --expected-lean`: dirty / 프로필 없음 / `shutil.which("sandbox-exec")` 없음 / 버전 불일치 → INFRA (오류에 실제 버전 포함). (실제 환경용으로 `--lean-proj`를 주면 `lake-manifest.json` 존재도 확인; 테스트는 안 줌.)

### Step 6 — `gate/canary.py` (~80줄) + canary manifest · `test_canary.py` (8)
- `run_canary(cases_dir, ctx)`: 케이스마다 `tempfile.TemporaryDirectory`에 복사 → 임시 `state_dir`로 ctx 복제(`dataclasses.replace`, backend·sha 함수는 공유) → `lock --run-dir <tmp> --pid` → `tamper` 적용 → `main([case.command, …])` in-process, stdout 캡처(`contextlib.redirect_stdout`) → 실제 판정 비교.
- 보고서 `{"verdict": "PASS"|"FAIL", "cases": {name: {"expected", "actual", "ok"}}}`, CLI는 PASS면 0, 아니면 1.
- `cli canary`의 `--cases` 기본값 = `<gate_repo>/canary_cases`.
- 실제 Lean 실행을 위해 각 케이스 `lean_proj/`에서 `lake update` 한 번 돌려 `lake-manifest.json` 생성 후 커밋 (의존성 없음 → 내용 거의 빈 manifest).

### Step 7 — `sandbox/lean_verify.sb` + `LakeBackend` (실측 단계) · `test_sandbox_profile.py` (15), `test_integration_lean.py` (12)
**7a. 프로필 (Lean 없이, 지금 바로 가능)**
```scheme
(version 1)
(deny default)
(allow process-fork process-exec signal sysctl-read mach-lookup ipc-posix-shm)
(allow file-read* (subpath "/usr") (subpath "/System") (subpath "/Library")
                  (subpath "/private/etc") (subpath "/dev") (literal "/") ...)
(allow file-read* (subpath (param "LEAN_PROJ")) (subpath (string-append (param "HOME") "/.elan")))
(allow file-read* file-write* (subpath (param "WORK_TMP")))
(allow file-write* (subpath (string-append (param "LEAN_PROJ") "/.lake")) (literal "/dev/null"))
(deny network*)
```
- `deny default`부터 시작해 `test_baseline_command_runs`가 통과할 때까지 허용을 하나씩 추가 (`log show --predicate 'sender=="Sandbox"'`로 거부 로그 확인). HOME 아래는 명시 허용 외 전부 거부되는지 테스트로 확인.
- 경로는 `realpath` 기준 (`/var` → `/private/var`). gate가 `-D` 값을 넘길 때 항상 `resolve()`.

**7b. `LakeBackend` (실제 comparator 실행 — 사용자 승인 필요)**
- `compare`: 스테이징 프로젝트 생성 → `comparator.json` → `comparator_argv` 실행 (cwd=스테이징, timeout) → `interpret`. 끝나면 스테이징 삭제(실패 시 보존 옵션은 env로).
- `check`: 스테이징에 `GateNonVacuity.lean`만 기본 타깃으로 → `sandbox-exec … lake check --paranoid --inadvisably-no-sandbox`.
- 실측 항목: lake가 샌드박스 안에서 추가로 필요로 하는 경로(예: `~/.cache`, `TMPDIR`) → 환경변수(`TMPDIR=WORK_TMP`, `LAKE_HOME` 등)로 돌리는 쪽을 우선, 프로필 완화는 최후. 1회 소요 시간 기록 → `phase0_findings.md`.
- ⚠️ 이 단계는 `--inadvisably-no-sandbox` 실행이 필요하다. 이전 세션에서 자동 모드가 차단했으므로 **사용자 승인 후** `GATE_LEAN_INTEGRATION=1 uv run pytest -m lean` 실행.

### Step 8 — `AutoResearchHarness-V2` 연동 · `test_gate_client.py` (+9)
- `GateClient(argv_prefix, *, timeout_s, gate_repo=None, expected_sha=None)`: `gate_repo`가 있으면 호출 전후 `git status --porcelain`(비어야 함)·`rev-parse HEAD == expected_sha`, verdict의 `gate_sha == expected_sha`. 레포 없음 포함 전부 `GateInfraError`.
- `verify_root(lean_proj, run_dir, pid, node, side, attempt)` 추가 (`--stmt-file` 없음).
- `runner_proving.py`: 노드가 `<pid>.root`/`<pid>.neg`이면 `verify_root(side=target|negation)`, 아니면 `verify_leaf`.
- `cli.py run`: `--gate-repo` 옵션 + `run_config.gate_sha`를 `expected_sha`로.
- `fake_gate.py`: `verify-root` 서브커맨드 추가 (mock E2E 유지).

### Step 9 — 마무리
- `ruff check`, 전체 `pytest` (양 레포), `gate canary` 실제 5/5.
- harness-gate 첫 커밋 → `gate_sha` 확정. private GitHub 레포 생성·push는 사용자 확인 후.
- `phase0_findings.md`의 남은 항목 체크(`sandbox-exec` 실측), `remaining_implementation_plan.md` Phase 3 상태 갱신.

---

## 3. 완료 기준 (Phase 3)
- [ ] `harness-gate`: 오프라인 테스트 전부 PASS (`-m "not lean"`)
- [ ] `test_sandbox_profile.py` 전부 PASS (Mac mini 실측)
- [ ] `GATE_LEAN_INTEGRATION=1`: canary 5/5 + verify-leaf PASS/FAIL/VIOLATION 실측 PASS
- [ ] `AutoResearchHarness-V2`: `test_gate_client.py` 포함 전체 PASS, mock E2E 유지
- [ ] 실제 `gate` 바이너리로 runner 통합 1회 (작은 문제, mock agent)

## 4. 위험 & 미정
| 위험 | 대응 |
|---|---|
| `sandbox-exec`는 deprecated (macOS 25에서 동작은 함) | 프로필 테스트가 매 preflight에서 깨짐을 잡음. 깨지면 별도 macOS 사용자 격리로 대체 |
| lake가 샌드박스 안에서 예상 밖 경로를 요구 | 7b에서 거부 로그 기반으로 최소 허용. HOME 전체 읽기 허용은 금지 |
| 스테이징 재빌드 비용 (Library가 커질 때) | 7b 실측 후 `--solution-from-export` 또는 Library `.olean` 재사용 검토 |
| `declared_names`가 정규식 파서라 특이 문법(`theorem «x y»`, `where` 블록) 놓침 | 문제 statement는 사람이 잠그므로 범위 제한 가능. 놓치면 comparator가 이름 불일치로 거부 → FAIL(안전한 방향) |
| comparator 거부 사유(axiom vs statement) 구분 불가 | 판정은 FAIL로 통일. VIOLATION 판정은 lint·lock만 담당 (테스트 계약) |
| gate와 agent가 같은 macOS 사용자 | Phase 3 범위 밖. Phase 5 전 권장 사항으로 유지 |
