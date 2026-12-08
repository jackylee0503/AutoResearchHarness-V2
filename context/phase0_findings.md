# Phase 0 실측 결과 (2026-12-08, Mac mini)

구현 플랜 §5 Phase 0과 §6 체크리스트 중 이 머신에서 확인한 것. 재현용 스파이크 프로젝트는 커밋하지 않았다.

## 1. Lean 버전 & 검증 도구

| 항목 | 결과 |
|---|---|
| Lean | **4.36.0** (`elan` 기본 stable, arm64-apple-darwin). 아직 Mathlib 없는 최소 프로젝트로만 확인 |
| comparator | 별도 repo `leanprover/comparator`는 **deprecated**. v4.35.0부터 툴체인에 내장: **`lake comparator`** (도전 vs 해답 비교) + **`lake check`** (프로젝트 전체 커널 재생 + axiom 검사) |
| `--paranoid` | 독립 도구가 아니라 `lake comparator` / `lake check`의 플래그. 툴체인에 같이 들어 있는 외부 커널 전부를 추가로 돌림: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` |
| 설정 | `comparator.json`: `challenge_module`, `solution_module`, `theorem_names`, `permitted_axioms`(필수, 기본값 없음), 선택 `definition_names`, `external_kernels` |
| exit code | `0` 통과, `1` 거부(statement 불일치/금지 axiom/커널 거부/빌드 실패), `2` 시작 불가(`bwrap`/manifest/config 문제) |

### ⚠️ 차단 이슈: macOS에서 `lake comparator`가 안 돈다
`lake comparator`와 `lake check`는 검사 대상 코드를 **`bwrap`(bubblewrap, Linux namespaces) 샌드박스** 안에서 빌드한다. macOS에는 없으므로 이렇게 거부된다:
```
error: `lake comparator` sandboxes the code it checks with `bwrap`, which needs Linux namespaces.
```
우회 플래그 `--inadvisably-no-sandbox`가 있지만, 쓰면 적대적인 `Attempt.lean`이 빌드 중에 검증기 환경을 오염시킬 수 있다(도움말 표현으로 "can compromise the result fully"). 이 하네스는 보상 해킹을 전제로 하므로 쓰지 않는 것을 권장한다. 이번 스파이크에서도 실행하지 않았다.

**결정 (2026-12-08): VM 없이 Mac mini에서 직접 실행한다.**
리눅스 VM이나 export 분리 방식은 쓰지 않는다. 그러면 `lake comparator`는 `--inadvisably-no-sandbox`로 돌릴 수밖에 없으므로, 빠진 `bwrap` 역할을 macOS 쪽에서 메운다 (Phase 3 `harness-gate/gate/lean_verify.py`):
- `lake comparator --paranoid --inadvisably-no-sandbox`를 **`sandbox-exec` 프로필 안에서** 실행: 네트워크 차단, 쓰기는 `lean_proj/.lake`와 임시 디렉터리만 허용, 홈 디렉터리 읽기 차단.
- 가능하면 gate를 **별도 macOS 사용자**로 실행해 `harness-gate/` repo와 lock 원장을 에이전트 사용자가 읽지도 못하게 한다.
- comparator 전 단계(lint의 금지 토큰, `Work/<node>/Attempt.lean` 외 변경 탐지·롤백)를 그대로 유지한다. 빌드 중 오염은 이 단계들과 다중 커널(`--paranoid`)로 한 번 더 걸러진다.
- 남는 위험: 증명 파일의 메타프로그래밍(`#eval`, `initialize` 등)이 빌드 중 실행된다. 그래서 lint에서 `#eval`/`initialize`/`run_cmd`/`elab`/`macro` 등 실행 구문을 금지 토큰으로 둔다.

### 샌드박스 없이 macOS에서 확인한 것 (최소 프로젝트)
- `lake build`: OK. `sorry`는 warning으로만 나온다. 그래서 gate에서 `--wfail` 또는 lint가 반드시 필요하다.
- `#print axioms`: 정상 증명은 `does not depend on any axioms`, `axiom cheat : False`를 쓴 증명은 `depends on axioms: [cheat]`로 구분된다.
- `lake env leanchecker <Module>`, `lake env leanchecker-paranoid <Module>`: exit 0.
- `lake env leanexport <Module>`: Prelude만으로 NDJSON 650만 줄이 나온다(Mathlib이면 훨씬 크다). 잎마다 export하면 비용이 크므로 Phase 3에서 측정해야 한다.
- `con-leche`, `con-ron`: export를 `--verified` 모드로 accept했다(선언 58,543개).
- `nanoda_bin` 0.4.17: config JSON이 필요하다(인자로 export를 그냥 주면 panic). comparator가 알아서 처리하므로 직접 호출하지 않는다.

**gate 설계 영향:** 플랜 §2.2의 `lean_verify.py` 단계(`lake build --wfail` → AuditAxioms → comparator → `--paranoid`)는 대부분 **`lake comparator --paranoid` 한 번으로 합쳐진다**(statement 일치 + axiom 화이트리스트 + 다중 커널). `AuditAxioms.lean`은 `permitted_axioms`로 대체 가능하다. lint(금지 토큰)와 lock 검사는 여전히 gate가 따로 한다.

## 2. CLI JSON / 토큰 출력

| CLI | 상태 |
|---|---|
| `claude` 2.1.337 | ✅ `claude -p … --output-format json`. 샘플: [`tests/fixtures/cli/claude_print_json.sample.json`](../tests/fixtures/cli/claude_print_json.sample.json) |
| `codex` | ❌ 이 Mac에 미설치 |
| `agy` (Antigravity) | ❌ 이 Mac에 미설치 |

claude 출력 → `TokenUsage` 매핑 (`source: "cli_reported"`):
- `input` = `usage.input_tokens + usage.cache_creation_input_tokens`
- `cached_input` = `usage.cache_read_input_tokens`
- `output` = `usage.output_tokens`
- `reasoning` = `usage.output_tokens_details.thinking_tokens`
- 본문은 `result`, 실패는 `is_error` / `subtype` / `api_error_status`
- 유용한 플래그: `--json-schema`(구조화 출력 강제), `--tools ""` / `--allowedTools`(도구 제한), `--no-session-persistence`, `--permission-mode`
- rate-limit 에러 포맷은 아직 캡처하지 못했다(재현하려면 실제 한도 소진이 필요).

## 3. 남은 Phase 0 항목
- [x] gate 실행 환경 결정 → Mac mini 직접 실행 + `sandbox-exec` (위 결정)
- [ ] `sandbox-exec` 프로필 작성 후 `lake comparator --paranoid` PASS/FAIL 실측
- [ ] `codex`, `agy` 설치 후 JSON 샘플 캡처
- [ ] Mathlib 포함 프로젝트에서 `lake comparator` 소요 시간 측정
- [ ] 무인 실행: `pmset` / launchd 설정
