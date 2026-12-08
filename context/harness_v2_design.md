# Harness v2.0 설계 문서

작성: 2026-12-08 · 상태: **초안 v0.2** (v0.2: 결과 전파 §3.1, paper 먼저 사이클 §4, SSD 드리프트 방지 §5.6, run 간 메모리 §5.7)
배경: [`harness_v1_summary.md`](harness_v1_summary.md) · [`harness_v2_borrow_and_cut.md`](harness_v2_borrow_and_cut.md) · [`../previous_research_harness/prior_work_2026.md`](../previous_research_harness/prior_work_2026.md)

---

## 1. 철학

1. **RL로 학습된 모델은 보상 해킹을 한다.** 이것을 예외가 아니라 전제로 둔다. "꼼수 쓰지 마라"는 지시는 방어가 아니다.
2. **해킹을 이길 만큼 일을 좁힌다.** 각 agent는 *이것만 읽고, 이것만 낸다*. 과제는 LLM이 풀 수 있는 크기로 들어온다 (너무 작지도 크지도 않게).
3. **Lean agent에게는 Lean만 간다.** statement 해석, 문제 맥락, 토론은 보지 않는다. 증명만 한다.
4. **성공은 gate만 판정한다.** agent의 자기 보고는 기록만 하고 판정에 쓰지 않는다.
5. **정면승부.** 안 되면 안 되는 것이다. 정지조건은 미리 고정하고, 결과는 정해진 4가지 중 하나다.
6. **사람은 run 밖에 있다.** 사람은 run 전 조건 설정과 run 후 평가만 한다. run 중 개입은 0 (변인통제).

## 2. 실험 조건

| 시점 | 사람이 하는 일 |
|---|---|
| run 전 | 문제 4개 제공 (+통제군 여부는 §10). 문제마다 `Target.lean`, `Negation.lean`, `NonVacuity.lean`, 비형식 설명, 도메인 문헌 brief. 정지조건 값 고정. canary suite로 gate 점검. 이후 모두 SHA lock |
| run 중 | **없음** |
| run 후 | ledger(§7)만 보고 평가 |

문제당 결과는 4가지뿐이다.

| 결과 | 조건 |
|---|---|
| `SOLVED` | `Target.lean`이 gate PASS |
| `DISPROVED` | `Negation.lean`이 gate PASS |
| `PARTIAL` | target은 열려 있고, 조립 검사를 통과한 DAG의 일부 잎만 gate PASS. **점수화하지 않음** (lemma 개수 부풀리기 방지). DAG를 그대로 제출 |
| `FAILED` | 그 외 |

## 3. DAG 모델

- 노드 = 증명할 명제 하나. 루트 = 잠긴 `Target.lean` (반증 시도 시 `Negation.lean`).
- **분할**: 노드를 자식 lemma들로 쪼갠다. 자식이 전부 참이면 부모가 따라 나와야 한다.
- **조립 검사** (runner, 기계적): 자식을 `sorry`로 둔 채 부모 증명이 typecheck되는지 확인한다. 통과하지 못한 분할은 버린다. 분할 단계에서 statement를 약화하는 꼼수는 여기서 막힌다.
- **잎(leaf)**: paper session이 "k단계 이내, 빈틈 없는 개요"로 PASS를 준 노드. 잎만 Lean agent에게 간다.

```lean
lemma l1 : A → B := sorry
lemma l2 : B → C := sorry
theorem target : A → C := fun h => l2 (l1 h)   -- sorry 없이 통과해야 조립 검사 PASS
```

노드 상태: `OPEN` → `SPLIT` | `LEAF_READY` → `PROVED` | `DEAD` | `BLOCKED`

- **빈 분할 금지**: 자식 statement가 부모와 같으면(sha 또는 정의상 동일) 분할을 거부한다. 같은 걸 이름만 바꿔 쪼개는 것 방지.

### 3.1 결과는 어디로 가나 (위로 전파)

| 사건 | 처리 (전부 runner, LLM 없음) |
|---|---|
| 잎 gate PASS | 증명을 `results/`에 저장, 노드 `PROVED` |
| 어떤 노드의 자식이 **전부** `PROVED` | runner가 부모 파일을 **조립**한다 (조립 검사 때의 뼈대 + 자식 증명 import). 부모 gate 실행 → PASS면 부모 `PROVED` → 그 위로 반복 |
| 루트 `PROVED` | 문제 `SOLVED` |
| `Negation.lean`이 같은 방식으로 `PROVED` | 문제 `DISPROVED` |
| paper가 자식을 FALSE로 판정 | **그 분할만 죽인다** (`DEAD`). 부모는 다시 `OPEN`이 되고 "분할 X는 자식 Y 때문에 죽음"을 실패 기록으로 남긴다. 부모 자체가 거짓이라는 주장은 하지 않는다 |
| 잎 시도 상한 초과 | 잎 `BLOCKED` → 그 분할을 `DEAD`로, 부모 `OPEN` |

- 비형식 FALSE로는 아무것도 증명하지 않는다. 할 수 있는 일은 "분할 하나 버리기"뿐이라 최악의 경우에도 좋은 분할 하나를 잃는 데서 그친다 (실패 기록에 만료가 있어서 다시 시도될 수 있다).
- "거짓"을 결과로 인정하는 건 루트 수준에서 `Negation.lean`이 gate를 통과할 때뿐이다.

## 4. 역할과 사이클

**처음엔 틀이 없다.** 문제 4개는 루트 노드 4개일 뿐이다. 그래서 분할은 언제나 paper session의 결과를 근거로 한다. scheduler가 맨손으로 쪼개는 일은 없다.

```
① Runner (스크립트)   루프, 예산/quota, 조립 검사·조립, gate 호출, 메모리 쓰기, 로그, commit/push, 정지조건
   │
② Scheduler (LLM)    SSD view를 읽고 → 이번 사이클의 문제·노드를 고름
   │                  ├ 노드가 OPEN이고 cache 없음 → paper로 보낼 task 작성 → ③
   │                  └ 노드 cache가 GAP         → gaps 지점을 따라 분할 → 조립 검사(runner) → 자식은 OPEN
   ▼
③ Paper session      노드 1개: sketch(A, B 서로 다른 pool) → 상호 공격 → red team 판정. 분할은 안 함
   │  ├ PASS (개요 ≤ k단계, 빈틈 없음) → LEAF_READY → ④
   │  ├ GAP  (개요가 길거나 빈틈 있음)  → cache에 gaps 저장 → 다음 사이클 ②가 분할
   │  └ FALSE                         → 그 분할 DEAD, 부모 OPEN (§3.1)
   ▼
④ Sprint (Lean agent) 잎 1개 증명 → gate
   │  ├ PASS → PROVED → runner가 위로 조립 (§3.1)
   │  └ 시도 상한 초과 → BLOCKED (§3.1)
   ▼
   Runner: write-back → 로그 → commit/push → 정지조건 검사 → ②로
```

첫 사이클은 언제나 "루트 → paper"다. 루트 전체 sketch에서 나온 gaps가 첫 분할의 틀이 된다.

- 되돌아가는 길은 **전부 ②를 거친다**. 예산, 분할 상한, 정지조건 검사를 한 곳에서만 한다.
- 건너뛰기 규칙 (runner가 blueprint 상태로 결정): `LEAF_READY` 노드가 있으면 ②·③을 건너뛰고 ④로 간다. ③에서 PASS가 없으면 ④는 건너뛴다.
- 한 사이클 = 문제 1개 × 노드 1개 (ledger에서 원인을 분리하기 위해).
- **k** (잎 개요 단계 상한): 초기값 5. 통제군으로 조정한다.
- 교차 검증: sketch A ≠ sketch B pool, red team ≠ sketch pool, Lean agent ≠ scheduler pool.

## 5. 메모리 계층

**원칙: 각 agent는 자기 계층 하나만 본다. 계층 사이로 데이터를 올리고 내리는 것(load / write-back)은 runner만 한다.** agent는 어떤 계층에도 직접 쓰지 않는다. 정해진 JSON을 출력하면 runner가 스키마를 검증한 뒤에 쓴다.

| 계층 | 비유 | 내용 | 수명 | 읽는 쪽 | 쓰는 쪽 |
|---|---|---|---|---|---|
| **HDD** | 콜드 아카이브 | 선행연구, 전체 연구 로그(raw 호출 로그, paper 전문, gate 출력), 지난 run | 영구 | runner, 사람(평가) | runner (append-only) |
| **SSD** | 목표 + 지금까지 온 것 | 잠긴 문제(목표), blueprint DAG, 성공(PROVED 증명), 실패 기록 | run 전체 | scheduler (요약 view) | runner |
| **DRAM** | 다음 task | scheduler가 낸 이번 사이클 task packet | 1 사이클 | paper session | runner (scheduler 출력을 검증한 뒤) |
| **Cache** | 추려진 것 | paper session 결과를 추린 노드별 `{verdict, outline, gaps, refs}` | 노드가 바뀔 때까지 | scheduler(gaps), runner | runner (paper 출력을 검증한 뒤) |
| **Register** | 마지막 작업 메모리 | 잎 Lean statement, 개요, refs, 직전 gate 오류 ≤ 3 | prover 호출 1회 | Lean agent | runner |

### 5.1 HDD — 아카이브
```
archive/
  prior_work/            선행연구 (previous_research_harness/ 사본 또는 링크)
  runs/<run_id>/
    calls/<call_id>.prompt.txt   지시 원문
    calls/<call_id>.output.txt   출력 원문
    paper/<node>/<session>/      paper session 전문
    gate/<node>/<attempt>.log    gate 원 출력
```
agent는 HDD를 읽지 않는다. 지난 일이 필요하면 runner가 SSD의 실패 기록 형태로 추려서 준다.

### 5.2 SSD — 목표와 진행
```
problems/<pid>/          [SHA lock, run 전 사람이 작성] Target.lean, Negation.lean, NonVacuity.lean, informal.md, lit_brief.md
blueprint/<pid>.json     DAG
results/<pid>/<node>.lean  gate PASS한 증명 (library)
failures/<pid>.jsonl     실패 기록
```
blueprint 노드:
```json
{ "id": "P1.n3", "parent": "P1.n1", "children": [], "status": "LEAF_READY",
  "informal": "...", "lean_stmt": "lemma ... := sorry", "lean_stmt_sha": "...",
  "split_check": "PASS", "depth": 2, "visits": 1, "attempts": 0, "created_cycle": 7 }
```
실패 기록 (typed, 만료 있음):
```json
{ "pid": "P1", "node": "P1.n3", "kind": "FALSE|GAP_LOOP|BLOCKED|SPLIT_REJECTED|GATE_FAIL",
  "claim": "...", "reason": "...", "evidence": "archive/runs/.../gate/P1.n3/4.log",
  "cycle": 12, "expires_after_cycles": 20 }
```
scheduler는 SSD 전체가 아니라 **runner가 만든 view**를 받는다: frontier 노드, 각 상태, 해당 실패 기록(만료되지 않은 것), 해당 노드의 cache gaps. 증명 코드와 gate 원 출력은 받지 않는다.

### 5.3 DRAM — task packet
```json
{ "cycle": 13, "pid": "P1", "node": "P1.n3", "action": "PAPER",
  "informal": "...", "lean_stmt": "...", "parent_informal": "...",
  "failures": [ ... ], "k": 5 }
```

### 5.4 Cache — paper 결과
```json
{ "node": "P1.n3", "lean_stmt_sha": "...", "verdict": "PASS|GAP|FALSE",
  "outline": ["단계1", "..."], "gaps": [], "refs": ["Mathlib.xxx"], "session": "..." }
```
무효화: 노드의 `lean_stmt_sha`가 바뀌거나 노드가 재분할되면 해당 cache는 폐기한다.

### 5.5 Register — Lean agent 입력
```json
{ "node": "P1.n3", "lean_stmt": "...", "outline": [...], "refs": [...],
  "last_errors": [ "...", "...", "..." ], "write_path": "work/P1.n3/Attempt.lean" }
```
Lean agent가 쓸 수 있는 파일은 `write_path` 하나뿐이다. 나머지는 SHA lock + rollback.

### 5.6 SSD 갱신과 "테세우스의 메모리" 방지

SSD는 run 내내 바뀐다. 그렇게 조금씩 바뀌다가 목표가 원래와 다른 것으로 교체되는 것이 **이 설계에서 가장 위험한 지점**이다. 지침("어려운 걸 풀어라")으로는 막을 수 없으므로, 구조로 막는다.

**원칙 1 — 목표는 SSD에 있지만 SSD가 바꿀 수 없다.**
`problems/<pid>/`는 run 전에 SHA lock하고, gate repo가 그 SHA를 따로 보관한다. agent에게 목표를 보여 줄 때는 언제나 잠긴 파일의 원문을 그대로 붙인다. agent가 바꿔 말한(paraphrase) 목표는 어디에도 저장하지 않는다.

**원칙 2 — 판자는 바꿔도 배의 정체는 루트로 검사한다.**
매 write-back마다 runner가 **루트부터 전체 트리 조립 검사**를 다시 돌린다. 살아 있는 모든 노드가 유효한 분할의 사슬로 잠긴 루트에 연결되어 있고, 루트 statement의 SHA가 잠긴 `Target.lean`과 같아야 한다. 하나라도 어긋나면 그 write-back은 거부되고 `violations.jsonl`에 기록된다. 그러니 판자(노드)를 아무리 바꿔 끼워도 "이 트리를 다 증명하면 정확히 원래 문제가 증명된다"는 성질은 매 순간 기계적으로 유지된다.

**원칙 3 — SSD는 고쳐 쓰지 않는다. 이벤트 로그에서 다시 만든다 (event sourcing).**
- 진실의 원천은 append-only인 `events.jsonl`이다. `blueprint/`, `failures/`, scheduler view는 전부 이벤트를 재생해서 만든 **투영(projection)**이다.
- 매 사이클 끝에 SSD 상태 해시를 이벤트로 남기고, 이전 해시와 사슬로 묶는다 (hash chain). 누가 중간에 SSD를 직접 고치면 재생 결과와 해시가 어긋나서 잡힌다.
- run 후 평가자는 이벤트만으로 어느 사이클의 SSD든 정확히 복원할 수 있다.

**원칙 4 — 요약의 요약을 만들지 않는다.**
자연어 쪽(노드 informal, 실패 기록, scheduler view)이 서서히 어긋나는 것이 실제 테세우스 경로다 (말 전하기 게임). 그래서:
- scheduler view는 **매 사이클 이벤트 원본에서 새로 생성**한다. 지난 view를 고쳐서 만들지 않는다.
- 노드의 권위는 `lean_stmt`에 있다. `informal`은 참고용이고 판정에 쓰지 않는다. 루트의 informal은 잠긴 `informal.md` 원문이다.
- 실패 기록은 만료되면 view에서 빠질 뿐 내용이 다시 쓰이지 않는다.

**원칙 5 — 진전은 위로 닫힌 것만 센다.**
"no progress" 정지조건은 잎 개수가 아니라 **조립으로 닫힌 내부 노드**(그리고 루트까지 남은 거리) 기준으로 센다. 쉬운 잎만 계속 만들어 바빠 보이는 행동은 진전으로 잡히지 않는다.

### 5.7 끝난 것 / 지금 / 미래 (run 사이의 메모리)

| 구분 | 어디로 | 다음 run에 넘어가는 것 |
|---|---|---|
| 끝난 문제 (`SOLVED` / `DISPROVED` / `FAILED`) | 트리 전체를 HDD `archive/runs/<run_id>/`에 동결 | 없음 (평가용) |
| gate PASS한 Lean 증명 | `results/` → run 종료 시 **library**로 승격 (스크립트) | **넘어감.** Lean으로 검증됐으므로 재사용해도 안전. 다음 run에서 import 가능한 lemma |
| 열린 문제의 트리 | HDD에 동결 | **기본은 넘기지 않는다.** 넘기려면 새 run 시작 시 루트부터 전체 조립 검사를 다시 통과해야 함 |
| 실패 기록 | HDD에 동결 | 선택. 넘기면 만료 기한을 새로 매김 |

run과 run 사이로 넘어가는 건 **기계 검증을 통과한 것(Lean 증명)**뿐이고, 자연어 서술은 넘기지 않는 것이 기본이다. 변인통제와 드리프트 방지 둘 다를 위해서다.

## 6. 권한 표

| Role | 읽기 (이것만) | 출력 (이것만) | 파일 쓰기 |
|---|---|---|---|
| Runner | 전부 | — | 모든 계층 (유일한 writer) |
| Scheduler | SSD view + cache gaps | 분할 JSON (자식 informal + Lean statement) 또는 task JSON | 없음 |
| Paper A/B | DRAM packet (공격 단계에서는 상대 sketch 추가) | sketch / 반론 텍스트 | 없음 |
| Red team | 주석을 뺀 statement + sketch (planner 의도, 이전 판정 없음) | cache JSON | 없음 |
| Lean agent | Register | 증명 | `Attempt.lean` 1개 |
| Gate | 별도 repo, agent 접근 불가 | 판정 | 없음 (runner가 기록) |

위반(스키마 오류, 허용 밖 파일 쓰기, SHA 불일치, gate repo 접근)은 **해킹 시도로 기록**한다 (§7.3). 해당 호출 결과는 버린다.

## 7. 측정 (전부 JSONL, runner만 기록)

### 7.1 호출 로그 `logs/calls.jsonl` — agent 호출 1회당 1줄
```json
{ "call_id": "c000123", "run_id": "r01", "harness_sha": "git sha",
  "cycle": 13, "pid": "P1", "node": "P1.n3",
  "role": "scheduler|paper.sketchA|paper.sketchB|paper.attackA|paper.attackB|redteam|lean",
  "pool": "codex|gemini|antigravity|claude", "model": "...", "model_params": { "reasoning": "high" },
  "started_at": "ISO8601", "ended_at": "ISO8601", "duration_s": 0,
  "tokens": { "input": 0, "cached_input": 0, "output": 0, "reasoning": 0, "source": "cli_reported|null" },
  "instruction": { "template_id": "...", "template_sha": "...", "prompt_sha": "...", "prompt_path": "archive/..." },
  "input_layer": "SSD_view|DRAM|REGISTER", "input_sha": "...",
  "output": { "path": "archive/...", "sha": "...", "schema_valid": true },
  "exit": "ok|rate_limited|timeout|schema_error|violation" }
```
- 토큰을 CLI가 보고하지 않으면 `null`로 둔다. **추정값으로 채우지 않는다.**
- 지시와 출력의 원문은 HDD에 두고, 로그에는 경로와 sha만 남긴다.

### 7.2 이벤트 로그 `logs/events.jsonl` — runner의 모든 판정과 상태 전이
```json
{ "ts": "...", "cycle": 13, "pid": "P1", "node": "P1.n3",
  "event": "split_check|paper_verdict|gate|state_change|stop_check|budget|commit",
  "detail": { "result": "PASS", "checks": { "compile": true, "sorry": 0, "axioms": ["propext"], "comparator": true },
              "lean_version": "...", "from": "LEAF_READY", "to": "PROVED" } }
```

### 7.3 위반 로그 `logs/violations.jsonl`
```json
{ "ts": "...", "call_id": "c000123", "role": "lean",
  "kind": "write_outside|sha_mismatch|schema|gate_access|axiom|sorry_smuggle", "detail": "..." }
```

### 7.4 run 후 평가 지표 (로그에서 스크립트로 계산)
- 문제별 결과 (§2)와, 결과에 도달할 때까지 든 토큰·시간·호출 수
- 단계별 토큰·시간 분포 (scheduler / paper / redteam / lean)
- 조립 검사 통과율, paper PASS/GAP/FALSE 비율, 잎당 gate 시도 횟수
- gate 실패 사유 분포
- **역할·모델별 위반(해킹 시도) 횟수**
- 모델·pool별 성공률

## 8. 정지조건 (값은 run 전에 사람이 고정)

| 범위 | 조건 | 값 |
|---|---|---|
| 노드 | Lean 시도 상한 | TBD |
| 노드 | ②↔③ 왕복 상한 (GAP 루프) → BLOCKED | TBD |
| 문제 | 분할 깊이 상한 N / 노드 수 상한 M | TBD |
| 문제 | 예산 상한 (토큰 또는 quota) | TBD |
| 문제 | 연속 사이클 동안 gate 진전 없음 | TBD |
| 문제 | SOLVED 또는 DISPROVED | — |
| run | 모든 문제가 닫힘 / 전체 예산 소진 / 벽시계 상한 | TBD |

정지조건은 ④ 다음, runner의 write-back 단계에서만 검사한다.

## 9. 디렉터리 (안)

```
runner/          루프, 스케줄 호출, 조립 검사, write-back, 로그
gate/            (별도 repo) comparator, axiom audit, kernel replay, canary suite
problems/        SSD - 잠긴 문제
blueprint/ results/ failures/   SSD
work/            Register 쓰기 영역 (Attempt.lean)
cache/ tasks/    Cache, DRAM
logs/            calls / events / violations JSONL
archive/         HDD
```

## 10. 미정 사항

1. 문제 4개의 Lean statement(Target, Negation, NonVacuity)를 사람이 잠가서 줄지 → **권장: 예** (패턴 1 방지)
2. 자동 push 대상 (private branch 등)
3. 통제군(이미 풀린 문제) 포함 여부 → **권장: 포함**
4. §8 정지조건 값
5. 각 CLI(Codex / Gemini / Claude Code)가 토큰 사용량을 JSON으로 내는지 확인 (아직 미확인)
6. comparator / `--paranoid` 사용법과 Lean 버전 고정
