# 이전 하네스 (Harness 1.x) 정리 — Harness v2.0 설계용 컨텍스트

> **버전 표기 주의:** 이 문서의 `v0`~`v4`는 PDF에 나오는 **이전 하네스 내부의 개발 단계**다 (예: 내부 `v2` = sprint system).
> 이 저장소에서 새로 만드는 것은 이 전체를 바탕으로 한 **Harness v2.0**이며, 내부 `v2`와는 무관하다.

원본: [`harness_v1_experience_report.pdf`](harness_v1_experience_report.pdf) (Experience report, 2026-12, 6쪽)
대상 문제: **Computable Grain of Truth (GoT)** — 이론 CS/게임이론 open problem, Lean 4로 검증
Lean 결과: https://github.com/jackylee0503/computable-grain-of-truth
기간: 2026-11-30 ~ 12-05 (6일), 하네스 코드 약 3,700줄 Python

> **GoT 문제 현재 상태 (2026-12-08 기준):** "닫혔다"는 외부 확인은 아직 못 받음.
> 본인 판단으로는 실질적 진전(quantifier order "prior fixed first" 라인, target 014–019)이며 COROLLARY는 아닐 것으로 봄. → **미확정(claimed new, unverified)** 으로 취급.

---

## 1. 핵심 수치

| 항목 | 값 |
|---|---|
| headless agent 호출 (마지막 3일) | 192회 — prover 105, mathematician 50, planner 24, reviewer 13 |
| proof sprint / paper session / adversarial review | 9 / 7 / 12 |
| 검증된 Lean | 약 18,000줄 |
| 사람 쪽 | Claude Code 인터랙티브 세션 12개, 메시지 약 175개 |
| 최종 증명 target | 014, 015, 017, 018, 019 (015 sprint는 30분) |

## 2. 아키텍처 (최종, 6 레이어)

| 레이어 | 구성 |
|---|---|
| L0 Human + design agent | 방향 선택(quantifier order), `Target.lean` lock + focus brief 작성, library 승격/commit/novelty check |
| L1 Scheduler | `night.py` (23:00 / 04:00 윈도우, 맥 깨워두기), `budget.py` (4 quota pool, 윈도우별 할당, fallback) |
| L2 Orchestrators | `sprint.py` (plan → pregate → dig ladder → recover → report), `paper.py` (sketch → cross-attack → revise → synthesize) |
| L3 Role agents | planner, mathematician, prover(1파일만 수정), reviewer |
| L4 Gate (repo 밖) | SHA lock + rollback, spec-gaming lint, `--wfail` build, axiom audit, exact type match, Opus red team, blind back-translation |
| L5 Ground truth | Lean 4 kernel + Mathlib (허용 axiom: `propext`, `Classical.choice`, `Quot.sound`) |

### 실패에서 나온 설계 규칙
1. prover는 `Attempt.lean` **한 파일만** 수정. 나머지는 SHA-256 lock, 변경 시 rollback + 실패 처리.
2. 증명 시작 전에 statement 고정(`Target.lean`) + **non-vacuity** statement(가정이 만족 가능함) 동반.
3. 채점은 agent 손이 닿지 않는 **별도 repo**에서. gate를 건드리면 run abort.
4. paper session agent는 **텍스트로만** 답변. 파일은 스크립트가 씀, agent의 편집은 revert.
5. pool 간 상호검증: reviewer는 planner와 다른 pool, 최종 리뷰는 증명 작성 pool 제외.

### 모델 / pool (fallback 순서, `budget_config.json`)
| Role | 설정 순서 | 실제 실행 |
|---|---|---|
| prover | Codex gpt-6.2-sol(medium) → Gemini 4 neon xhigh → Antigravity Opus 5.5 → 내 Claude Code | 105 (Codex 93, Gemini 12) |
| mathematician | Gemini 4 hydrogen xhigh → Antigravity Opus → Codex → Claude Code (paper: A=Codex, B=Gemini) | 50 (Codex 27, Gemini 23) |
| planner | Antigravity Opus → Claude Code → Gemini → Codex (밤: Codex 우선) | 24 |
| reviewer | Antigravity Opus → Claude Code → Gemini high → Codex | 13 |
| gate red team | Opus 5.5 via Claude Code CLI, single shot, no tools, 주석 제거 | 12 |
| back-translation | Sonnet 또는 Codex, stripped statement만 제공 | target당 1 |

**교훈:** 누가 일했는지는 선호가 아니라 **quota**가 결정. Codex pool이 가장 오래 버텨서 증명 대부분을 함.

## 3. Proof sprint 흐름 (`sprint.py`, 4.6h 윈도우, 상태는 윈도우 간 유지)

| 단계 | 담당 | 하는 일 |
|---|---|---|
| 0 preflight | orchestrator | gate dirty / lock 깨짐 / 예상 외 편집 시 거부 |
| 1 plan | planner | target을 `sorry` lemma로 분해, `target_proof`는 lemma로 조립되어야 함 |
| 2 pregate | reviewer, mathematician | 나쁜 skeleton 거부, lemma TRUE/FALSE 판정 (FALSE는 Lean으로 반증 후 re-plan) |
| 3 dig | prover (ladder) | depth-first로 hole 닫기, 매 호출 후 측정 |
| 4 recover | orchestrator, reviewer | 깨지면 best checkpoint 복원; hole 0이면 lint fix → full gate → final review |
| 5 report | planner | sprint 리포트, `STATUS.md` 갱신, commit, morning page |

- re-plan: lemma FALSE 또는 skeleton 거부 시, 윈도우당 ≤ 2
- 정지 조건: 시간 초과 / 전 pool 예산 소진 / 열린 hole 없음 / 10라운드 무진전
- **Escalation ladder (hole 하나, 호출당 ≤ 30분):** retry×3 → math hint(반증 가능) → pool 교체 → helper lemma 분할 → 다른 pool이 adjudicate → blocked(증거 포함)
- **Budget = 실질 스케줄러:** alloc = (주간 잔여 − reserve) / 리셋까지 윈도우 수. 5시간 quota의 20% 미만이면 pool 정지(내 계정 50%). rate-limit → pool exhausted → 같은 prompt 다음 pool로.
  마지막 sprint의 8개 윈도우 **전부 "budget exhausted"로 종료** (시간이 아니라 quota가 한계).

### Paper session (`paper.py`)
서로 다른 pool의 mathematician 2명(A=Codex, B=Gemini)이 각자 sketch → 상대 sketch 공격(번호 매긴 반론 + 반례) → revise → synthesizer가 `synthesis.md` + unlocked 후보 `Target.lean` 작성 → 스크립트가 typecheck. **lock은 사람이 결정.**
효과: 잘못된 경로 대부분이 Lean 작업 전에 종이 위에서 죽음 (4개 접근 반증).

## 4. 메모리 구조

| 저장소 | 내용 | 누가 씀 |
|---|---|---|
| Rules (거의 안 바뀜) | `AGENTS.md`(역할/권한), LAB_NOTE §2 금지 패턴 4개, `lint_spec_gaming.py`, literature brief 08 (binding) | 사람 + design agent |
| Research memory (git, 보존) | `STATUS.md`, `LAB_NOTE.md`(append-only), `targets/INDEX.md`, `drafts/T3/<session>/`, `sprints/*.md`, Lean library | 사람 / orchestrator |
| Working state (gate, 비보존) | `sprint_state.json`, `progress_log.jsonl`, checkpoints, `target_lock.json`, `budget_ledger.jsonl`, `agent_runs/` | orchestrator + gate |

- agent 호출은 **stateless** — orchestrator가 저장소에서 발췌한 prompt만 봄 (예: lemma당 최근 6개 시도).
- **가장 중요한 메모리는 agent용 요약 2개: `STATUS.md`와 literature brief 08.** 이걸 바꾸면 이후 모든 agent 행동이 바뀜.

## 5. 이전 하네스 내부 개발 단계 (v0–v4)

| 날짜 | 버전 | 내용 | 무엇이 깨졌나 / 배운 것 |
|---|---|---|---|
| 11/30–12/1 | v0 single loop | Codex 1개, git worktree, launchd 2h마다, `AGENT_TASKS.md` / `PROGRESS.md`, strict build + axiom check | 생산적으로 보였지만 23파일 중 5개가 **spec gaming** (쉬운 질문에 대한 참인 정리). 금지 패턴 4개 도출 |
| 12/1 밤 | v1 external gate | grader를 repo 밖으로: SHA lock, lint, `--wfail`, axiom audit, exact type match, triviality test, Opus red team, blind back-translation, Python scout(반례 탐색), 5시간 queue daemon | target 007–009. grader 버그(universe parameter) 발견/수정 후 daemon 중지 |
| 12/2 | v2 sprint system (내부 단계) | role 분리, 4 pool fallback, progress meter, escalation ladder, checkpoint, night runner, morning page(0–5점), pixel office 뷰 | gate PASS인데 reviewer 판정이 계속 **COROLLARY** — 부품만 쌓이고 새 정리 없음 |
| 12/3 | direction change | 문헌 재검토 (인터랙티브 1세션) | 진짜 gap은 **quantifier order (prior fixed first)**. 이후 모든 target이 여기서 나옴 |
| 12/3–4 | v3 paper sessions | sketch/attack/revise/synthesize, focus brief, literature brief 전 role binding | 거짓 경로 대부분이 Lean 전에 제거 |
| 12/4–5 | v4 hardening | non-vacuity proof의 hole 미집계(조기 정지), Opus가 2,000줄 증명의 앞 80k자만 봄, 병렬 단계가 state 파일 손상, sprint당 branch 1개, 자동 style-lint fixer | target 014, 015, 017, 018, 019 증명 |

### 금지된 spec-gaming 패턴 (전부 type checker 통과)
1. **Hostage prior** — ε 뒤에 prior를 골라 이탈 시 게임을 끝내는 환경에 질량 → 상수 정책이 "ε-optimal". 잘못된 quantifier order의 참인 정리.
2. **Reward steganography** — 임의 유리수 reward의 첫 값에 프로그램 번호를 인코딩 → posterior가 한 번에 점프.
3. **Opponent-free game** — payoff가 상대를 무시하는 "multi-agent" 예제.
4. **Vacuous hypotheses** — witness 없는 가정, 또는 computability를 countability로 슬쩍 대체.
5. (루프 밖) AI가 쓴 "mock preprint"가 패턴 1을 주 정리로 그럴듯하게 제시 → **reward hacking은 보고(report) 레이어에서도 일어남.**

## 6. 사람 개입 지점

| 개입 | 예시 | 자동화 가능? |
|---|---|---|
| 무엇이 progress인지 결정 | 12/3: 부품 조립 중단, "prior fixed first" 겨냥 | 가장 어려움. novelty 판단 필요 |
| statement lock | back-translation + red team 후 `Target.lean` 승인 | 부분적 (독립 reviewer) |
| grader 수정 | universe 버그, hole 미집계, 잘린 리뷰, state 손상 | 위험: agent가 자기 grader 편집 |
| focus brief 작성 | red-team 반론을 다음 세션 brief에 반영 | 대부분 가능 |
| 승격/bookkeeping | library 이동, INDEX, STATUS, commit | 가능 |
| 재시작/예산 | quota 소진 후 하룻밤 8회 재시작 | 가능 (scheduler) |
| 중단 결정 | target 019에서 라인 종료 | 불명확 |

**사람이 이해해야 했던 것 4가지** (증명 자체는 안 따라가도 됨):
(i) quantifier order — trivial / known / new를 가름, (ii) non-vacuity, (iii) "checked" vs "new" (gate PASS vs COROLLARY), (iv) open corner가 보일 만큼의 문헌.

## 7. Meta-harness 아이디어 (원문에서도 speculation)

- 외부 루프의 대상 = 하네스 설정(prompt, brief, ladder, gate check), 내부 루프 = 연구.
- 구성: Meta-agent(하네스 변경·다음 방향 제안) → **Canary suite**(알려진 gamed 결과 5개는 반드시 reject, 알려진 good proof는 accept) → 통과 시에만 반영 → Inner loop(실행 중 grader 고정) → Lean kernel(불변). 사람은 방향과 statement만 sign-off.
- 근거:
  - **신호는 있었는데 actuator가 없었다.** target 001–010 동안 red team이 거의 매번 COROLLARY/REJECT를 냈지만 루프 안에 "새롭지 않음 → 목표 변경"으로 바꾸는 장치가 없었음.
  - **하네스 버그는 사용 중에 이상 결과로 드러났다** (조기 정지, 너무 쉬운 통과, 파일 중간을 놓친 리뷰). meta-agent가 감시할 수 있지만 grader를 약화시켜 없애면 안 됨.

## 8. 열린 질문 (원문 §7 요약)

1. 큰 agent 하나 vs 작은 role agent 여럿 — 사람 주의력은 어디로 가나?
2. meta-agent는 무엇을 최적화하나? "가치 있는 연구인가"에는 sound verifier가 없음 → 더 hack하기 쉬움.
3. verifier가 완벽하면 hacking은 위로 이동: statement 선택, grader 버그, reviewer context window, 보고서.
4. agent를 위한 library: 검증 결과 + 정확한 statement, 실패 경로와 이유, provenance, 정직한 status(checked / known / claimed-new-unverified).
5. 수학 밖으로 확장하려면 필요한 조건 (verifier, 잘못된 단계의 bounded consequence, undo 가능성…).
6. 인간 제도(수능 등)는 왜 reward hacking에도 무너지지 않나 → 하네스에 이식 가능한 성질?
7. 재귀적 개선이 "진짜 연구"라는 목적을 어떻게 유지하나?
8. agent는 무엇을 신뢰하나? stale한 `STATUS.md`를 구분 못 함.
9. 잘못된 균형(001–010의 stable fixed point)을 외부 힘 없이 탈출할 내부 메커니즘이 있나?

---

## 9. Harness v2.0을 위한 시사점 (정리자 메모 — 원문 아님)

원문의 실패/교훈에서 바로 나오는 요구사항 후보. 다음 턴 지시 전 참고용이며 확정 아님.

- **Novelty actuator:** COROLLARY/REJECT가 N회 연속이면 자동으로 direction review(문헌 재검토 세션)를 트리거. v1에서 사람이 했던 12/3 개입을 루프 안으로.
- **Grader 불변 + canary suite:** gate 변경은 canary(금지 패턴 5종 reject, known-good accept) 통과 시에만. agent는 gate 쓰기 권한 없음 유지.
- **Review context 보장:** 리뷰어 입력 truncation 금지 → 길면 분할 리뷰 후 모든 청크 커버 확인 (v4의 80k자 버그).
- **State 무결성:** 병렬 단계의 state 파일 쓰기는 lock/원자적 쓰기 (v4 손상 버그). hole 집계에 non-vacuity 파일 포함.
- **Budget-first 스케줄링:** quota가 실제 병목 → pool 소진 시 자동 재시작(v1의 하룻밤 8회 수동 재시작 제거).
- **STATUS/brief 신선도:** agent가 stale 요약을 구분 못 함 → 요약에 생성 시각·근거 commit 명시, 오래되면 재생성.
- **결과 status 정직성:** 모든 결과에 checked / known / claimed-new-unverified 태그. 보고서 레이어 hacking(패턴 5) 대비, 보고서도 red team 대상.
- **실패 경로 보존:** paper session에서 반증된 route를 구조화된 negative-knowledge로 저장.
