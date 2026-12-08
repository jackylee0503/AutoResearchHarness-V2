# Harness v2.0 — 차용할 것 / 줄일 것 / 유지할 것

근거 자료
- 이전 하네스: [`harness_v1_summary.md`](harness_v1_summary.md)
- 2026 선행연구: [`../previous_research_harness/prior_work_2026.md`](../previous_research_harness/prior_work_2026.md)

작성일: 2026-12-08 · 상태: **초안 (결정 전)**

판단 기준은 하나다. **이전 하네스에서 사람 손이 가장 많이 들어간 곳**(novelty 판단, grader 수정, bookkeeping, 재시작)을 줄이는가, 아니면 늘리는가.

---

## 1. 차용할 것 (우선순위 순)

| # | 무엇 | 출처 | 이전 하네스의 어떤 문제를 푸나 | 비용 |
|---|---|---|---|---|
| 1 | **Novelty 단계를 루프 안에 넣기**: 문헌·정리 검색 도구(arXiv 검색 + LeanSearch/Matlas류) + "COROLLARY/REJECT가 N회 연속이면 direction review 자동 트리거" | Rethlas+Archon, Aletheia (13개 중 9개가 기존 결과), OEIS A167481 재분류 | 001–010 fixed point: **신호는 있었는데 actuator가 없었다**. 12/3 방향 전환을 사람이 직접 했다 | 중 |
| 2 | **Blueprint를 단일 system of record로**: target → lemma DAG, 각 노드에 statement / status / 증명 위치 / 출처. agent는 요약문 대신 blueprint를 읽음 | LeanMarathon | `STATUS.md` stale 문제 (열린 질문 8), 메모리 파일 6–7개 분산, 병렬 단계의 state 손상 | 중 |
| 3 | **Gate에 Lean FRO comparator + `--paranoid` 다중 kernel replay** | Xena 블로그, FrontierMath Erdős, Eureka | 자체 구현한 exact type match에서 universe 버그가 났다 (v1). 검증된 외부 도구로 대체 | 하 |
| 4 | **Fidelity-first 2단계**: 1단계 = statement 충실도 안정화 (back-translation + red team + non-vacuity + 문헌 대조), 통과 전에는 증명 금지. 2단계 = DAG를 leaf부터 병렬로, CI-gated | LeanMarathon | 이미 비슷하게 했지만 명시적인 단계가 아니었다. paper session과 sprint 경계가 애매했다 | 하 |
| 5 | **Typed failure record (negative knowledge)**: 반증된 route와 FALSE lemma를 `{가설, 반례/이유, 증거 경로, 날짜, 만료조건}`으로 저장. planner는 각 record를 채택하거나 거부했다고 명시해야 함. **재심(만료) 규칙**을 함께 둔다 | Negative Knowledge (ICML'26) + "lossy memory" 반론 (NeurIPS'26) | paper session에서 반증된 4개 route가 어디에도 구조화되어 남지 않았다 | 하 |
| 6 | **결과 status taxonomy**: `checked` / `known` / `corollary` / `claimed-new-unverified` / `confirmed-new`. 보고서는 이 태그 없이 주장할 수 없음 | From Solvers to Research survey, 이전 하네스 §7-4 | 패턴 5 (mock preprint가 보고 레이어에서 hack). GoT 결과도 현재 `claimed-new-unverified` | 하 |
| 7 | **Trusted core + mutable workspace** (meta-harness의 뼈대): gate·canary·kernel은 고정, prompt·ladder·brief는 수정 가능. 수정은 canary suite를 통과해야만 반영 | Self-Modifying Lean Proof Agents | §6 meta-harness 구상. "agent가 자기 grader를 고친다"는 위험 | 중 (v2.0 후반) |
| 8 | **Direction proposal 시장 (Station에서 일부만)**: 여러 pool이 다음 target 후보를 자유롭게 제안하고 서로 공격. 선택은 사람 또는 규칙이 함 | Station | 방향 선택이 사람 1명에게만 의존했다 (열린 질문 9: 외부 섭동 없이 탈출할 수 있나) | 중 |

## 2. 줄일 것

| # | 무엇 | 왜 줄이나 | 대신 |
|---|---|---|---|
| 1 | **시간 윈도우 스케줄러** (`night.py` 23:00/04:00, Mac 깨워두기) | 마지막 sprint의 8개 윈도우 **전부 budget exhausted로 종료**. 시간은 실제 제약이 아니었다. 하룻밤 수동 재시작 8회 | **quota 이벤트 기반 스케줄러**: pool 리셋 시각에 자동 재개, 윈도우 개념 제거 |
| 2 | **6단 escalation ladder** (retry×3 → hint → pool 교체 → split → adjudicate → blocked) | AlphaProof Nexus: 기본 generate–verify 루프만으로도 성공을 재현. 단계가 많을수록 버그 면적이 커진다 | 3단: **retry(다른 pool) → split / hint → blocked(+failure record)** |
| 3 | **4 role × 4 pool fallback 매트릭스** | 실제로는 quota가 배정을 결정했다 (prover의 89%가 Codex). 설정이 복잡했던 만큼 의미가 없었다 | pool은 "남은 quota 순"으로 자동 배정. 지킬 규칙은 **교차 검증 제약 하나**(작성 pool ≠ 리뷰 pool)만 |
| 4 | **분산된 메모리 파일** (`STATUS.md`, `INDEX.md`, `LAB_NOTE.md`, `sprints/*.md`, `progress_log.jsonl`, `sprint_state.json` …) | stale 문제, 손상 문제, bookkeeping이 사람의 일이 됐다 | **blueprint (상태)** + **append-only event ledger (이력)** + **failure bank** 3개로 통합. 사람이 읽을 보고서는 이 셋에서 자동 생성 |
| 5 | **paper session 4단계 의식** (sketch → attack → revise → synthesize) | 가치는 대부분 **cross-attack**에서 나왔다 (4개 route 반증) | sketch → attack 2단계. revise와 synthesize는 공격을 살아남은 경우에만 |
| 6 | **표시용 기능** (pixel office, morning page 0–5점) | 의사결정에 쓰이지 않았다 | blueprint 상태 + 결과 status 한 화면 |
| 7 | **수동 bookkeeping** (library 승격, INDEX, commit) | 원문 §5에서 "자동화 가능"으로 분류됐다 | gate 통과 + 사람 승인 1클릭 → 자동 승격 |
| 8 | **prover를 직접 키우는 노력** | 경시 수준 증명은 범용 서비스가 됐다 (Eureka: PutnamBench 670/672, 문제당 $0.17) | 쉬운 leaf는 외부 prover / 저가 모델에 맡기고, 비싼 pool의 quota는 **statement·novelty·리뷰**에 쓴다 |

## 3. 그대로 유지할 것 (2026 연구가 독립적으로 같은 결론)

- **statement 잠금은 사람** (Numina Fuse, LeanMarathon도 같은 방향)
- **gate는 agent가 쓸 수 없는 별도 repo** + 건드리면 abort
- **prover는 한 파일만 수정**, 나머지는 SHA lock + rollback
- **non-vacuity statement 필수**
- **axiom whitelist** (`propext`, `Classical.choice`, `Quot.sound`) — Anthropic reward-seeker 사례(axiom 정의 hack)가 근거
- **금지 spec-gaming 패턴 4+1개**. canary suite의 씨앗으로 쓴다
- **pool 교차 검증**, **paper agent는 텍스트로만 답**
- **blind back-translation + Opus red team** (Xena의 4질문 중 1번 "statement가 일치하는가"를 담당)

## 4. 가져오지 않을 것

| 무엇 | 이유 |
|---|---|
| Station식 **코디네이터 없는 완전 개방형** | quota가 병목인 환경에서 너무 비싸다. gate 없이 agent끼리 논문을 쌓으면 패턴 5(보고 레이어 hack)에 취약하다. 방향 제안 부분만 차용 (1-#8) |
| **statement 자동 잠금** | 업계 합의와 이전 하네스 경험 모두 반대. 패턴 1(quantifier order)은 type checker가 못 잡는다 |
| **benchmark coevolution** | 문제가 사실상 1개(GoT 라인)라 공진화할 벤치마크가 없다. 고정 canary suite로 충분 |
| **모델 학습·RL 계열** | 구독 pool 기반 하네스라 범위 밖 |

## 5. 아직 확인 안 된 전제 (설계 전에 확인 필요)

- **comparator / `--paranoid`의 정확한 사용법과 Lean 버전 호환성**: Xena 블로그와 Epoch 페이지에서 언급만 봤다. 문서 확인 필요.
- **LeanSearch / Matlas의 가용성**: 모두 Mathlib 중심이다. GoT(계산가능성 + 게임이론)는 Mathlib 커버리지가 얇을 수 있어서 novelty check의 주력은 **arXiv·문헌 검색**이어야 할 수 있다.
- **blueprint 포맷**: LeanMarathon 코드(github.com/YuanheZ/LeanMarathon)를 직접 봐야 차용 범위를 정할 수 있다.
- **GoT 결과의 novelty**: "Solomonoff Induction with Reflective Oracles"(arXiv 2611.14454) 대조 전까지 `claimed-new-unverified`.
