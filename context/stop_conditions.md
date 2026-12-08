# §8 정지조건 기본값과 근거

값 파일: [`configs/stop_conditions.example.json`](../configs/stop_conditions.example.json). run 전에 사람이 최종 확정한다 (설계 §2).

**방향 (2026-12-09 결정):** v1은 상한이 너무 빨리 걸렸다. 마지막 sprint의 8개 윈도우가 전부 "budget exhausted"로 끝났고, 한 hole은 7단계 정도에서 blocked됐다. v2는 quota를 더 쓰는 쪽으로 기본값을 넉넉하게 잡는다.

v1 출처는 두 가지다.
- **v1 실전 하네스**: [`harness_v1_summary.md`](harness_v1_summary.md) §3 (`sprint.py`, `budget.py`)
- **v1 `arh` 프로토타입**: `~/autoresearch-harness/prereg/mock.json`, `conditions/*.json`

| 범위 | v2 키 | v1 값 | v2 기본값 | 근거 |
|---|---|---|---|---|
| 노드 | `max_lean_attempts` | escalation ladder: retry×3 → hint → pool 교체 → helper 분할 → adjudicate → blocked (≈7회) | **12** | 약 1.7배. v2에서는 BLOCKED되면 분할 하나만 죽고 부모가 다시 열리므로 잎 하나에 더 투자해도 손실이 작다 |
| 노드 | `max_gap_loops` (거부된 분할 수 → BLOCKED) | re-plan ≤ 2 / 윈도우 | **5** | 2.5배. 분할이 거부되면 조립 검사 에러가 실패 기록으로 남아 다음 시도에 반영된다 |
| 문제 | `max_split_depth` | 없음 (helper lemma 분할 1단) | **6** | k=5 단계 개요 기준으로 5⁶ 규모면 충분하다. 폭주 방지용 |
| 문제 | `max_nodes` | 없음 | **120** | 폭주 방지용 |
| 문제 | `max_no_progress_cycles` | 실전 "10라운드 무진전" / arh `max_cycles_without_gain` 6, `stall_rounds` 4 | **30** | v2의 "진전"은 훨씬 엄격하다(§5.6 원칙 5: 루트 또는 조립으로 닫힌 내부 노드만). 분할 → 잎 증명 → 조립까지 한 바퀴에 여러 사이클이 들어서 3배로 잡는다. 이 문제를 다룬 사이클만 센다 |
| 문제 | `max_budget_tokens` | arh `token_budget` 3,000,000 (run 전체) | **30,000,000** | 문제당 10배 |
| run | `max_total_budget_tokens` | 같은 3M | **120,000,000** | 문제 4개 × 30M |
| run | `max_wall_clock_seconds` | 4.6h 윈도우 × 8 ≈ 37h (하룻밤 + 재시작) | **259,200 (72h)** | 윈도우를 없앴으므로 한 번에 3일 |
| 호출 | `--call-timeout` | 호출당 ≤ 30분 | **3600초** | 2배. Lean agent가 큰 파일을 반복 빌드할 시간 |
| pool | `quota.stop_below_fraction` (Phase 4) | 5h quota의 20% 미만이면 pool 정지 (개인 계정 50%) | **5% / 25%** | v1 실패 원인을 그대로 반영. 라우터에서 구현 예정 |

## 측정 방법
- **토큰** = 호출마다 `input + output`. cache read는 원래 수치를 크게 부풀리지만 비용은 작아서 제외한다. reasoning은 이미 output에 포함돼 있다. CLI가 토큰을 보고하지 않으면 0으로 센다(추정 금지, §7.1). 그래서 토큰 예산은 보고하는 CLI만큼만 효과가 있다.
- **scheduler 호출**(pid `*`)은 run 예산에만 포함한다.
- **벽시계**는 `events.jsonl` 첫 이벤트부터 잰다. 재개해도 처음 시작 시각 기준이다.
- 모든 판정은 [`src/harness/stop.py`](../src/harness/stop.py)의 순수 함수라서 run 후 로그만으로 다시 계산할 수 있다.
