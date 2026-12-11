# 논문 집필 계획 — "계산 가능한 grain of truth에서 오라클이 필요한 곳"

작성 2026-12-11. 근거: [PLAN.md](PLAN.md) §6.2 최종 정지조건. 핵심 5칸 판정이 모두 끝났다.
- `H1`, `H2`, `H4`, `오라클 X`는 `CLOSED`.
- `H5`는 미리 정한 반증으로 확정된 `PARTIAL`.
- Lean `--paranoid` 전수 재검사 94/94 통과(B1 무조건판 포함), replay 7개 런 일치.

## 0. 결정할 것 (사용자)

| # | 결정 | 권고 | 이유 |
|---|---|---|---|
| D1 | 새 논문인가, 프리프린트 v2인가 | **새 논문** | 프리프린트(Thm 4, `t3_finite_proof`)는 출발점이고 이번 결과는 가정 5개를 하나씩 뺀 지도라 주장이 다르다. 프리프린트는 선행 결과로 인용하고, Def 2 문구 정정만 v2로 낸다. |
| D2 | 첫 공개 경로 | **arXiv 먼저**, 투고처는 초고 후 결정 | 학회/저널 후보(학습이론, 게임이론, 형식 검증 쪽)는 분량과 형식이 달라 초고가 나온 뒤 고르는 편이 싸다. |
| D3 | 하네스(자동 증명 파이프라인)를 본문에 얼마나 쓸지 | **§Formalization의 짧은 절 + 부록** | 결과의 신뢰는 Lean 검증과 paranoid comparator에서 나온다. 하네스는 재현 방법으로 밝히되 기여로 내세우지 않는다. Batch 6 수동 수리처럼 사람이 손댄 곳은 전부 공개한다. |

## 1. 집필 진입 전 마무리 (0단계)

1. ✅ **Lean `--paranoid` 전수 재검사 통과 (2026-12-11).** 94/94 ok(기존 93 + B1 무조건판 1), [lean/paranoid_audit_2026-12-11.json](lean/paranoid_audit_2026-12-11.json).
2. ✅ **B1 무조건판 합성 완료 (2026-12-11).**
   - `Library/GrainOfTruth/Games/H5BRClosedIncompatible.lean`에 `H5BRClosedIncompatible.br_closed_incompatible : BRClosedIncompatibleStatement` 합성(`H5Abstract.abstract_impossibility` 결합).
   - `lake build Library` 6,326 jobs 에러 0, 공리 `[propext, Classical.choice, Quot.sound]`, `lake comparator --paranoid` ok(54.4s), `gate lock --library --replace` PASS.
3. **Lemma T 사람 검토 1회.**
   - Lemma T는 H5 `PARTIAL`의 근거이고 종이 증명뿐이다. 재검토 기록: [H5_LEMMA_T_REVIEW.md](H5_LEMMA_T_REVIEW.md).
   - 투고 전 필수, 집필과는 병행할 수 있다.
4. **공개 Lean 저장소 정리.**
   - 대상: `github.com/jackylee0503/computable-grain-of-truth`.
   - `lean_proj/Library` 중 논문이 인용하는 모듈을 옮긴다.
   - README에는 정리 ↔ 파일 ↔ 공리 표와 `lake build` 재현 방법을 넣는다.
   - 공개 전에 내용을 다시 읽고, 내부 경로와 개인 정보가 없는지 확인한다.

## 2. 한 문장 주장과 기여

> 고정된 풍부한 사전 아래에서 계산 가능한 에이전트가 균일 ε-최적일 수 없다는 불가능성은, 사전 쪽 가정(보편 기계, 결정론 상대, 반측도)을 빼도 살아남는다. 에이전트의 계산 능력을 임의의 튜링 오라클로 올려도 살아남는다. 그리고 정확히 하나의 성질, 에이전트의 행동 확률을 결정론적으로 추정할 수 있다는 것(Purity)에서 깨진다.

기여 4개, 모두 Lean 4와 Mathlib, 공리 3개(`propext`, `Classical.choice`, `Quot.sound`)로 검증했다.
1. **사전 쪽 가정 제거 (H1·H2·H4).**
   - 임의의 adjunction-보편 기계에서 성립한다.
   - 모든 l.s.c. 확률 상대를 포괄하는 보편 혼합에서 성립한다.
   - 측도 사전에서도, 0-보안 게임을 포함해 성립한다.
2. **계산 수준 (오라클 X).** 임의의 결정론적 오라클 `X : ℕ → Bool`에서 성립한다(상대화).
3. **추상화 (H5-A).**
   - 닫힌 함수 클래스 𝒞 하나로 1·2를 통일한다.
   - Task1b2와 Task3A는 그 따름정리다.
4. **경계 (H5-B1·A′, B2).**
   - BR-닫힘은 DetEst와 양립할 수 없다.
   - 거의 확실히 멈추는 샘플러는 계산 가능 정책으로 붕괴한다.
   - 반사 오라클이 같은 강도로 이 경계를 넘을 수 있는지는 가산 δ 집합에서만 양성이다. `∃O ∀δ∈[0,1)`는 Lemma T로 반박되며, 이 반박은 본문 결과로 싣는다.

## 3. 결과 ↔ Lean 정리 대응표

논문의 정리 번호는 초고에서 정한다. 모든 행은 `lean_proj/Library` 기준이다.

| 논문 위치(안) | 내용 | Lean 정리 | 파일 | 출처 런 |
|---|---|---|---|---|
| Thm A (기준점) | 프리프린트 Thm 4 | `t3_finite_proof` | 공개 저장소 | 이전 연구 |
| Prop 1 (H1) | adjunction-보편 ⇒ `FinitePrefixFreeUTM` | `Task1aStatement` `target` | `got-batch1/P2` | `got-batch1` |
| Thm B (H1·H2) | `ξ_lsc` 아래 확률 상대 불가능성 + 비공허·날카로움 | `universal_lsc_stochastic_impossibility`, `universal_lsc_non_vacuity_and_sharpness` | `Games/UniversalLSCImpossibility.lean` | `got-batch2` |
| Thm C (H4) | 측도 사전에서 모든 게임 불가능 | `H4MeasureImpossibility.measure_prior_impossibility` | `Games/H4MeasureImpossibility.lean` | `got-batch6` (수동 수리 1회) |
| Thm C′ (H4-b) | 얇은 측도 사전, 양수 보안가치 게임, P-독립 ε | `T2PlusStatement` `target` | `got-batch1/P1` | `got-batch1` |
| Thm D (오라클 X) | ∀X 상대화 불가능성 + 비공허 | `oracle_relativized_impossibility`, `oracle_x_non_vacuity_and_sharpness` | `Games/OracleXImpossibility.lean` | `got-batch3` (수동 조립) |
| Thm E (H5-A) | 닫힌 클래스 𝒞 추상 불가능성 | `H5Abstract.abstract_impossibility` | `Games/H5AbstractImpossibility.lean` | `got-batch5` n2 + `got-batch7` |
| Cor E.1/E.2 | Task1b2, Task3A 재유도 | `task1b2_of_abstract`, `task3a_of_abstract` | `Games/H5Corollaries.lean` | — |
| Thm F (H5-B1) | BR-닫힘 ⊥ DetEst (무조건판) | `H5BRClosedIncompatible.br_closed_incompatible` | `Games/H5BRClosedIncompatible.lean` | `got-batch5` + `got-batch7` |
| Prop G (H5-A′) | 거의 확실히 멈추는 샘플러 ⇒ `Policy.Computable` | `SamplerComputableStatement` `target` | `got-batch5/P3` | `got-batch5` |
| Thm H (B2, 종이) | Lemma T: 고정 O에서 BR-닫힘 δ는 가산 | 종이 | [H5_LEMMA_T_REVIEW.md](H5_LEMMA_T_REVIEW.md), `sessions/h5b2r2-20261210-2226/` | — |

## 4. 논문 구조 (초안)

1. **Introduction.**
   - Nachbar의 불가능성과 반사 오라클의 가능성 사이의 간극을 짚는다.
   - 질문은 "어디서 갈리는가"이고, 기여 4개와 가정 지도 그림(§2 표의 6칸)을 제시한다.
2. **Setting.**
   - 다룰 대상: 유한 반복 게임, `RewardableZeroCounterGame`, 반측도 혼합 사전, 정규화 가치, 균일 ε-최적.
   - 가정 정의: `CoversPure`, `SelfDom`, DetEst/Purity, 닫힌 클래스 𝒞.
   - 정의는 Lean 정의와 1:1로 대응시키고, 부록에 Lean 진술을 그대로 싣는다.
3. **Baseline.** 프리프린트 Thm 4를 요약하고 증명은 인용만 한다.
4. **Removing prior-side assumptions.** Thm B, Thm C/C′, Prop 1. 각 절은 "무엇을 뺐나 → 왜 살아남나 → 날카로움"의 순서로 쓴다.
5. **Agent-side: oracles and the abstract theorem.**
   - Thm D를 쓴 뒤 Thm E를 쓰고, Cor E.1/E.2로 통일을 보인다.
   - 증명 개요는 marker/replay 논증과 혼합 정책 처리(선택자 + 평균 항등식)로 구성한다. 근거는 [BATCH5_H5_PAPER_PROOF.md](BATCH5_H5_PAPER_PROOF.md)와 `got-batch7` 안내문이다.
6. **The boundary: Purity.** Thm F, Prop G, Thm H(Lemma T). 반사 오라클이 깨는 것이 정확히 Purity임을 보이고, `∀δ` 판의 한계를 보인다.
7. **Formalization.**
   - 규모, 공리 감사, `lake comparator --paranoid`, 고정 문제 잠금, replay를 다룬다.
   - 사람이 손댄 곳 두 군데를 밝힌다: Task3A 수동 조립, H4A 두 줄 수리와 그 원인.
8. **Related work.** 근거는 [literature/](literature/) 01, 07, 13, 16, 17이다. Nachbar 1997/2005, LTF 2016, Leike–Hutter 2015/2018, Wyeth 외 2025, Blackwell 1962, Kusum 2026을 다룬다.
9. **Open problems.** 0-보안 게임의 얇은 사전(H4-c), 일반 MM, H3 유효 기계, H6, 과제 1c, Target 2b, 3C, 결합 l.s.c.
- **부록:** Lean 진술 전문, 정리 ↔ 파일 표, 재현 방법, Lemma T 전체 증명.

## 5. 작성 순서

| 단계 | 산출물 | 비고 |
|---|---|---|
| W1 | §2 Setting + 부록 Lean 진술 | 정의가 먼저 굳어야 나머지 문장이 흔들리지 않는다. Lean 진술에서 역으로 쓴다. |
| W2 | §4–§6 정리 진술과 증명 개요 | 각 정리는 종이 증명 문서와 Lean 파일을 근거로 쓴다. 새 주장을 만들지 않는다. |
| W3 | §7 Formalization | 런 기록(`eval/report.md`, replay)에서 숫자를 가져온다. |
| W4 | §1 Introduction, §8 Related work | 새로움 주장은 literature 16·17에서 확인된 범위로 제한한다. |
| W5 | §9 Open problems, 초록 | — |
| W6 | 검토 1회차: 레드팀 | 하네스 레드팀 역할로 "약한 Corollary"와 과장을 찾는다. 판정 기준은 [PLAN.md](PLAN.md) §6.1. |
| W7 | 사람 검토 (Lemma T 포함) → arXiv | 공개 Lean 저장소 링크를 고정한다. |

## 6. 쓸 때 지킬 것

- **약한 Corollary 차단(§6.1).**
  - 단일 게임 축소, 빼려던 가정 되살리기, `ε(δ)` 약화, ex ante/on-path 약화로 서술하지 않는다.
  - 모든 정리의 ε는 δ와 π에 독립임을 진술에 그대로 둔다.
- **H5는 `PARTIAL`로 쓴다.** "Purity가 유일한 파단점"이라고 단정하지 않는다. "Purity를 깨면 BR-닫힘이 가능해지고, 반사 오라클은 가산 δ 집합에서 그렇게 한다. 모든 δ에서는 불가능(Lemma T)"까지만 쓴다.
- **새로움 주장 범위.** literature 16·17에서 선점 없음이 확인된 것은 R1·Lemma T·추상 정리의 정확한 가정 집합이다. 기법(Blackwell 1962 등)은 선행으로 인용한다.
- **사람의 개입은 전부 공개한다.**
  - Task3A 수동 조립.
  - H4A 결과 파일 사고(두 런의 병렬 실행 → 롤백 경합 → 깨진 초안 저장)와 두 줄 수리. 하네스는 `266cc77`에서 수정했다.

## 7. 집필 뒤 이어서 할 일 (논문 범위 밖)

[PLAN.md](PLAN.md) §5의 Batch 4(종이): 잔여 T2(0-보안/일반 MM), 과제 1c, Target 2b, 과제 3C, 프리프린트 `Def 2`/`§7` 문구 정정(v2). 결과가 나오면 Open problems 절을 갱신한다.
