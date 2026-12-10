# GoT(Computable Grain of Truth) 이전 연구 — 인계 문서

작성 2026-12-09. 2026-12-01 ~ 12-07 작업을 원본 기록에서 모았다. 원본이 이 문서보다 우선한다.
목적: 프리프린트(`GoT_expert_review.pdf`, 2026-12-07)의 결과를 출발점으로 더 큰 연구(오라클 제거 방향)를 이 하네스에서 이어가기.

## 0. 원본 위치

| 무엇 | 경로 |
|---|---|
| 연구 저장소 (Lean + 연구 기록) | `~/Desktop/RSI is REAL/GrainOfTruth/` |
| 현황 요약 (12/5까지) | `.../GrainOfTruth/research/STATUS.md` |
| 실험·기각 기록, 금지 꼼수 목록 | `.../research/LAB_NOTE.md` (§2 BANNED-01~04) |
| 타깃별 판정표 | `.../research/targets/INDEX.md`, 타깃 폴더 001~019 |
| 문헌 검토·새로움 확인 | `.../research/literature/01~12` (07 재검토, 08 타깃 브리프, 10~12 새로움) |
| 종이 증명 세션 (A/B 스케치→공격→수정→종합) | `.../research/drafts/T3/2026120{4,5}-*/` |
| 공개 Lean 저장소 | `~/Desktop/RSI is REAL/computable-grain-of-truth/` = github.com/jackylee0503/computable-grain-of-truth |
| 하네스 v1 (게이트, Opus 심사 기록) | `~/Desktop/RSI is REAL/gate/` (`state/opus_reviews/`) |
| 무인 루프 로그 | `~/Library/Application Support/GrainOfTruth-agent/` (iteration-*.log, claude-review-*.md) |
| 프리프린트 v1 (main/summary/harness) | `~/Desktop/RSI is REAL/preprint/` (12/5) |
| 전문가 검토판 (현재본) | `~/Documents/Codex/2026-12-07/referenced-chatgpt-conversation-this-is-an/outputs/GoT_expert_review.tex` |
| 대화 기록 | `~/.claude/projects/-Users-ljyai-Desktop-RSI-is-REAL/*.jsonl` |

## 1. 질문과 빈칸

큰 질문: 서로를 예측하며 최선을 다하는 에이전트들이 모두 계산 가능한 프로그램일 수 있는가.

- 측도 믿음: Nachbar 1997/2005 불가능. 단 1997 Prop 5는 근시(작은 δ) 한정, Remark 7은 인내심(큰 δ) 판을 열어 둠.
- 반사 오라클: LTF 2016 가능. Wyeth 외 2025는 극한 계산 가능(Δ⁰₂) 에이전트로 가능.
- 사전을 고를 수 있으면: Leike–Hutter TCS 2018 Thm 25가 거의 닫음. ∀사전 판은 dogmatic prior(LH COLT 2015) 때문에 거짓.
- 우리가 채운 빈칸: **사전을 먼저 고정**하고, 오라클 없이(Δ⁰₁), 모든 계산 가능 무작위 정책과 모든 δ에 공통인 ε.

## 2. 결과 사다리 (전부 Lean, sorry 0, 공리 3개)

| 단계 | 진술 | 파일 | 판정 |
|---|---|---|---|
| 001/005 | 매칭 페니·2×2, ε ∝ (1−δ) | `Games/ProgramOpponentPrior`, `Antagonistic2x2` | 게이트 PASS, Opus 미심사 |
| 010 | 정규화 사전 δ-독립 하한 (`hnorm`이 반측도 결손을 가정으로 제거) | 커밋 239f3d0 | COROLLARY, 승격 보류 |
| 011 (T4) | LH Thm 25 게임판, 설계된 정지 가젯 사전 | 커밋 b5d4dc6 | COROLLARY (새 결과 아님) |
| 014 (T3a) | 고정 P_len, 결정론 π | `Games/LengthPrior` | PASS·SUBSTANTIVE |
| 015 | 두 클래스 무작위 π | `Games/RandomizedLengthPrior` | PASS·SUBSTANTIVE |
| 017 (T3) | 모든 계산 가능 무작위 π, P_len | `Games/FullLengthPrior` | PASS·SUBSTANTIVE ×2 |
| 018 | ∀ 공리적 접두 자유 UTM + ρ 계산 가능 | `Games/PrefixFreeUTM` | PASS·COROLLARY |
| 019 (주정리) | 유한 m×n `RewardableZeroCounterGame` (RPS 포함) | `Games/FiniteGames` `t3_finite_proof` | PASS·SUBSTANTIVE |

부수(갈래 B, 정지): 002 정규화 halting 가중치는 l.s.c. 아님, 003 계산 가능 정책은 Thompson 확률 못 냄, 004 정규화 l.s.c. 가중치는 Δ⁰₂. 모두 알려졌거나 거의 알려진 것.

## 3. 증명 기법 (재사용할 부품)

- **장애물 1, 반측도 결손**: 이탈 뒤 발산하는 hell-twin이 이탈 가치를 0으로 만든다. → 고정 접두 래퍼 `q`(`prefixCompile`, `finiteMarkerCut`)가 일관 질량의 λ = 2^{−|q|} 몫을 계속 보상하는 프로그램으로 옮긴다.
- **장애물 2, 정화 손실 1/(1−δ)** (Nachbar Lemma 5): 제곱수 마커 j² 블록 재생. 블록 안 오프셋 1..j에서 혼합 감지 → 감지되면 지지 경로 보상 + 이탈 처벌, 아니면 안전 연속 가치가 낮아 래퍼 분기가 이득.
- m×n 확장: 인증 지지집합 S 위 argmax 쌍 (a*, b*), a* 외는 전부 이탈 처리. 작은 δ(≤ μ/8)는 마커 한 스텝 비교로 분리.
- 상수: τ = λμ/16, a = (μ/8)τγ/128, ε = ½·min(a, τ/2m). U와 G에만 의존.
- 재사용 보조정리: `prefixFree_finset_sum_le_one`(Kraft), `codeToBits`/`parseBits`, `exists_exact_bayes_optimal`, `Policy.Computable.exists_pure_selector`, `finite_replay_transfer`, `normalized_first_action`, `forceAt_computable`.

## 4. 경계와 열린 문제 (오라클 제거 작업의 출발점)

원문: `drafts/T3/20261205-1402/B_revised.md` §0, STATUS §2 끝.

| 문제 | 상태 | 근거 |
|---|---|---|
| MM 조건만 (`counter_zero` + v < m_br) | OPEN, 현 전략엔 반례 | 4×2 열등 행 게임에서 지지를 바꾸는 정책 |
| `counter_zero` 제거 (보수 모두 양수) | 추상 UTM: FALSE (종이), 공동 부분재귀 기계(P_len): OPEN | 반례 기계는 `(p,u) ↦ eval p u`가 공동 계산 불가 |
| 임의 양수 계산 가능 가중치, 사전별 마진 | OPEN (래퍼 비율 w_J(i) ≥ λw_i 가정 시 TRUE) | 클래스 공통 마진은 w_q 반례로 FALSE |
| 고정 지수 사전 P₀ (`Nat.pair` 이차 비용) | OPEN | `Code.comp` 지수 이차 증가 |
| 측도 믿음판 δ-독립 (T2) | 종이 전용, OPEN | Mathlib에 merging 없음 |
| 확률적 상대 커널 포함, on-path 실패, 정량 하한 | OPEN | 프리프린트 §7 |
| `prefixCompile`은 구조 공리, eval의 부분재귀성 미요구 | 한계로 명시 | Definition 2 |

프리프린트의 Open problems: (1) MM 단독 (2) (G1) 제거 (3) 측도판 δ-독립 (4) on-path/정량 (5) 일반 UTM 부호화·확률 상대 사전.

## 5. 주장 금지 목록 (새로움 판정 결과)

- 001+009+010 조립 = Nachbar 2005 Lemma 3(2) 정식화(3등급). 새 정리로 주장 금지.
- T4 = LH Thm 25 게임판. 새로움 주장 금지.
- ex ante 판은 거짓(Leike thesis Thm 5.13), ∀사전 공통 마진은 거짓(dogmatic).
- "Nachbar Remark 7 해결", "LH §8.2 해결", "AIXI 하한 문제 해결"로 쓰지 않는다.
- "Purity(또는 결정론적 추정 가능성)가 반사 오라클이 깨는 유일한 조건"·"Purity ⊥ BR-닫힘"을 새 결과로 주장 금지: Nachbar Thm 1 + Wyeth 외 2025 §8(원문 확인, [문헌 16](literature/16_H5_선점확인_2026-12-10.md)). 우리 기여는 우리 가정 체계(정확한 SelfDom·균일 ε·일반 게임)에서의 정식화와 Lean으로만 쓴다.
- 계산 가능 a.s.-정지 샘플러 ⇒ 계산 가능 확률 (H5-A′)은 folklore. 새로움 주장 금지.
- 미확인 문헌: Nachbar 2005 출판본, Remark 7 피인용 전수 추적, Hutter–Quarel–Catt 2024 교재 본문.

## 6. 하네스 v1에서 얻은 운영 교훈

- 금지 꼼수 (LAB_NOTE §2): BANNED-01 ε 뒤에 사전을 흡수 상태로 몰기, 02 유리수 보상에 정보 심기, 03 상대 무관 게임, 04 공허 가정·비계산 가중치. 새 Target마다 NonVacuityStatement를 쌍으로 요구.
- 진술 설계 제약 (literature/08 §4): uniform 최적성, 사전 먼저 고정, 정규화 단위, 무작위 정책 포함, 계산 가능성을 본질적으로 사용, NonVacuity로 결론 비자명성 증명.
- 흐름: 종이 세션(A·B 두 모델 스케치 → 교차 공격 → 수정 → 종합) → Target.lean 잠금 → Lean 스프린트 → 게이트(공리·AST·자명성) → Opus 레드팀 → 승격. 종이에서 먼저 거짓인 판을 걸러낸 게 속도의 핵심이었다.
- 실패 사례: 하네스가 `non_vacuity_witness` sorry를 세지 않아 조기 종료, 린트 머리말로 최종 게이트 실패, 80k자 초과 Attempt를 Opus가 중간 생략해 `--context` 추가, 1402 세션 A쪽 `no_pool` 실패.
- 사용자가 개입한 지점: B→A 복귀 결정, 12/3 문헌 재검토 후 T4→T3 사다리로 방향 전환, 019 뒤 갈래 A 종료 결정.

## 7. 결정 기록

- 2026-12-05: 갈래 A는 019에서 닫고 문서화로 전환.
- 2026-12-06: 하네스 v2 설계 때는 "GoT는 너무 많이 연구돼 변인통제가 안 되니 T3+를 더 파거나 새 열린 문제"로 갔다.
- 2026-12-09: GoT 프리프린트를 바탕으로 오라클 제거 등 더 큰 연구로 확장하기로 함 (이 문서의 계기).
