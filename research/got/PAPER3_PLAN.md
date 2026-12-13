# Paper 3 연구 계획 — "What Does Reflective Bayesian Play Force?" (forced mixing)

> **현행 테제 (2026-12-13 머리말 개정).** 종료조건은 [PAPER3_DIRECTIVE.md](PAPER3_DIRECTIVE.md)이다(2026-12-12 채택). 헤드라인은 forced mixing이다.
> - A1/A2: 정확 혼합 강제
> - A3: 실제 플레이 정확 동률 + 횟수 경계
> - A3SHARP: 경계 예
> - 오라클 층: 조건부
>
> 원고는 [paper3/forced_mixing_preprint.tex](paper3/forced_mixing_preprint.tex)(draft v0.1)이고, 선행연구 판정은 [paper3/PRIOR_WORK_AUDIT.md](paper3/PRIOR_WORK_AUDIT.md)에 있다. 디렉티브에 따라 **knife-edge 헤드라인은 쓰지 않는다.**
> 아래 §1 이하의 "Meta-GoT / knife-edge" 테제는 **동결 베이스라인**(옛 원고 `paper3/paper3_preprint.tex`, 배치 8–14 Lean 헤드라인 7개)의 기록으로만 남긴다.

작성: 2026-12-11 / **대규모 격상 개정: 2026-12-12** (공허성 감사 후 기둥 3 전면 교체 + 기둥 1·2 일반화/치명타 추가).
선행 문헌 검토: [literature/18](literature/18_Paper3_반사오라클_선행연구_2026-12-11.md).

출발점:
- **Paper 1** (`paper1_preprint.pdf`, 100% Lean): 고정 접두 컴파일 보편 사전 아래 최초의 균일 불가능성 (`t3_finite_proof`).
- **Paper 2** (`paper2_preprint.pdf`, 100% Lean): 가정 분해 지도 (`H1`, `H2`, `H4`, `Oracle X`, `H5-A/B1/A′`) — `DetEst_𝒞`가 공통 충분 메커니즘이며 `BRClosed`와 양립 불가.
- **Paper 3 (본 계획):** LTF(2016)·Wyeth et al.(2025)·Meulemans et al.(2025/26)이 제시한 **반사 오라클(Reflective Oracle) 해법이 Grain of Truth를 해결한 것이 아니라, 한 층 위의 Meta-GoT 문제로 떠넘겼을 뿐임**을 정식 정리와 Lean 4(`--paranoid`)로 증명한다.

---

## 0. 종료조건 교체 (2026-12-12) — 이 절이 아래 §1–§4보다 우선한다

**새 종료조건:** [PAPER3_DIRECTIVE.md](PAPER3_DIRECTIVE.md) ("What does reflective Bayesian play force?"). 구 §3·§4의 M4 정지("전편 레드팀 ACCEPT/MINOR → STOP")는 폐기. §1–§4는 기준선(baseline) 기록으로만 남긴다.

### 0.1 기준선 — Paper 3가 잠정적으로 어디서 멈췄나
- **Lean:** 7개 헤드라인 정리(batch8–14) 전부 CLOSED, `VerifyPaper3.lean` 3공리, `--paranoid` PASS. 이 결과는 **보존**하고 새 캠페인 결과와 섞지 않는다(별도 원장).
- **원고:** `paper3/paper3_preprint.{tex,pdf}` (16:43 빌드). 16:36 최종 레드팀 판정은 **MAJOR REVISION**(치명 5건). 16:43 빌드에 다섯 건 모두 반영 흔적이 있음(5.1(c) 지배 가정, Remark 4.6, 6.2 증명 개요와 Remark 6.3, 7.2 상수 3/4+θ/18 · 3/4+θ/64, Cor 7.3 liminf). 단, **재심사는 안 받았고**, `paper3/`는 아직 git에 커밋되지 않았다.
- **새 지시문 아래에서 기준선의 위상:**
  - "Knife-edge" 헤드라인은 B0+B1+대조군+양성 회복 정리 없이는 쓸 수 없다. 현재 제목·초록의 knife-edge 주장은 그 게이트를 통과하지 않았다.
  - **Thm 4.4의 약점이 구체화됨:** `randBellmanPolicy`는 2×2에서 출력 확률이 유한 격자 {λ/2, 1−λ/2}뿐이다. A1이 증명되면 ε<1/2에서 이런 정책은 **같은 오라클 안의** 전역 ε-최적 정책일 수 없다. 즉 4.4는 "외부 정책" 정리로만 남고 Remark 4.6의 "구현 가능성은 범위 밖"이 "구현 불가능"으로 바뀐다. (지시문: 배제된 선택자를 컴파일하는 데 캠페인을 쓰지 말 것.)
  - **Lean 오라클 층은 사실상 비어 있다.** `ReflectiveOracleSystemGen`(MetaGoTRegress.lean l.66)은 `covers_measure2` 등 필드가 전부 가정이다. 유일한 인스턴스(`got-batch10` NonVacuity의 `concreteSystem`)는 Oracle = 커널 목록, `IsReflective` = "모두 측도"인 장난감이라 반사성 내용이 없다. batch14의 `Gen` 판은 인스턴스가 아예 없다. 게다가 이 인터페이스에는 **질의 의미론도, 같은-O 컴파일(C_t 같은 상대를 O-프로그램으로 만드는 연산)도 없다**. A1·A3·B는 이 인터페이스로 **진술조차 안 된다.**

### 0.2 첫 산출물 4개 — 1차 진단 (작업용, 심사 전)

**(i) 0 원장.** → v0.1 작성 완료: [paper3/LEDGER_0.md](paper3/LEDGER_0.md) (WHLT v1 고정, 정의 D1–D20 전사, 객체 라벨, C_t 검증). 아래는 원래 메모. WHLT(arXiv 2508.16245) 판 고정 + §known games·§8·App C–D 정의 전사가 선행돼야 한다. Q1 첫 작업. 원장 항목: 게임/히스토리 5종(valid, positive-evidence, own-support, joint-support, a.s.) · 기계/완성/오라클 · 혼합가중치/사후 · 최적성(전역 vs 온패스, WHLT 전략이 모든 positive-evidence 히스토리에서 전역 최적인지) · 각 객체 라벨(external / under O / under O′ / completion-only) · 각 정리가 limit-computable O · computable weight · effective discount tail 중 무엇을 쓰는지.

**(ii) A1의 최소 결손 보조정리** — "유한 깊이 결정론 상한 붕괴(Deterministic-cap collapse)":
> 측도 사전 P, 히스토리 s에서 조건부 지배 상수 w_s>0, 상대 커널 ν가 s 아래 깊이 N까지 결정론이며 행 단계 보수를 c<1로 묶음, ε<1−c, δ^L ≤ (1−c−ε)/4.
> 그러면 π가 P 아래 전역 ε-최적일 수 없다. N은 Thm 5.1(b)와 같은 꼴 (⌊log(1/w_s)/((1−c−ε)/(8·2^L))⌋+1)·L 이며 상수는 새로 감사.

5.1(b)의 `stageCap`을 임의 결정론 상한 c로, 전역 지배를 s-조건부 지배로, 무한 생략을 "마지막 검사 블록 끝까지의 생략"으로 바꾼 판이다. 이 보조정리와 A1 사이에는 두 다리가 더 필요하다. (a) **같은-O 컴파일 보조정리**: C_t, 그리고 s의 상대 수를 하드코딩한 C_t^s가 O-프로그램이고, 그 완성이 의도한 커널과 같다. (b) w_s ≥ w(C_t^s) > 0. (a)는 (i) 없이는 진술 불가하다. 그래서 **A1은 Q1에 막혀 있고, 수학적 핵심 결손은 위 상한 붕괴 보조정리**다(현 Lean 라이브러리의 5.1(b) 증명을 재사용할 수 있어 Lean 단독 배치로 분리 가능).

**(iii) A3 적대적 테스트.** 지시문의 연쇄를 손으로 재유도:
- 비동률에서 이탈 가치 ≥ (1−δ)(1−d) + δ/2. 사전 아래 균일 행은 어떤 열 예측에도 정확히 1/2를 받는다. 실행 가치 ≤ 1/2 + D. 따라서 ((1−δ)/2−ε)·1[non-tie] ≤ (1−δ)d + D. ✓
- 시뮬레이션 재귀: |ΔV(h)| ≤ d + δ·E|ΔV(next)| ⇒ D ≤ E[Σ δ^j d_{n+j} | H_n] (계수 1, 정규화 가치 기준). ✓
- 코시–슈바르츠: D_n² ≤ (1−δ)^{-1} Σ δ^j E[d²_{n+j}|H_n] ⇒ E Σ D² ≤ ln(1/w)/(2(1−δ)²). ✓
- 비동률 횟수: g=(1−δ)/2−ε 로 두면 **E[#non-tie] ≤ ln(1/w)·((1−δ)² + (1−δ)^{-2}) / g²**. 따라서 거의 확실히 유한. 연쇄 자체는 성립한다.
- **깨지는 지점 → 해소 (2026-12-12, LEDGER_0 §5):** 처음에는 미완성 샘플러를 질의하면 동률이 구간으로 넓어진다고 지적했다. 하지만 WHLT v1 Def 7(step RO)은 임계를 완성값 q와 비교하고, Def 14의 T_π는 proper라서 q = π(1|h)가 된다(변환 C3). 따라서 동률은 정확히 한 점이다. 계약에 "C는 λ^O_{T_π} = π인 proper 기계를 질의"를 명시하면 해소된다. LTF16 일반 정의에서도 proper 기계라면 마찬가지다.
- 그 밖의 점검: ε=0일 때 C의 혼합이 공정으로 수렴하는지. 동률에서 두 행동 모두 온패스이므로 D→0이 연속 가치 차이를 지운다. 그러면 즉시 무차별 조건이 q→1/2를 강제한다(L² 의미, 증명 필요). KL 연쇄는 ξ가 **완성 측도**일 때만 ln(1/w)로 닫힌다.

**(iv) B0 동결 계약 초안** (WHLT 전사 후 확정):
- 게임 2×2 MP, 행 보수 1[a=b], δ=1/2 (계산가능 유리수 고정).
- 프로그램 열거: 고정 접두-자유 열거, 가중치 w_T = 2^{−ℓ(T)}.
- 템플릿 A₁, A₂: WHLT의 정확 Bayes 응답, 동률은 오라클 질의 무작위화. 정확한 정의는 WHLT에서 그대로 전사한다.
- d(O,O′) = Σ_j 2^{−j}|O(Q_j)−O′(Q_j)|, Q_j는 (기계, 유리 임계값) 타입 질의의 고정 효과적 열거. [0,1]^ℕ 곱위상을 거리화하므로 점별 위상이다(증명은 한 줄이지만 기록할 것).
- 완성 커널 거리: 유한 히스토리마다 TV를 별도 기록하고, 균일 주장은 하지 않는다.
- (O,O)에서의 양성 정리: WHLT의 Bayes 최적 플레이어 수렴 정리(레드팀이 지목한 Thm 21 계열, a.s. 히스토리 분포 보장). 수렴 양식을 원문대로 고정한다.
- 대조군은 (O,O)와 (O_n,O_n).
- B1 착수 전 **비고립성(non-isolation) 증명**이 먼저다.

### 0.3 이걸 하려면 필요한 것
1. **Lean 반사 오라클 의미론 층 (가장 큰 비용).** 질의 의미론(구간 무작위화 포함), 완성, 같은-O 폐포 연산(임계 컴파일, 접두 하드코딩), 보편 사전 지배가 필요하다. RO **존재성**(Kakutani/Schauder형 고정점)은 Mathlib에 없을 공산이 크다. 현실적인 경로는 지시문이 허용한 **조건부 형식화**다. 존재를 외부 정리로 명시하고 남은 다리를 기록하며, 장난감이 아닌 인스턴스로 비공허성을 확인한다. 가산 Prog + 양수 가중치 + 자기 최적정책의 임계 컴파일 폐포를 동시에 만족하는 인스턴스는 사실상 진짜 반사 고정점을 요구한다. "nonempty instance" 게이트의 최대 위험.
2. **WHLT 원문 판 고정 + 정의 전사** (Q1). 웹 fetch 후 `literature/`에 저장.
3. **하네스 병렬화.** 큐 4개를 돌리려면 `lean_proj`가 런마다 클론이어야 한다(공유 시 교차 롤백 사고 전례). 노드 상태 패킷(statement hash, deps, quantifiers, 결과, 미해결 단계, 비용, next falsifier)과 "3실패 동결 / 2사이클 무진척 OPEN" 규칙을 스케줄러에 넣어야 한다.
4. **종이 작업 비중 증가.** 기존 배치는 스펙을 촘촘히 짜서 원샷 10분짜리였다. A1·A3는 종이 증명이 이미 윤곽이 있어 배치화가 쉽다. B1/B2는 참·거짓이 미정인 연구 문제라 반례 탐색과 종이 세션이 먼저다.
5. **선행연구 감사.** 정확 범위·동률 강제·대각화·purification·합리적 플레이 예측. Nachbar 97/05, FY01, FTC15, LTF16, WHLT §8과 그 후속 판·인용.

### 0.4 권장 순서
Q1: WHLT 전사 → 0 원장 → 오라클 의미론 Lean 인터페이스와 비공허 인스턴스 설계.
동시에 Q2: 상한 붕괴 보조정리. Q1 독립이라 바로 배치 가능.
동시에 Q3: A3 종이 증명 정리. 완성 샘플러 질의를 명시한 판.
Q4: B0 확정 후 비고립성부터 시작.
**최소 정지선:** 0 + A1 + A3 + (A2 또는 A4) + 선행연구 감사 + 경계 예. 이때 논문 제목·헤드라인은 forced mixing이고 knife-edge는 뺀다.

### 0.5 진행 원장 (자동 진행, 2026-12-12)
| 노드 | 큐 | 상태 | 산출물 | 다음 반증 시도 |
|---|---|---|---|---|
| 0 원장 | Q1 | **v0.3** (레드팀 1차 → v0.2, 교대 2차 REVISE 8건 → v0.3: 정리별 가정 원장 §9, ReflectiveBridge 정본 추적 §10, C2 증명, 단일 성분 ζ 요구) | [paper3/LEDGER_0.md](paper3/LEDGER_0.md) | 3차 확인(선택); Lean docstring 정정은 다음 패키징 때 |
| B0 계약 | Q4 | v0.1 동결 후보 | [paper3/B0_CONTRACT.md](paper3/B0_CONTRACT.md) — L1–L3 완료, **L4(Thm21→후회0)·L5(비고립성) OPEN** | L5: 비정지 T*의 교차점 교란이 저인덱스 좌표를 보존하는지 |
| A1 DETCAP | Q2 | **CLOSED (Lean)** — `got-batch16` SOLVED 원샷(6.8분, Lean 1회), replay 일치, gate PASS(paranoid·NonVacuity·3공리), `Library/got-batch16/DETCAP/root.lean` 승격 | [A1_DETCAP_SPEC.md](A1_DETCAP_SPEC.md) v0.3 | 남은 일: s=[] 회귀 따름정리(1b 재유도), `Games/` 모듈화와 VerifyPaper3 등록, 독립 진술 감사 |
| A1 FORCE | Q2 | **CLOSED (Lean)** — `got-batch21` SOLVED 원샷(2.6분, 85줄, 제미나이 없는 풀), 축자 일치, replay 일치, gate PASS, 3공리, `Games/ForcedMixing.lean` (`forced_mixing`) VerifyPaper3 등록. 선택 과제: 지배가 경계에서 걸리는 2성분 NonVacuity | [A1_FORCE_SPEC.md](A1_FORCE_SPEC.md) | DETCAP 귀류로 정확 동률 p(h)=t 강제 |
| A2 TARGET | Q2 | **CLOSED (Lean)** — `got-batch22` SOLVED 원샷(2.6분, 75줄, 제미나이 없는 풀), 축자 일치, replay 일치, gate PASS, 3공리, `Games/MovingTarget.lean` (`moving_target`). A1FORCE는 정확한 따름정리(리뷰어 컴파일 확인) | — | 이동 목표 t(h) ∈ [ε+κ,1−ε−κ] 정확 일치 |
| ORACLE OLINST | Q1 | **CLOSED (Lean)** — `got-batch23` SOLVED 원샷(3.0분, 113줄), 축자 일치, replay 일치, gate PASS, 3공리, `Games/OracleLayer.lean` (`semantic_interface_consistent`) | `runs/got-batch23/problems/OLINST/` | `ThresholdSemantics π` 구조체 + ∀π 인스턴스 존재. **"semantic interface consistency"로만 표기** (오라클 층 인스턴스 아님) |
| ORACLE OLCOND | Q1 | **CLOSED (Lean, 조건부)** — `got-batch24` SOLVED 원샷(4.3분, 167줄), 축자 일치, replay 일치, gate PASS, 3공리, `Games/OracleConditional.lean` (`oracle_conditional` + 따름정리 `conditional_headlines`: ReflectiveBridge δ ⇒ ∃ π S, A1 ∧ A3). 비공허 인스턴스: **CONDITIONAL on ReflectiveBridge (Lean 미확립)** | — | 의미층 + 전역 최적(인용 가정) ⇒ A1·A3 조건부. 헤드라인은 "WHLT Thm 11/43 + 18 + 20 + C3 + LEDGER §5 컴파일 조건부" |
| A3 SHARP (경계 예) | Q3 | **CLOSED (Lean)** — `got-batch25` SOLVED 원샷(6.4분, 310줄), 축자 일치, replay 일치, gate PASS, 3공리, `Games/ActualPlaySharp.lean` (`actual_play_sharp`). ε > (1−δ)/2면 정확한 사전(w=1)에서도 전역 ε-최적 + 비동률 기대 횟수 무계; 반대편은 NonVacuity(A3). ε = (1−δ)/2 정확히는 열림 | — | 최소 종료선 "경계 예" 충족 |
| A3 KLMERGE | Q3 | **CLOSED (Lean)** — `got-batch17` SOLVED 원샷(7.3분, Lean 1회, 320줄; 이진 Pinsker를 이분법 논증으로 자체 증명), replay 일치, gate PASS(paranoid·NonVacuity·3공리), `Library/got-batch17/KLMERGE/root.lean` 승격 | [A3_KLMERGE_SPEC.md](A3_KLMERGE_SPEC.md) v0.2 | 다음: A3 본정리(L2+L4+L5+(a)) 배치 |
| A3 LOCAL | Q3 | **CLOSED (Lean)** — `got-batch18` SOLVED 원샷(7.3분, Lean 1회, 302줄), 진술 축자 일치, replay 일치, gate PASS, 3공리, `Library/got-batch18/A3LOCAL/root.lean` 승격 | [A3_LOCAL_SPEC.md](A3_LOCAL_SPEC.md) | L4 시뮬레이션 재귀 + L2 단계 부등식; 다음: A3COUNT(got-batch19) |
| A3 COUNT | Q3 | **CLOSED (Lean)** — `got-batch19` SOLVED 원샷(5.6분, 238줄), 진술 축자 일치, replay 일치, gate PASS, 3공리, `Library/got-batch19/A3COUNT/root.lean` 승격 | [A3_COUNT_SPEC.md](A3_COUNT_SPEC.md) | L5 추상 계수 보조정리; 다음: A3 조립(승격 모듈 네임스페이스 정리 선행) |
| A3 TIE (조립) | Q3 | **CLOSED (Lean)** — `got-batch20` SOLVED 원샷(5.3분, 105줄), 축자 일치, replay 일치, gate PASS, 3공리, `Games/ActualPlayTie.lean` (`actual_play_tie`) VerifyPaper3 등록 | [A3_TIE_SPEC.md](A3_TIE_SPEC.md) | 4개 결과를 Games/ 네임스페이스 모듈로 패키징·VerifyPaper3 등록 완료(3공리) |
| A3 ACTUALTIE | Q3 | **A3 본정리 Lean CLOSED** (KLMERGE+LOCAL+COUNT+TIE, 오라클 층은 가정) — 남음: (c) ε=0 공정성 귀결, 원고 반영, 오라클 다리 | [A3_ACTUALPLAY_SPEC.md](A3_ACTUALPLAY_SPEC.md) — (a)(b) 종이 완료, (c) 계수 감사 필요 | Lean: 이진 Pinsker 필요(Mathlib 부재) |
| 선행연구 감사 | Q4 | **CLOSED v1** (2026-12-13) — A1·A2 NEW, A3 질적=KL93/LTF16 병합의 **따름정리**, A3 계수 경계=강화, A3SHARP NEW(초등적), OLCOND=조건부 따름정리 | [paper3/PRIOR_WORK_AUDIT.md](paper3/PRIOR_WORK_AUDIT.md) | Nachbar97·Jordan93 전문 대조, 정량 경계 선점(Sandroni98·KL93b) 재검색 |
| Lean 오라클 층 | Q1 | 설계 대기 | LEDGER §7 — Mathlib에 Kakutani 없음 → 조건부 형식화 권장 | 비자명 인스턴스는 진짜 고정점을 요구 |

---

## 1. [베이스라인 기록] 옛 핵심 테제 & 논문 포지셔닝 (knife-edge판 — 현행 아님)

> **존재성 ≠ 학습/설명 (Existence ≠ Learnability / Robustness).**
> 반사 오라클(RO) 해법은 Grain of Truth가 성립하는 고정점이 *존재함*을 보일 뿐, 그 점은 **결함(측도 미완성)·근사($\eta > 0$)·오라클 불일치($O_1 \ne O_2$)·비가산 할인율** 아래서 전혀 안정적이지 않은 **칼날 위(knife-edge)** 점이다. 따라서 "에이전트들이 서로를 학습한다"는 Grain of Truth 원래 문제의식에 대한 해답으로는 구조적으로 취약하며, 문제를 한 층 위의 **Meta-GoT(비계산적 공유 오라클 및 완성 규칙 사전 합의)** 문제로 밀어 올릴 뿐이다.

### 1.1 필수 섹션: "The Strongest Case for Reflective Oracles" (RO 해법을 위한 가장 강한 옹호)
심사위원(Reviewer 2)의 "편향된 공격 논문" 비판을 원천 차단하고 학술적 균형을 확보하기 위해, Paper 3 본문에 **반사 오라클 해법을 위한 가장 강한 옹호(Steelman) 전용 섹션**을 반드시 포함한다:
- 순수 수학적 **존재성 정리**로서 LTF(2016)·Wyeth et al.(2025)의 정당성과 이론적 아름다움 인정.
- $\Delta^0_2$ 극한 계산가능성(Shoenfield limit lemma)이 오프라인 정적 근사 관점에서 갖는 의의 인정.
- 공유 오라클·측도 완성·가산 할인율·정확 동률($\eta = 0$) 하에서 Thompson sampling이 $\varepsilon$-Nash를 달성하는 범위와 한계를 공정하게 정리.
- 그 위에서 본 논문의 반박을 **"RO 존재성의 부정이 아니라, 그 고정점의 knife-edge 불안정성 해부"**로 정확히 위치시킨다.

### 1.2 Paper 4 예고 (Future Work — RO 없이 살아남는 것)
- Paper 4는 RO 변호가 아니라, **"무엇이 살아남는가(What Survives?)" 경계 정리 및 RO 없이 가는 대안(유계 합리성·제한된 가설 클래스·구조적 대안)**을 다룬다. ("잘못된 방법"에 대한 가장 강력한 반박은 "그럼 맞는 방법/경계는 무엇인가"를 제시하는 것.)

---

## 2. 3대 기둥 & 현재 상태 (기존 완료 골격 + 신규 1-런 배치)

### 2.1 이미 완료된 검증 골격 (`CLOSED`, `--paranoid` PASS — 유지)

| 배치 | 기둥 | Lean 파일 | 핵심 내용 | 상태 |
|---|---|---|---|---|
| `got-batch8` | 기둥 2A | `OffSupportDiscountCounterexample.lean` | 6×10 게임 + 결함 반측도 사전 → 단일 정책이 비가산 구간 $[15/16, 1)$ 전체에서 `ExactlyOptimal` | **CLOSED** |
| `got-batch9` | 기둥 2B (2×2 베이스) | `MatchingPenniesDiscountCountability.lean` | 2×2 매칭 페니 + 측도 사전 → `OptimalDiscounts` 가산 (`pure_of_unbalanced` 해석성) | **CLOSED** |
| `got-batch10` | 기둥 1 (정량 코어) | `OracleMismatchImpossibility.lean` | 임의 측도 사전·정책에 대한 $\delta$-무관 $\varepsilon < 1/2$ 정량 GoT 붕괴(명시적 라운드 상계 $C(L,w,\varepsilon)$) + `O₁ ≠ O₂` 따름정리 | **CLOSED** |

*(구 `PILLAR3_APPROX_ORACLE_SPEC.md`의 `zeroKernel` 가중치 $1-\varepsilon$ 및 `p = 1/2` 대각화 스펙은 내용적 공허성 판정으로 **2026-12-12 취소(CANCELLED)**.)*

### 2.2 신규 1-런(single-run) 배치 로드맵

각 배치는 **Lean 400–700줄 내외, 무인 하네스 1런 완결 크기**로 절단한다.

| 배치 | 기둥 / 타깃 | 핵심 정리 (반사오라클 진영 급소) | 상태 |
|---|---|---|---|
| **`got-batch11`** | **기둥 3 (`APPROXBOUNDARY`)** | **근사 예측의 정확한 경계 ($\eta = o(1-\delta)$):** (Part 1 — Steelman 상한) 임의의 유한 $m \times n$ 게임에서 일관 히스토리 위 $\eta$-정확 사전 + $\varepsilon$-베이즈 최적 $\implies$ $(\varepsilon + \frac{2\eta}{1-\delta})$-Nash. (Part 2 — $\theta$-family 재발 붕괴) 2×2 매칭 페니 + 풀서포트 측도 사전 + 전역 $\theta(1-\delta)$-정확 + 정확 최적($\varepsilon=0$)에서도 리셋 분기를 통해 임의로 늦은 온패스 히스토리($\forall T$)에서 실제 후회 $> \theta/40$ 재발. (Part 3) 최악 경우 비가환 극한. | **CLOSED!** (원샷 `SOLVED`, `ApproxBoundary.lean` 승격 & `gate lock --library` PASS!) |
| **`got-batch12`** | **기둥 1 확장 (`RATIONALMETAGOT`)** | **(Part 1)** 두 독립 측도 사전 $(P_1, P_2)$ + 공통 할인율 $\delta$ + $\varepsilon_1+\varepsilon_2 < (1-\delta)/2$에서, Player 2가 순수 온패스 $\varepsilon_2$-최적이면 **상호 GoT 원천 불가** (랜덤 타이브레이킹 필수성 정리, KL93/Nachbar의 비대칭 정량 Lean 정식화). **(Part 2)** `ReflectiveOracleSystem`(공유 $O_1=O_2$ 포함)에서 모든 순수 $\varepsilon_2$-최적 $\pi_2$ 전칭 배제. | **CLOSED!** (원샷 `SOLVED`, `RationalMetaGoT.lean` 승격 & `gate lock --library` PASS!) |
| **`got-batch13`** | **M2 일반화 (`ZEROSUMGEN`)** | **일반 유한 `RewardableZeroCounterGame m n` 확장:** 2×2 매칭 페니 고정을 풀고, 순수-혼합 쌍대성 갭 $\Delta_G := \overline{v} - v^* > 0$를 갖는 모든 `RewardableZeroCounterGame m n`($k \times k$ 매칭 페니, 3×3 가위바위보 등)으로 기둥 1(정량 $\delta$-무관 GoT 붕괴 + 명시적 라운드 상계 $m^L$ + 온패스 붕괴)과 기둥 1 확장(순수 `π₂` 상호 GoT 불가)을 동시 일반화. | **CLOSED!** (원샷 `SOLVED`, `ZeroSumGen.lean` 승격 & `VerifyPaper3.lean` 3공리 PASS!) |
| **`got-batch14`** | **헤드라인 일반화 (`METAGOTREGRESS`)** | **순수성 가정 제거 + 가산 메타-사전 1-스텝 탈출 + $\delta$-무관 후회:** 임의의 유한 제로섬 `RewardableZeroCounterGame m n`에서 (Part 1) 풀서포트 확률 `π₂`라도 균일 착취 여백 `NonMinimaxMargin` $\beta > 0$이면 $\varepsilon_1+\varepsilon_2 < (1-\delta)\beta$에서 상호 GoT 불가(Knife-Edge Minimax 강제); (Part 2) 모든 공동 온패스 히스토리에서 $\delta$-무관 실제 후회 합 $\ge \beta$; (Part 3) 임의의 가산 반사 오라클 메타-사전 $\Xi = \sum_k w_k \xi^{O_k}$에 대해 `π₁`을 덮는 모든 `O*`의 풀서포트 $\lambda$-교란 Bellman 정책 `randBellmanPolicy`가 전역 $\varepsilon_2$-최적이면서 $\Xi$ 전체를 탈출하고 $\delta$-무관 후회 합 $\ge \Delta_G - \lambda$를 유발. (`NonVacuity`: 3×3 RPS `β=0` 공유 오라클 양성 대조군 포함.) | **CLOSED!** (원샷 `SOLVED`, 6/6 `--paranoid` PASS, `MetaGoTRegress.lean` 승격 & `VerifyPaper3.lean` 7/7 3공리 PASS!) |
| **`got-batch15`** | **M4 Paper 3 집필 & 최종 심사** | `research/got/paper3/paper3_preprint.tex` (`amsart`, Steelman 섹션 포함) 집필 및 PDF 컴파일 + 최종 적대적 전편 레드팀. | **FROZEN as baseline (2026-12-12)** — 레드팀 MAJOR REVISION, 수정본 미재심. 종료조건은 §0 / `PAPER3_DIRECTIVE.md`로 이관 |

---

## 3. 완료 정지조건 & 공허성 원천 차단 규칙 (Opus High 레드팀 게이트)

Paper 2 `PLAN.md §6`의 모든 거부 규칙(단일 자명 인스턴스 축소 금지, 공허 가정 금지, `NonVacuity.lean` `sorry` 0 필수, End-to-End 합성 정리 필수, `--paranoid` `VIOLATION=0`, `harness replay` 100% 일치)을 계승하며, **Paper 3 전용 공허성 차단 규칙 + Opus High 레드팀 정지조건**을 강제한다.

### 3.1 배치별 필수 게이트 (하나라도 미통과 시 Lean 잠금 및 하네스 실행 금지)

모든 신규 배치(`got-batch11` ~ `got-batch14`)는 아래 4단계 게이트를 순서대로 통과해야 `CLOSED`로 판정한다.

1. **게이트 1 — 종이 증명 완성:** 스펙 파일에 정확한 정의·정리·보조정리·증명 스케치 + `NonVacuity` 인스턴스를 명시.
2. **게이트 2 — Opus High 적대적 레드팀 (`PASS` 필수):**
   - 레드팀 프롬프트에 다음 5대 공격 체크리스트를 강제한다:
     1. **논리적 공허성:** 가정이 모순(`False → ...`)이거나 대상 집합이 항상 공집합(`OptimalDiscounts = ∅` 등)이 아닌가?
     2. **내용적 자명성:** 가중치 $1-\varepsilon$ 트릭, `p = 1/2` 학부 대각화, 공리에서 결론이 5줄 만에 나오는 빈 래퍼가 아닌가?
     3. **Paper 2 재포장 여부:** 계산가능성 장벽(`H5SamplerCollapse` / `OracleX`)의 단순 따름정리를 반사 오라클 정리로 과대포장하지 않았는가?
     4. **반사오라클 진영 반박 시뮬레이션:** Leike / Wyeth / Hutter 입장에서 *"우린 `π₂`가 합리적일 때만 말했어" / "우린 `ε`-최적 써" / "우린 측도 완성 써"* 같은 반박으로 뚫리지 않는가?
     5. **일반화 & 날카로움:** 인위적 상수/2×2 특수사례에 갇히지 않고 갭 $\Delta_G$, 경계값(tightness)이 정확한가?
   - **정지조건:** Opus High 레드팀이 **`KILL` 또는 `HOLLOW`** 판정을 내리면 즉시 해당 스펙을 폐기·재설계한다. **`PASS` (또는 지적사항 전부 반영 후 재심 `PASS`)** 없이 절대 `gate lock` / 무인 하네스를 돌리지 않는다.
3. **게이트 3 — Lean 4 `--paranoid` 검증:** `lake comparator --paranoid` `VIOLATION=0`, `sorry` 0, 표준 3공리(`propext`, `Classical.choice`, `Quot.sound`)만 사용, `NonVacuity` 정리 포함.
4. **게이트 4 — 재현성 검증:** `harness replay` 100% 일치 + Library 승격 + `VerifyPaper3.lean` 등록.

### 3.2 Paper 3 전용 거부 규칙 (자동 기각 사유)

1. **기둥 1 확장 (`got-batch12`):** `π₂`가 `O₂` 아래의 온패스 베이즈 최적 정책임을 가정/검증하지 않고 적대적 함수만 넣으면 기각. `ReflectiveOracleSystem` 구조체는 `got-batch10` 재현성 보존을 위해 변경 금지(`completion_isMeasure`·`universalPrior_weight_pos`만 사용함을 정직하게 명시).
2. **M2 일반화 (`got-batch13`):** 3×3 가위바위보(RPS) 게임 수준 + 에이전트 수준 가설 필요성 + 1b 날카로움 증인이 `NonVacuity.lean`에 `sorry` 0으로 포함되어야 함.
3. **기둥 3 (`got-batch11`, CLOSED):** 계산가능성 가정(`Computable` / `Partrec`)에 의존해 Paper 2의 따름정리가 되면 즉시 기각 — 반드시 비계산적 $\eta$-정확 사전의 시뮬레이션 상한(Part 1) + $\theta$-family 재발 하한(Part 2)이어야 함.

---

## 4. Paper 3 작성까지의 마일스톤 & 최종 정지조건

| 마일스톤 | 완료 조건 | 게이트 |
|---|---|---|
| **M1: 3기둥 비공허 골격 + 합리적 불일치 완성** | `got-batch8, 9, 10` (기완료) + **`got-batch11` (`APPROXBOUNDARY`)** + **`got-batch12` (`RATIONALMETAGOT`)** 모두 `CLOSED` (**완료!**) | 각 배치 Opus High 레드팀 `PASS` + `--paranoid` `VIOLATION=0` |
| **M2: 일반 유한 `RewardableZeroCounterGame m n` 통합** | **`got-batch13` (`ZEROSUMGEN`)** (일반 $m \times n$ 정량 $\Delta_G$ GoT 붕괴 + 순수 `π₂` 상호 GoT 불가 + 3×3 RPS `NonVacuity`) `CLOSED` | Opus High 레드팀 `PASS` + `--paranoid` `VIOLATION=0` |
| **M3: 클린 클론 전체 검증** | `Paper3Master.lean` + `VerifyPaper3.lean` 클린 클론 빌드 성공, 3공리 확인, `harness replay` 100% 일치 | 자동 검증 스크립트 `PASS` |
| **M4: Paper 3 프리프린트 완성** | `research/got/paper3/paper3_preprint.tex` (`amsart`, Steelman 섹션 포함) 집필 및 PDF 컴파일 완료 + **최종 Opus High 전편 적대적 심사(JMLR/NeurIPS/Econometrica 기준)** `ACCEPT/MINOR` 통과 | Opus High 전편 레드팀 `PASS` → **Paper 3 프로젝트 종료(STOP)** |

### 조기 정지(Early-Stop) 안전장치
- M1(`got-batch11` + `got-batch12`) 완료 시점에서 이미 반사오라클 진영에 치명적인 3기둥 논문으로 독립 성립하므로, M2(`got-batch13`) 중 일부가 기술적 난관으로 지연되면 2×2 완료본 + 일반화 결과를 구분해 M3/M4로 즉시 진입할 수 있다. (단, **M1 미완료 상태에서는 절대 집필 진입 금지.**)
