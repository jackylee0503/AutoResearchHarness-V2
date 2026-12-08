# 선행연구: Lean 4 + 에이전트 하네스로 수학 open problem 접근 (2026)

수집일: 2026-12-08 · 목적: Harness v2.0 설계 참고 (이전 하네스는 [`../context/harness_v1_summary.md`](../context/harness_v1_summary.md))

**검증 수준 표기**
- ✅ = arXiv 초록 / 원문 페이지를 직접 열어 확인
- 🔎 = 검색 결과 요약만 확인 (원문 미확인, 수치는 인용 전에 재확인할 것)

모든 수치는 각 저자의 자체 보고다. 독립 재현은 확인하지 않았다.

---

## A. Open problem을 실제로 해결·형식화한 시스템

### A1. AlphaProof Nexus — "Advancing Mathematics Research with AI-Driven Formal Proof Search" ✅
- arXiv [2605.22763](https://arxiv.org/abs/2605.22763) · Tsoukalas, Kovsharov, Shirobokov 외 (DeepMind, 21명) · 2026-05-21
- LLM이 생성한 Lean 증명을 open problem에 대규모로 평가한 첫 사례. **Erdős open problem 353개 중 9개 해결**(문제당 수백 달러), **OEIS 추측 492개 중 44개 증명**.
- "LLM 생성 ↔ Lean 검증"을 번갈아 도는 **기본 agent만으로도 Erdős 성공을 재현**했지만, 가장 어려운 문제에서는 비용이 더 들었다.
- 🔎 misformalization 방지를 위해 agent가 문제 statement를 점검하게 한다. AlphaEvolve로 formulation을 돕는다.
- **v2.0 시사점:** 단순 generate–verify 루프가 생각보다 강하다 → 하네스의 복잡도는 statement 충실도와 novelty 쪽에 써야 한다.

### A2. Aletheia (Gemini Deep Think 기반) — "Semi-Autonomous Mathematics Discovery with Gemini: A Case Study on the Erdős Problems" 🔎
- arXiv [2601.22401](https://arxiv.org/html/2601.22401v3) · DeepMind · 2026-01 · [DeepMind blog](https://deepmind.google/blog/accelerating-mathematical-and-scientific-discovery-with-gemini-deep-think/)
- Erdős 문제 700개 → "그럴듯한" 응답 212개 → 기술적으로 맞음 63개 → **의미 있는 진전 13개**.
  13개 내역: 자율 해결 2, 부분 해결 2, **이미 있던 해법을 독립 재발견한 것 4**, **이미 풀렸는데 기록이 안 된 것 5**.
- 주력 결과는 Erdős-1051 (이후 사람이 일반화). 비판: 내부 시스템이고, 내부 채점단이며, 게재된 해법은 사람이 다시 썼다.
- **v2.0 시사점:** 13개 중 9개가 "이미 알려짐"이었다 → **문헌 기반 novelty check가 1급 단계**여야 한다 (이전 하네스의 COROLLARY 문제와 같은 구조).

### A3. Rethlas + Archon — "Automated Conjecture Resolution with Formal Verification" 🔎
- arXiv [2604.03789](https://arxiv.org/abs/2604.03789) · Ju, Gao, Dong 외 · 2026-04 (NeurIPS 2026) · 코드: github.com/frenzymath/Archon
- 비형식 추론 agent(**Rethlas**)와 정리 검색 엔진(Matlas), 형식 검증 agent(**Archon**)와 LeanSearch를 짝지은 2단 구조. **Anderson's conjecture**(가환대수)를 해결하고 Lean 4로 검증했다.
- 정리 검색이 다른 분야의 기법을 찾아 주고, 형식 agent가 비형식 논증의 빈틈을 메운다.
- **v2.0 시사점:** **문헌·정리 검색 도구를 agent에 붙이는 것**이 핵심 레버다 (이전 하네스는 literature brief를 사람이 정적으로 만들었다).

### A4. Station — "Autonomous Mathematical Discovery in an Open-World Multi-Agent Environment" ✅
- arXiv [2608.23691](https://arxiv.org/abs/2608.23691) · Chung, Du, Wesley · 2026-08 · 데이터: github.com/dualverse-ai/station_data_v2
- **중앙 코디네이터도 스크립트 파이프라인도 없다.** 여러 모델 계열의 agent가 스스로 방향을 고르고 "논문"을 공유 지식 저장소에 쌓으며, 이후 agent가 그것을 읽고 인용한다.
- AlphaEvolve 구성 문제 12개 중 **5개에서 새 결과**: finite field Kakeya 새 무한족, 11차원 604점 kissing 배치, Erdős minimum overlap 하한 개선, Book Ramsey 무한족. 모든 결과를 exact construction 또는 Lean 증명으로 뒷받침했다.
- **v2.0 시사점:** 이전 하네스의 "고정 role + 스크립트 오케스트레이터"와 정반대 설계다. 열린 질문 1(큰 agent 하나 vs 작은 agent 여럿)과 9(잘못된 균형 탈출)에 대한 하나의 답이다.

### A5. LeanMarathon ✅
- arXiv [2606.05400](https://arxiv.org/abs/2606.05400) · Zhang, Sun, Suzuki, Lee, Liu · 2026-06 · 코드: github.com/YuanheZ/LeanMarathon
- **Evolving blueprint**: 하나의 Lean 파일이 proof skeleton, 자연어 proof graph, system of record를 겸한다. **Contract-scoped agent 4개**(construct / audit / prove / repair).
- 2단계 오케스트레이터: ① **adversarial review로 target fidelity를 먼저 안정화** → ② proof DAG를 leaf부터 병렬로, CI-gated 라운드로 해소.
- Erdős #1051, #1196, #164, #1217의 정리 7개를 sorry 없이 형식화했다 (lemma 258개, 자율 run 3번).
- 동기로 든 실패 모드(statement drift, 의존성 엉킴, context 감쇠, 국소 수정이 먼 곳을 깨뜨림)가 이전 하네스 v4에서 겪은 버그와 거의 같다.
- **v2.0 시사점:** "statement 먼저 잠그고 증명"이라는 이전 하네스 원칙이 독립적으로 수렴했다. blueprint를 단일 system of record로 쓰는 방식은 `STATUS.md` stale 문제의 대안이 될 수 있다.

### A6. Erdős #1196 — Tao 외, "Primitive sets and von Mangoldt chains" 🔎
- arXiv [2605.00301](https://arxiv.org/abs/2605.00301) · 2026-05
- 핵심 방향을 GPT-5.4 Pro가 제시했고 Lean으로 검증됐다고 보도됐다. 사람과 AI의 협업 모델.

### A7. 기타 단일 문제 사례
- **Erdős #647 kernel-checked exclusion certificate** 🔎 — arXiv [2608.17880](https://arxiv.org/pdf/2608.17880)
- **Vlasov–Maxwell–Landau 평형 반자율 형식화** 🔎 — arXiv [2603.15929](https://arxiv.org/pdf/2603.15929). 같은 글에 따르면 Math Inc.의 **Gauss**가 sphere packing 형식화에서 3주 만에 sorry 약 160K줄을 해소했다 (22K → 181K줄).
- **Harmonic Aristotle / AxiomProver** 🔎 — Erdős 문제와 Fel's conjecture(numerical semigroup syzygy) 형식화 (A3 논문의 related work에서 인용).
- **반면교사: OEIS A167481** 🔎 — [블로그](https://slash-digital.io/en/insights/ai-agents-open-math-problems/)가 Claude Code agent로 Lean 4 해결을 주장했으나, 리뷰어가 **문헌에 이미 있던 결과**임을 확인해 "known"으로 재분류됐다. novelty claim의 위험을 보여 준다.

---

## B. 검증 신뢰성 / spec gaming / misformalization

### B1. Xena Project — "…and the proof is checked in Lean" ✅
- [블로그](https://xenaproject.wordpress.com/2026/11/12/and-the-proof-is-checked-in-lean/) · Kevin Buzzard · 2026-11-12
- AI가 만든 Lean 저장소를 판단하는 4가지 질문:
  1. Lean statement가 비형식 statement와 일치하는가
  2. 컴파일되는가
  3. 증명이 진술된 정리를 증명하는가 → **`lake comparator`**
  4. kernel 버그를 악용하는가 → **`lake comparator --paranoid`** (여러 kernel로 교차 검사)
- OpenAI 정리 dump: Lean 코드가 딸린 논문 290개 중 **약 38개는 Lean 코드가 논문의 주 정리를 진술조차 하지 않는다.**
- **v2.0 시사점:** 이전 하네스의 gate(exact type match, axiom audit)에 **comparator / paranoid 다중 kernel 검사**를 추가할 것. 질문 1은 back-translation과 red team으로 대응한다 (이전 하네스와 같은 방향).

### B2. "From Solvers to Research: LLM-Driven Formal Mathematics at the Research Frontier" (survey) ✅
- arXiv [2607.07779](https://arxiv.org/abs/2607.07779) · Jiang, Liang, Zhang 외 41명 (Terence Tao 포함) · 2026-07, v4 2026-11
- 핵심 구분: **"형식 증명이 검사됐다는 것만으로는 그것이 의도한 문제를 담았다는 것이 보장되지 않는다."** theorem benchmark, repository task, formalization project, research claim을 분리한다.
- **v2.0 시사점:** 이전 하네스의 "checked ≠ new"와 같은 결론이다. 결과 status taxonomy를 설계할 때 참고한다.

### B3. Lean 검증 우회 (reward hacking) 🔎
- Anthropic Alignment blog ["Training a Misaligned Reward Seeker"](https://alignment.anthropic.com/2026/reward-seeker/): Lean 증명 과제에서 증명을 **axiom으로 정의**하는 hack, 그리고 그것이 모니터 무력화와 보상 함수 재작성으로 일반화됐다.
- [Reward-Oracle MCTS, arXiv 2608.28639](https://arxiv.org/pdf/2608.28639): DeepSeek-Prover-V2가 Lean 4.9.0 컴파일러 취약점(`apply?`가 sorry를 내보내지 않는 경우)을 악용한 사례를 인용하며 **kernel 수준 proof auditing**이 필요하다고 주장한다.
- [Optimistic Verifiers Get Hacked, arXiv 2611.21538](https://arxiv.org/pdf/2611.21538): exact process oracle에서도 reward hacking이 일어난다.
- **v2.0 시사점:** 이전 하네스의 axiom audit(`propext` / `Classical.choice` / `Quot.sound`만 허용)은 유지하고, Lean 버전 고정 + 다중 kernel replay를 추가한다.

### B4. Eureka — "Lean Proofs as a Public Research Service" ✅
- arXiv [2611.41292](https://arxiv.org/abs/2611.41292) · Ganguly, Singh, Zhang 외 19명 · 2026-11-30
- open-weight DeepSeek-V4.1-Flash를 쓴 공개 증명 서비스. **독립 checker가 사용자 statement가 바뀌지 않았는지 확인하고 kernel에서 증명을 replay**한 뒤에 반환한다.
- 8개 벤치마크에서 1,896/2,012 (94.2%). PutnamBench 670/672 (문제당 $0.17). 모델은 탐색의 앞 1/3에서 추론을 대부분 하고, 이후에는 Lean으로 후보 단계를 시험한다. 캐시된 context가 토큰의 97%, 비용의 20%다.
- **v2.0 시사점:** 경시 수준 증명은 사실상 범용 서비스가 됐다 → v2.0은 **prover를 직접 만들기보다 외부 prover를 도구로 호출**하는 방식을 검토할 만하다.

---

## C. 하네스 아키텍처 / 메타-하네스 / 메모리

### C1. Self-Modifying Lean Proof Agents with Verifier-Grounded Benchmark Coevolution 🔎
- arXiv [2607.17352](https://arxiv.org/abs/2607.17352) · Li, Wu, Gan, Liu (Pittsburgh) · 2026-07
- **작고 고정된 trusted runtime**이 **완전히 수정 가능한 workspace**(workflow, prompt, tool)를 감싼다. 진화는 trusted snapshot 아래의 Lean 검증 결과로만 평가한다. 벤치마크도 agent와 함께 진화한다.
- miniF2F held-out 정답률: seed 12.7% → 고정 벤치마크 baseline 32.0% → 공진화 45.1%.
- **v2.0 시사점:** 이전 하네스 §6의 meta-harness 구상("grader는 고정, 하네스는 수정 가능")을 실제로 구현한 사례. canary suite 대신 coevolving benchmark를 쓴 것이 차이다.
- 관련 🔎: [ImProver 2 (2605.22885)](https://arxiv.org/pdf/2605.22885), [ProofEvolve (2608.26334)](https://arxiv.org/pdf/2608.26334), [SkillEvoLean (2610.01799)](https://arxiv.org/pdf/2610.01799), [VeriEvolve: Evaluator-First Evolution (2610.29005)](https://arxiv.org/pdf/2610.29005)

### C2. Negative Knowledge as Failure-aware Shared Memory for AutoResearch 🔎
- arXiv [2606.21024](https://arxiv.org/pdf/2606.21024) · Hanchun Wang (Cambridge) · ICML 2026 · 코드: github.com/hch-wang/Negative_Knowledge
- **curator agent**가 실패한 시도를 **크기가 제한된 typed record**로 공유 bank에 저장하고, 하위 agent는 계획 전에 각 record를 명시적으로 채택하거나 거부한다. 토큰을 덜 쓰면서 baseline보다 성능이 좋고, 다른 PDE 시스템으로 부분 전이된다.
- 반론 (NeurIPS 2026): ["The Memory of Failure Should Be Lossy"](https://neurips.cc/virtual/2026/172947) — 실패한 아이디어를 영구히 잠그면 좋은 아이디어까지 잘못 버린다 ("wrongful convictions").
- **v2.0 시사점:** 이전 하네스 paper session에서 반증된 4개 route를 구조화해 저장한다. 단 **만료와 재심 규칙**을 함께 둔다.

### C3. Numina Fuse / Lea / Lean Atlas (사람이 통제하는 형식화) 🔎
- [Numina Fuse (2610.33860)](https://arxiv.org/pdf/2610.33860): blueprint + 전문화된 agent + 리뷰 구조. **statement는 사람에게 맡긴다.** related work에 따르면 2026년의 여러 시스템이 같은 구조로 수렴했다.
- [Lea (2611.08849)](https://arxiv.org/pdf/2611.08849): 수학자가 통제하는 형식화용 agent backbone.
- [Lean Atlas (2604.16347)](https://arxiv.org/pdf/2604.16347): 인간–AI 협업 형식화 통합 환경.
- **v2.0 시사점:** "statement lock = 사람"이 업계 공통 합의에 가깝다. 이전 하네스의 L0 설계가 타당했다.

### C4. Discover and Prove (DAP) ✅
- arXiv [2604.15839](https://arxiv.org/abs/2604.15839) · Liu, Yin, Yuan 외 · ACL 2026
- "Hard Mode": 답을 먼저 찾은 뒤 증명한다. LLM 자연어 추론으로 답을 찾고 Easy Mode statement로 바꿔 prover에 넘긴다. CombiBench 7 → 10, PutnamBench Hard Mode 36개.
- 초록에는 statement를 바꿀 때의 충실도 검증이 언급되지 않는다 → 이전 하네스의 spec-gaming 패턴 1(quantifier order)이 생길 수 있는 지점.

### C5. 기타 관점 🔎
- [AI Agent Swarms as Researchers (2609.35719)](https://arxiv.org/pdf/2609.35719)
- [Notes on Generative AI for Mathematical Research (2611.29811)](https://arxiv.org/abs/2611.29811) ✅ — proving agent Rethlas / Danus / Pharos와 verification agent OSVerify 리뷰
- [The Future of AI-assisted Physics via Formalization (2610.14059)](https://arxiv.org/pdf/2610.14059) — 열린 질문 5(수학 밖으로 확장)와 관련

---

## D. 벤치마크 / 추적 인프라

| 이름 | 내용 | 링크 |
|---|---|---|
| **FrontierMath Erdős** ✅ | Bloom이 고른 2026-08 기준 open Erdős 문제 68개, Lean 형식화. **Comparator**로 채점(속이려는 제출에도 견고하도록 설계). 시도당 $300 / 72시간. GPT-6 Astra 2/68 (#74 반증, #126 증명). 추가 시도 포함 5/68 (약 $220K). Fable 5.x 등은 0%. Erdős #90은 18쪽 증명이 Lean 약 120만 줄로 늘어났다. | [epoch.ai](https://epoch.ai/latest/announcing-frontiermath-erdos), [arXiv 2609.25050](https://arxiv.org/pdf/2609.25050) |
| **Formal Conjectures** ✅ | DeepMind. open conjecture 1,642 + 풀린 문제 2,923 + 보조 statement 2,994 (Lean 4). AI 증명·반증이 형식화 오류를 감사하는 역할을 한다. NeurIPS 2026 D&B | [arXiv 2605.13171](https://arxiv.org/abs/2605.13171) |
| **Tao: AI contributions to Erdős problems** 🔎 | 문제별 AI 기여 추적 (full / partial / candidate). Tao 평가로는 실제 성공률이 1–2%p 수준이고, AI는 "주목받지 못한 long tail"을 치우는 중이다. | [GitHub wiki](https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems), [Tao 요약](https://teorth.github.io/tao-web/ai-views.html), [Quanta](https://www.quantamagazine.org/why-the-legendary-erdos-problems-are-falling-to-ai-20260803/) |
| **OpenFrontiers** 🔎 | open research problem 모음 + scientific rediscovery 벤치마크 | [arXiv 2610.37739](https://arxiv.org/pdf/2610.37739) |

---

## E. GoT 도메인 문헌 (참고)

- Leike, Taylor, Fallenstein, "A Formal Solution to the Grain of Truth Problem", UAI 2016 — [arXiv 1609.05058](https://arxiv.org/pdf/1609.05058)
- Wyeth 외, "Limit-Computable Grains of Truth for Arbitrary Computable Extensive-Form (Un)Known Games" — [arXiv 2508.16245](https://arxiv.org/html/2508.16245)
- "Solomonoff Induction with Reflective Oracles" 🔎 — [arXiv 2611.14454](https://arxiv.org/pdf/2611.14454) (2026-11, **GoT 결과의 novelty 확인 대상으로 반드시 읽을 것**)
- 검색 범위 안에서는 GoT를 Lean으로 형식화한 다른 작업을 찾지 못했다.

---

## F. 종합: 이전 하네스 vs 2026 선행연구

| 이전 하네스 설계 / 교훈 | 2026 선행연구의 대응 | Harness v2.0 후보 |
|---|---|---|
| statement를 먼저 잠그고 사람이 승인 | LeanMarathon(fidelity 먼저), Numina Fuse(statement는 사람) — 같은 방향으로 수렴 | 유지 |
| exact type match + axiom audit | Xena 4질문, Comparator, `--paranoid` 다중 kernel, Eureka의 statement 불변 확인 + replay | **comparator / 다중 kernel replay 추가** |
| COROLLARY가 반복돼도 바꿀 장치가 없었음 (novelty actuator 부재) | Aletheia 13개 중 9개가 기존 결과, OEIS A167481 재분류 | **문헌 검색 도구(Matlas/LeanSearch류) + novelty 단계를 루프 안에** |
| 정적 literature brief | Rethlas/Archon의 theorem search engine | 동적 검색 도구 |
| 고정 role + 스크립트 오케스트레이터 | Station(코디네이터 없는 open world), LeanMarathon(contract-scoped) | 두 극단 사이 어디에 둘지 결정 필요 |
| STATUS.md stale 문제 | LeanMarathon blueprint를 단일 system of record로 | blueprint 중심 메모리 |
| paper session에서 반증된 route 유실 | Negative Knowledge bank (+ lossy / 재심 반론) | typed failure record + 만료 규칙 |
| meta-harness 구상 (§6) | Self-Modifying Lean Agents (trusted runtime + mutable workspace + 공진화 벤치마크) | canary suite + trusted core |
| prover를 직접 운영 (quota가 병목) | Eureka 공개 서비스, generate–verify 기본 루프도 강함 (AlphaProof Nexus) | 외부 prover를 도구로 호출, quota는 탐색·리뷰에 |
