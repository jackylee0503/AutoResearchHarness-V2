# 06. Nachbar 출판본 탐색 및 CS 조건 검증 — 작업 로그

- 시작: 2026-11-30 20:40 CET
- 요청: Nachbar (1997, 2005) 출판본을 찾아 CS 조건을 확인한다. 멀티에이전트로 진행하고, 로깅과 기록을 정확히 하며, 시작 전에 계획을 기록한다.
- 이 파일은 **메인 로그**다. 각 에이전트의 원시 로그(시도한 URL, 응답, 발췌)는 [logs/](logs/) 아래 개별 파일에 쌓인다.

---

## 1. 시작 전 상태 (사전 기록)

### 1.1 지금까지 확인된 것 (출처는 working paper뿐)

| 항목 | WP 출처 | WP 내용 | 확인 수준 |
|---|---|---|---|
| CS 정의 | 2005 WP (ISER DP 597, 2003-09) Def. 6 | (1) ∃ξ∈(0,1) ∀σᵢ∈Σ̂ᵢ ∃ 순수 sᵢ∈Σ̂ᵢ: sᵢ(h)=aᵢ ⇒ σᵢ(h)(aᵢ)>ξ. (2) "Consider any pure strategy s₁ ∈ **S₁**(? 추출 텍스트)" ∀γ₁₂ ∃ 순수 s₂∈Σ̂₂: (s₁,s₂) 경로 위 밀도 1 시점에서 s₂(h)=γ₁₂(s₁(h)) | [WP확인] — **s₁의 정의역이 S₁인지 Σ̂₁인지 PDF 추출로는 불확실** |
| Lemma 2 (WP) | 2005 WP | "weakly cautious + symmetric ⇒ CS". 증명 문장: "for any γ₁₂ and any pure strategy s₁ ∈ **Σ̂₁**, there is a pure strategy s₂ ∈ Σ̂₂ …" | [WP확인] — 증명이 s₁∈Σ̂₁로 쓰므로, **CS(2)의 정의역도 Σ̂₁일 가능성이 높음**(추정) |
| Example 1 (WP) | 2005 WP | 복잡도 상한으로 정의한 Σ̂ᵢ(k기 메모리, 오토마타, **"Turing machines, possibly with access to randomization devices"**)는 weakly cautious이고 symmetric이므로 CS를 만족한다. | [WP확인] — **Nachbar 본인이 계산 가능 클래스가 CS를 만족한다고 명시** |
| Theorem 1 (WP) | 2005 WP | (1) NWD이면 δ̄ 존재, δ∈[0,δ̄): learnable+CS ⇒ not consistent. (2) MM이면 ∀δ∈[0,1): learnable+CS+symmetric ⇒ not consistent | [WP확인] |
| 이름 | 2005 출판본 초록(RePEc) vs WP | 출판본은 "**CSP**", WP는 "CS" | 출판본에서 P(Purity?)가 분리되었는지 [미확인] |
| 1997 Prop 4/5, Remark 7/9 | 1997 WP (1996-02) | 01 파일 §2 참조 | [WP확인], 출판본 번호 [미확인] |

### 1.2 이번 작업에서 답할 질문 (검증 목록)

- **N1**. Nachbar (2005) *Econometrica* 출판본에서 CS(또는 CSP)의 정확한 정의. 특히 조건 (2)의 s₁이 S₁인지 Σ̂₁인지.
- **N2**. 출판본의 "P"가 무엇인지. Purity가 별도 조건인지, Wyeth et al. (2025) §8의 4조건 정리(Learnability / Caution and Symmetry / Purity / Consistency)와 일치하는지.
- **N3**. 출판본 Theorem 1의 정확한 진술(가정 NWD/MM, δ 범위, symmetric 필요 여부).
- **N4**. 출판본에 WP의 Lemma 2(weak caution + symmetry ⇒ CS)와 Example 1(Turing 기계 + 난수 장치 클래스가 CS 만족)에 해당하는 내용이 있는지, 번호는 무엇인지.
- **N5**. Nachbar (1997) 출판본에서 Proposition 4, 5와 Remark 7, 9의 번호·진술이 WP와 같은지. Prop 5의 δ 조건, 난수 TM 정의(유리수 편향).
- **N6**. 2차 문헌이 출판본 정의를 인용한 사례(교차 검증용).

### 1.3 이 검증이 중요한 이유

03 파일 §3.2의 [분석]이 이 검증에 걸려 있다. 계산 가능한 확률 정책 클래스가 CS를 만족하면, Nachbar 2005 Theorem 1(2)가 매칭 페니(MM 만족)와 모든 δ에서 "계산 가능 클래스는 consistent가 아니다", 즉 계산 가능한 uniform ε-최적 응답이 없음을 준다. WP의 Example 1이 이미 이를 시사하므로, 출판본에서 유지되었는지 확인하는 것이 핵심이다.

---

## 2. 에이전트 배정

| ID | 역할 | 대상 | 원시 로그 파일 | 상태 |
|---|---|---|---|---|
| A | 출판본 2005 전문 확보 | Econometrica 73(2):459–480 (Wiley, Econometric Society, JSTOR, 저자 홈페이지, 대학 저장소, archive.org, CiteSeerX, Semantic Scholar 등) | [logs/A_nachbar2005.md](logs/A_nachbar2005.md) | 실행 시작 |
| B | 출판본 1997 전문 확보 | Econometrica 65(2):275–309/310 | [logs/B_nachbar1997.md](logs/B_nachbar1997.md) | 실행 시작 |
| C | 2차 문헌 교차 검증 | 출판본의 CS/CSP·Purity 정의를 인용한 논문, 서베이, 교과서 | [logs/C_secondary.md](logs/C_secondary.md) | 실행 시작 |

에이전트 공통 규칙:
1. 시도한 모든 URL을 시도 순서대로, 결과(성공 / HTTP 코드 / 로그인 요구 / 차단 / 바이너리)와 함께 자기 로그 파일에 **즉시** 덧붙인다.
2. 정의와 정리는 원문 발췌(짧게)와 쪽수 또는 절 번호로 기록한다.
3. 판본(출판본 / WP / 프리프린트)과 확인 수준([원문확인] / [WP확인] / [간접] / [미확인])을 모든 항목에 단다.
4. 추측은 [분석]으로 분리한다. 확인 못 한 것은 [미확인]으로 남긴다.
5. 로그인, 결제, 우회 다운로드(불법 미러 등)는 하지 않는다.

---

## 3. 진행 기록

- 20:40 CET — 사전 기록 작성. 2005 WP에서 Lemma 2 증명(s₁∈Σ̂₁ 사용)과 Example 1(Turing 기계 + 난수 장치 클래스가 CS 만족)을 재확인해 §1.1에 추가.
- 20:4x CET — 에이전트 A, B, C 병렬 실행 시작(백그라운드). 각자 logs/ 아래 원시 로그를 작성 중.

### 에이전트 B 완료 — Nachbar (1997) 출판본 확보 ✅

- **출처**: Semantic Scholar API의 openAccessPdf(GREEN)가 가리킨 http://www.dklevine.com/archive/refs4576.pdf . 내용은 JSTOR 사본이다(표지에 "Econometrica, Vol. 65, No. 2 (Mar., 1997), pp. 275-309", Stable URL jstor.org/stable/2171894, "Manuscript received May, 1996"). 쪽수는 **275–309**로 확정.
- 텍스트 품질: OCR 수준. δ→"8/6", ε→"e/E/-"처럼 그리스 문자가 깨져 있어 기호는 문맥으로 읽었다.
- 메인 세션 교차 확인: 추출 텍스트에서 Proposition 5 원문을 직접 grep해 아래 진술과 일치함을 확인했다. Remark 번호 대응표는 에이전트 보고만 있고 메인 세션에서 재확인하지 않았다.
- 원시 로그: [logs/B_nachbar1997.md](logs/B_nachbar1997.md)

**N5 — WP → 출판본 대응 ([원문확인], 쪽수는 출판본)**

| 항목 | 출판본 | WP와의 차이 |
|---|---|---|
| Theorem (p.297) | 1. ∃δ̄∈(0,1], ∀δ∈[0,δ̄), ∀ neutral Σ̂: Conventional Prediction과 Optimization을 동시에 만족하는 믿음 없음. 2. Assumption M이면 ∀δ∈[0,1). | δ 구간이 (0,·)에서 **[0,·)**로 바뀜. "#A₁≤#A₂" 삭제("Similar results hold for player 2"). "weakly dominant strategy"가 "action"으로 바뀜 |
| Proposition 3 (p.298) | 내용 동일 | δ 구간과 #A 조건이 위와 같이 바뀜 |
| **Proposition 4** (p.299) | "There is a δ̄∈(0,1] and an ε̄>0 such that, for any rational δ∈[0,δ̄), any ε∈[0,ε̄), and any belief σ²₁ that gives weight to all of S^T₂, Conventional Uniform ε Optimization fails for player 1." (2) Assumption M이면 모든 유리수 δ∈[0,1) | **ε̄가 명시적으로 추가됨** |
| **Proposition 5** (p.301) | "There is a δ̄∈[0,1) and an ε̄>0 such that, for any rational δ∈[0,δ̄), any ε∈[0,ε̄), and any belief … that gives weight to all of Σ^T₂, Conventional Uniform ε Optimization fails for player 1." | δ 조건은 동일. ε̄가 명시되고 #A 조건 삭제. (δ̄∈[0,1)은 OCR "6 E [0, 1)"에서 읽은 것) |
| 난수 TM 정의 (부록 p.306) | 유한 개 난수 상태, p(ξ)는 "For computability reasons … assumed to be rational", 확률 1로만 행동하는 기계 허용, Σ^T 가산 | 실질 동일 |
| Uniform ε optimization (Def. 3, p.293) | μ(σ₁,σ²₁)(C(h))>0인 모든 h에서 σ₁ₕ가 ε-best response | 동일 |
| Remark 5 (= WP Rem 7, p.300) | 계산 가능한 믿음이면 TM uniform ε-BR가 존재. S^T₂ 전체에 가중치를 주는 믿음은 계산 불가능(Turing 1936식 대각선, 증명 생략) | 실질 동일 |
| Remark 7 (= WP Rem 9, p.302) | "It is not known to what degree Proposition 5 extends to players who are patient …, although it does extend for some nongeneric stage games, such as Matching Pennies." **증명·스케치 없음** | 동일 |
| Remark 번호 | WP 4/6/7/8/9/10 → 출판본 3/4/5/6/7/8. WP Remark 3(Chicken)은 삭제 | — |

**Neutrality 정의 (Def. 4, pp.294–295) — 출판본에서 바뀜**
- 성질 1, 2(전략형에만 의존, 대칭)는 동일하다.
- **성질 3 변경**: "invariant to *simple* changes". (a) 행동 이름 바꾸기에 더해 **(b) 행동 프로필 위의 임의의 전단사 ζ에 대한 불변성(이력 번역)**이 새로 들어갔다.
- **성질 4 변경**: "monotone"이 "**consistent**"로 바뀜. (a) 더 큰 행동 집합으로의 확장과 (b) 더 작은 집합으로의 제한.
- **성질 5("Ψ permits pure strategies") 동일.**

**N6 — 계산 가능성 관련 기타 진술**
- Remark 4: 표준 복잡도 상한은 neutral이고 가산인 집합을 준다 → best response는 항상 상대 conventional 전략보다 복잡하다.
- Remark 6: 유한 오토마타 집합으로도 확장된다. "strong topology"는 "sup norm topology"로 표현이 바뀜.
- 각주 24: 의사난수 전략은 이미 Prop 4에 포함된다.
- 서론 p.284: 난수 장치가 있는 프로그램으로 확장되는 것은 "the first part of the Theorem, in which players are impatient"뿐이다.
- §3.4.2: 제한 합리적 플레이어는 믿음이 계산 가능하므로 uniform ε 최적화가 가능하다(Remark 5). 그러면 Prop 4/5 변형에 의해, ε이 작을 때 "nonconventional (but still Turing implementable) strategies"를 고르게 된다. WP의 "at least one of the players", grain-of-truth 괄호, "neutrality would fail at all" 문장은 삭제됨.

**메인 세션 판단 ([분석])**
- 01 파일 §2의 1997 서술은 출판본 기준으로도 실질적으로 유지된다. 고칠 것은 Remark 번호(7→5, 9→7), δ 구간의 닫힌 끝점, ε̄ 명시, neutrality 성질 3·4의 변경이다.
- 계산 가능 열 관점에서, 출판본 Prop 4/5는 **"고정 ε∈[0,ε̄)"를 명시**한다. 그래서 분류표의 "ε-최적 × 계산 가능 = 불가능(기존, 조건부: δ 작음)"은 출판본 진술로 직접 뒷받침된다. 매칭 페니에서 모든 δ로 확장된다는 것(Remark 7)은 **증명 없는 진술**이다.

### 에이전트 C 완료 — 2차 문헌 교차 검증 ✅

- 원시 로그: [logs/C_secondary.md](logs/C_secondary.md)
- 메인 세션 교차 확인: Norman Def. 2, 3 원문을 추출 텍스트에서 직접 확인했고, 아래 인용과 일치한다.

**확보한 2차 문헌**

| 출처 | URL | 내용 |
|---|---|---|
| T. W. L. Norman, "The Possibility of Bayesian Learning in Repeated Games" (2022-09 판) | https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf | p.8 Def. 2(CS), Def. 3(P)를 "Nachbar 2005"로 귀속해 형식적으로 재진술. **가장 좋은 2차 출처** |
| Zambrano, "An Impossible Trinity for Interactive Epistemology" (2005) | https://www.economics.uci.edu/files/docs/colloqpapers/w06/Zambrano.pdf | pp.33–34에서 CSP를 말로 재진술. Nachbar에게 감사 표기 |
| Noguchi, "Bayesian Learning with Bounded Rationality: Convergence to ε-Nash Equilibrium" (CIRJE WP) | https://www.cirje.e.u-tokyo.ac.jp/research/workshops/micro/documents/micro0515.pdf | §9, 각주 26–27 |
| Leike PhD thesis (ANU 2016) | https://arxiv.org/pdf/1611.08944 | §7.6, pp.143–144에 4조건 목록(Wyeth 2025 §8 목록의 원천으로 보임) |

**N1 — CS(2)의 s₁ 범위 → 지지(support) 안의 순수 전략으로 확정 ([원문확인-2차])**
- Norman Def. 2: "for any pure strategy g₁ belonging to the set Ĝ₁ of pure strategies in F̂₁ and for any function γ₁₂ : Σ₁ → Σ₂ there is a pure strategy g₂ belonging to the set Ĝ₂ of pure strategies in F̂₂ such that … g₂(z(n)) = γ₁₂(g₁(z(n)))" (밀도 1 시점 집합 위에서).
- Zambrano p.33: "Ŝᵢ (the set of pure behavior strategies in Σ̂ᵢ) contains all pure strategies that are simple translations of the pure strategies in Ŝ₋ᵢ".
- WP Lemma 2 증명의 "s₁∈Σ̂₁"과도 일치한다. **결론: S₁이 아니라 Σ̂₁ 안의 순수 전략.**

**N2 — "P" = pure strategies, 별도 조건 ([원문확인-2차])**
- Norman Def. 3: "satisfies pure strategies (P) iff there is an ν>0 such that, for each i … Consider any fᵢ∈F̂ᵢ. There is a pure strategy gᵢ∈F̂ᵢ such that, for any history h, if gᵢ(h)=aᵢ, then fᵢ|ₕ(aᵢ) > ν. A strategy set satisfying both conditions CS and P is said to satisfy CSP."
- Zambrano p.33: "CSP … is composed of two conditions, CS (caution and symmetry) and P (pure strategies)."
- **결론: 출판본은 WP의 CS(1)을 P로 분리하고, WP의 CS(2)를 CS라 부른다. CSP = CS ∧ P.** Wyeth/Leike의 "Purity"는 이 P다.

**N4 — 계산 가능 전략 집합이 CSP를 만족하는가 (2차 문헌 기준)**
- 계산 가능(난수 포함) 집합이 CSP를 만족한다고 명시한 2차 문헌은 찾지 못했다 **[미확인]**. 현재 이 진술은 2003 WP의 Example 1에만 있다.
- 관련 사례 [원문확인-2차]: Norman p.12는 메모리 ≤κ 전략 집합 F^κ가 CSP를 만족한다고 하고, p.11은 i.i.d. 전략 집합이 CSP를 만족한다고 한다. Leike p.144는 M^O_refl이 CS는 만족하지만 P를 어긴다고 하며, 대각 정책은 1 − O(T_t, ·, 1/2)이다.

**N6 — Nachbar 2005를 확장하거나 우회한 결과**
- **Noguchi**: 작은 ε>0의 ε-최적화와 근사 학습으로는 불가능성을 피할 수 없다고 명시한다("robust to bounded rationality … and approximate learning"). 긍정 결과(Thm 3)는 **consistency를 포기**해 얻는다. 매끄러운 ε-최적 전략은 Σ̂ 밖에 있지만 ε-Nash로 수렴한다. CSP는 유지되며, P를 어겨서 피하는 것이 아니다.
- **Norman**: learnability를 "optimizing learnability"(ε-최적 경로 위에서만 학습)로 약화한다. 그러면 불가능성은 **MM\* 게임(매칭 페니, RPS)과 낮은 할인율**에서만 남는다(Prop 1). 조정 게임에서는 F^κ가 consistent하다.
- **Leike thesis**: P를 어겨서 우회한다(반사 오라클 클래스).
- Kang (2026) arXiv:2603.18563: Norman식 on-path 완화를 쓴다. CSP는 재진술하지 않음.

**메인 세션 판단 ([분석])**
- Leike의 대각 정책 1 − O(T_t, ·, 1/2)는 오라클로 "T_t가 무엇을 하는지"를 판정한다. **오라클 없는 계산 가능 정책은 이 대각선화를 할 수 없다**(T_t가 정지하는지 결정해야 하기 때문).
- 03 §3.2의 근사 논증은 이렇다. 행동 확률이 균일하게 계산 가능하면, 정밀도 1/(4|A|)로 근사해 확률 ≥1/(2|A|)인 행동을 고르는 계산 가능한 순수 전략이 존재한다. 이 논증이 맞다면 계산 가능 클래스는 ν=1/(4|A|)로 **P를 만족한다**.
- Nachbar 1997의 난수 TM(유리수 편향 동전, 확률 1로 정지)도 행동 확률의 합이 1이고 각각 l.s.c.이므로 계산 가능하다. 그래서 같은 논증이 적용된다.
- C 에이전트가 [간접]으로 남긴 "난수 계산 가능 집합이 P를 어길 수도 있다"는 가능성은 **오라클 없는 경우에는 성립하지 않는다고 판단**한다. 다만 이 판단은 2차 문헌이 아니라 위 논증에 근거하므로 [분석] 수준이다.

### 에이전트 A 완료 — Nachbar (2005) 출판본 전문 확보 실패 ❌

- 원시 로그: [logs/A_nachbar2005.md](logs/A_nachbar2005.md)
- **막힌 경로**:
  - Wiley(doi/pdf/abs): 403 또는 Cloudflare. pdfdirect 링크와 text-mining API는 **세션의 권한 분류기가 차단**했고, 우회 시도는 하지 않았다.
  - JSTOR 3598794: 봇 챌린지. econometricsociety.org: 로그인 필요. CORE: 403. Unpaywall: 422. Semantic Scholar: 404 후 429. scholar.archive.org: JS 봇 체크. Nachbar 홈페이지: 해당 논문 없음.
  - OpenAlex는 green OA로 표시하지만, SSRN 455020은 제출판(submitted version)이다.
- **얻은 것**: RePEc 초록("a diversity of belief condition called CSP"), 그리고 C와 같은 Norman 및 Leike 재진술.
- Theorem 1의 출판본 정확 진술과 WP Lemma 2·Example 1의 출판본 대응물은 **[미확인]**. Norman에 따르면 Theorem 1은 여러 부분으로 되어 있다. MM 클래스는 δ 제한이 없고, NWD는 낮은 δ에서 성립하며, 두 번째 부분은 fully mixed ε-최적 전략에 관한 것이다([간접]).
- **A가 짚고 메인 세션이 확인한 사항**: WP 추출 텍스트는 다른 곳에서 hat("ˆΣ")을 보존한다. 같은 Def. 6 안의 조건 (1)에서도 "ˆΣi"가 보인다. 따라서 **WP Def. 6 (2)의 "s₁ ∈ S₁"은 추출 오류가 아니라 WP 원문**으로 판단한다. WP Lemma 3, §5 증명들(642, 742, 842, 877행 부근)도 "s₁∈S₁"을 쓴다.

---

## 4. 결론 (2026-11-30, 에이전트 A·B·C 완료 후 작성)

### 4.1 질문별 최종 답

| 질문 | 답 | 확인 수준 |
|---|---|---|
| **N1** CS(2)의 s₁ 범위 | **WP(2003)에서는 S₁(모든 순수 전략), 출판본(2005)에서는 Ĝ₁ = Σ̂₁ 안의 순수 전략.** 판본 사이에 정의가 바뀐 것으로 보인다. WP의 Lemma 2 증명은 이미 s₁∈Σ̂₁만 다뤄서 WP 정의와 어긋났는데, 출판본이 이를 정의 쪽에서 맞춘 것으로 해석된다([분석]). | WP: [WP확인]. 출판본: [간접] (Norman Def. 2, Zambrano p.33). 출판본 원문은 [미확인] |
| **N2** "P"의 의미 | **P = pure strategies**(Norman, Zambrano). Leike는 "Purity"라 부른다. WP의 CS(1)이 독립 조건으로 분리되었고, **CSP = CS ∧ P**. | [간접] (2차 문헌 2곳이 일치) |
| **N3** 출판본 Theorem 1 | 정확한 진술은 미확보. Norman에 따르면 NWD 부분은 낮은 δ, MM 부분은 δ 제한 없음이고, fully mixed ε-최적에 관한 두 번째 부분이 있다. | [간접] / 정확한 진술 [미확인] |
| **N4** Lemma 2·Example 1의 출판본 대응물 | 미확보. Norman은 "memory ≤ κ 집합 F^κ가 CSP를 만족"한다고 해서 Example 1류 서술과 일관된다. **Turing(난수 포함) 집합이 CSP를 만족한다는 출판본 진술은 찾지 못함.** | [미확인] |
| **N5** 1997 출판본 대응 | 확보 완료. Prop 4/5 번호는 유지되고, **ε̄가 명시적으로 추가**되었다. δ 구간은 [0,·)로 바뀌었다. Remark 7→5, 9→7. 매칭 페니 확장(Rem 7)은 증명 없음. neutrality 성질 3·4가 변경되고 성질 5는 유지. | [원문확인] (JSTOR 사본, OCR) |
| **N6** 계산 가능 집합 관련 진술 | 1997 출판본: Remark 5, §3.4.2, 각주 24. 2005: WP 각주 4(1997 Prop 5 언급). 2차 문헌: Leike는 반사 클래스가 CS는 만족하고 P는 어긴다고 한다. Noguchi는 작은 ε으로도 불가능성을 못 피한다고 한다. Norman은 on-path learnability로 약화하면 MM\* 게임과 낮은 δ에서만 불가능성이 남는다고 한다. | 혼합 |

### 4.2 03 파일 §3.2 [분석]의 최종 판정

"계산 가능한 확률 정책 클래스 Σ̂^comp는 Nachbar 2005 Theorem 1의 가정을 만족하는가?"

| 조건 | 판정 | 근거 |
|---|---|---|
| **P** (pure strategies) | **만족 — [분석], 근거 강함** | 행동 확률이 균일하게 계산 가능하면, 정밀도 1/(4\|A\|)로 근사해 확률 ≥ 1/(2\|A\|)인 행동을 고르는 계산 가능한 순수 전략이 있다(ν = 1/(4\|A\|)). Leike의 위반 사례(1 − O(T_t,·,1/2))는 오라클이 필요하므로 오라클 없는 클래스에는 해당하지 않는다. |
| **CS** (출판본, s₁∈Ĝ₁) | **만족 — [분석], 근거 강함** | s₁이 계산 가능하고 γ₁₂가 유한 사상이면 γ₁₂∘s₁도 계산 가능하므로 Ĝ₂에 있다. 모든 이력에서 성립하므로 밀도 1 조건은 자명하다. |
| CS (WP 판, s₁∈S₁) | **불만족** | 계산 불가능한 s₁에 대해 γ∘s₁은 계산 가능하지 않다. → **출판본 정의가 Σ̂₁로 바뀐 것이 계산 가능 클래스 적용에 결정적**이다. |
| symmetric (MM 부분에 필요) | 만족 — [분석] | 행동 재명명 사상으로 닫혀 있다. 매칭 페니는 두 플레이어의 행동 집합 크기가 같다. |
| learnable | **측도 믿음이면 만족, 반측도 혼합이면 미해결** | 가산 클래스이고 각 원소에 양의 가중치가 있으면 KL로 learnable하다(Nachbar 2005 §4.1, 1997 Prop 3 증명). Hutter식 l.s.c. 반측도 혼합 ξ는 전략 위의 측도 믿음이 아니므로 이 정리를 그대로 쓸 수 없다. |
| MM (매칭 페니) | 만족 | WP Def. 10 직후 명시. Norman도 MM\*에 매칭 페니를 포함한다. |

**결론**: **"측도 믿음 + 계산 가능 확률 정책 클래스 + (C3)형 grain + MM 게임(매칭 페니)"이면, 모든 δ∈[0,1)과 충분히 작은 ε>0에서 계산 가능한 uniform ε-최적 응답이 없다.** 이것은 Nachbar 2005 Theorem 1(2)의 **적용(따름정리)**이며 새 정리가 아니다. 남은 조건은 다음과 같다.
1. 출판본 Theorem 1의 정확한 진술 확인([미확인]. 특히 "symmetric"이 MM 부분의 가정인지).
2. P와 CS 만족 논증은 [분석]이다. 엄밀한 증명 작성 필요(어렵지 않을 것으로 보임).
3. **반측도 혼합(과제의 원래 틀)으로의 이전은 여전히 열린 문제**다. 이것이 과제의 실제 새 기여 지점으로 남는다.

### 4.3 한계와 후속 조치

- 2005 출판본 원문은 아직 미확보다. Wiley pdfdirect 링크(OpenAlex가 green OA로 표시)는 이 세션의 권한 설정이 막았으므로, **사용자가 브라우저나 기관 접근으로 직접 열어** N1, N3, N4를 원문 대조하는 것이 가장 빠르다.
- 01과 03 파일은 이 결론에 맞춰 갱신했다(아래 기록).

### 4.4 반영 기록
- 01_문헌별_정리.md §2(Nachbar 1997), §3(Nachbar 2005): 출판본 기준으로 수정.
- 03_분류표_매핑과_간극.md §0, §2 분류표, §3.2, Q3 행: 수정.
