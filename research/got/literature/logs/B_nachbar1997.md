# Agent B — Nachbar (1997) 출판본
## 시도 로그
| 시각 | URL | 결과 (성공/HTTP코드/로그인요구/차단/바이너리/텍스트추출성공) | 메모 |
|---|---|---|---|
| 20:43 | WebSearch "Nachbar 1997 Prediction, Optimization..." | 성공 | 후보: econometricsociety.org 페이지, dklevine.com/archive/refs4576.pdf, econwpa WP |
| 20:43 | https://www.jstor.org/stable/2171894 | 200 HTML(JS 셸) | 본문 없음, 로그인/JS 필요 — 시도 중단 |
| 20:43 | https://doi.org/10.2307/2171894 | 200 → JSTOR 리다이렉트 | DOI = 10.2307/2171894, stable 2171894 확인 |
| 20:43 | https://api.crossref.org/works/10.2307/2171894 | 200 JSON | Econometrica 1997-03, issue 2, page 275 |
| 20:43 | https://api.semanticscholar.org/graph/v1/paper/DOI:10.2307/2171894 | 200 JSON | openAccessPdf (GREEN) = http://www.dklevine.com/archive/refs4576.pdf |
| 20:44 | http://www.dklevine.com/archive/refs4576.pdf | 200 application/pdf 756KB, 텍스트추출성공 | David K. Levine의 공개 reading archive에 게시된 JSTOR 출판본 PDF(표지: "Econometrica, Vol. 65, No. 2 (Mar., 1997), pp. 275-309", Stable URL jstor 2171894, Accessed 09/12/2010). 출판본 확보 |
| 20:47 | (로컬) levine.txt vs nachbar1997wp.txt 대조 | 성공 | 추출 텍스트: /private/tmp/claude-501/-Users-ljyai-Desktop-RSI-is-REAL/24d8bb23-b820-4aa4-9a5a-a20b18b401a8/scratchpad/agentB_dl/levine.txt (36쪽 = JSTOR 표지 + pp.275-309). OCR 품질 보통(δ→8/6, ε→e/E/- 등으로 깨짐) |

추가 소스 시도 불필요(출판본 확보). JSTOR 직접 다운로드/로그인 시도 안 함.

## 발췌 (출판본, Econometrica 65(2) 275-309; "Manuscript received May, 1996")
- Def 3 (p.293): "σ1 ∈ Σ1 is a uniform ε-best response to σ21 ... iff, for every history h for which μ(σ1,σ21)(C(h)) > 0, σ1h is an ε-best response to σ21h." — WP와 동일.
- Def 4 neutrality (pp.294-295): 1. depends only on strategic form; 2. symmetric (a) player symmetry (b) action symmetry; 3. "invariant to simple changes in strategy" (a) action relabel functions g°_i (b) bijection ζ on action profiles (history translation); 4. "Ψ is consistent" (a) extension (b) restriction; 5. "Ψ permits pure strategies. Explicitly, for any A1, A2 ∈ A, if σ ∈ Ψi(A1,A2), then there is a pure strategy s in the support of σ such that s ∈ Ψi(A1,A2)."
  - WP 대비: 3번 "trivial"→"simple", 3(b) 신설; 4번 "monotone"(Ψ1(A,A)⊂Ψ1(A,A′)⊂Ψ1(A′,A)) → "consistent"(a)(b)로 교체. 5번 실질 동일.
- Theorem (p.297): "1. There is a δ̄ ∈ (0,1] such that, for any δ ∈ [0, δ̄), for any neutral joint conventional set ... there is no belief σ21 such that both Conventional Prediction and Conventional Optimization hold simultaneously for player 1. 2. If, moreover, Assumption M holds then, for any δ ∈ [0,1) ..." — WP: δ∈(0,δ̄), (0,1), "#A1 ≤ #A2" 조건 있음 → 출판본은 [0,·) 및 #A 조건 삭제.
- Remark 3 (p.298): robustness to small deviations from neutrality / trembles (WP Remark 4에 해당).
- Prop 3 (p.298): "Suppose Σ̂1×Σ̂2 is both neutral and at most countable. 1. There is a δ̄ ∈ (0,1] such that, for any δ ∈ [0,δ̄) and any belief σ21 that gives weight to all of Σ̂2, Conventional Optimization fails for player 1. 2. ... Assumption M ... any δ ∈ [0,1)". 증명: grain of truth → KL Thm 3.
- Prop 4 (p.299): "Suppose Σ̂1×Σ̂2 = S1^T × S2^T. 1. There is a δ̄ ∈ (0,1] and an ε̄ > 0 such that, for any rational δ ∈ [0,δ̄), any ε ∈ [0,ε̄), and any belief σ21 that gives weight to all of S2^T, Conventional Uniform ε Optimization fails for player 1. 2. If, moreover, Assumption M holds, then there is an ε̄ > 0 such that, for any rational δ ∈ [0,1), any ε ∈ [0,ε̄) ..." — WP는 ε̄ 양화 누락, δ∈(0,δ̄).
- Remark 4 (p.300) = WP Remark 6 (마지막 "naive" 문장 삭제).
- Remark 5 (p.300) = WP Remark 7: "If beliefs are Turing computable then, for any ε > 0, there exists a Turing machine implementing a uniform ε-best response." ... "a belief that gives weight to all of Σ̂2 = S2^T is not Turing computable because there is no Turing machine that will enumerate a list of strategy programs such that every Turing implementable strategy is implemented by at least one program on the list. ... The proof, which I omit, is a variation on the diagonalization argument used in Turing (1936)". Kuhn 정리 문단도 유지.
- Prop 5 (p.301): "There is a δ̄ ∈ [0,1) and an ε̄ > 0 such that, for any rational δ ∈ [0,δ̄), any ε ∈ [0,ε̄), and any belief σ21 that gives weight to all of Σ2^T, Conventional Uniform ε Optimization fails for player 1." (OCR "6 E [0, 1)" — δ̄∈[0,1) 그대로로 판독). WP 대비: ε̄ 명시 추가, #A 조건 삭제.
- Remark 6 (p.302) = WP Remark 8 ("strong topology"→"sup norm topology"; finite automata로 확장).
- Remark 7 (p.302) = WP Remark 9: "It is not known to what degree Proposition 5 extends to players who are patient (δ is high), although it does extend for some nongeneric stage games, such as Matching Pennies." 증명/스케치 없음.
- Remark 8 (p.302) = WP Remark 10 (trembled pure neutral sets).
- Proof of Prop 5 (Appendix pp.306-308): "add to the description of a Turing machine a finite number of special states corresponding to one or more coins, possibly biased. If random state ξ is entered, the machine leaves its memory alone but switches with probabilities p(ξ):(1−p(ξ)) to one of two ordinary states. For computability reasons, p(ξ) is assumed to be rational." 확률 1 행동 허용; Σ^T 가산. WP와 실질 동일.
- §3.4.2 (pp.302-303): "I will assume that a bounded rational player is essentially a Turing machine ... his belief will (almost by definition) be computable. As noted in Remark 5, this implies that each player will be able to uniformly ε optimize." ... "a variant of Proposition 4 (or ... Proposition 5 ...) tells us that, for ε small, players will choose nonconventional (but still Turing implementable) strategies". 이후 "Conventional Uniform ε Optimization"으로 서술 (WP는 "Conventional Optimization", "at least one of the players", grain-of-truth 괄호 및 마지막 "fail at all" 문장 — 출판본에서 삭제/수정).

## 질문별 답 (N5, N6)
최종 보고(SubagentHandback)에 정리. 요약: 번호 재배치 (WP Rem 7→Pub Rem 5, WP Rem 9→Pub Rem 7, WP Rem 6/8/10→4/6/8); Theorem·Prop 3·4·5 번호 동일. δ 범위 (0,·)→[0,·), ε̄ 명시, #A1≤#A2 삭제. 무작위 TM 정의·uniform ε 정의 동일. Remark(Matching Pennies) 유지, 증명 없음. neutrality 3·4번 속성 변경, 5번 동일. [원문확인]

## 미해결
- OCR 손상으로 Prop 5의 δ̄ 범위 "[0,1)" 판독은 OCR 문자열 "6 E [0, 1)"에 의존 (페이지 이미지 미확인).
- 출판본 이후 저자 수정본은 찾지 않음(불필요).
