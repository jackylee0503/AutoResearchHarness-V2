# Agent A — Nachbar (2005) 출판본
## 시도 로그
| 시각 | URL | 결과 (성공/HTTP코드/로그인요구/차단/바이너리/텍스트추출성공) | 메모 |
|---|---|---|---|
| 20:42 | https://onlinelibrary.wiley.com/doi/pdf/10.1111/j.1468-0262.2005.00585.x | 403 차단 (Cloudflare "Just a moment") | |
| 20:42 | https://onlinelibrary.wiley.com/doi/10.1111/j.1468-0262.2005.00585.x | 403 차단 (Cloudflare) | |
| 20:42 | https://api.unpaywall.org/v2/10.1111/j.1468-0262.2005.00585.x?email=test@example.com | 422 | generic email 거부 |
| 20:42 | https://api.semanticscholar.org/graph/v1/paper/DOI:10.1111/j.1468-0262.2005.00585.x | 404 | DOI not found |
| 20:42 | https://www.jstor.org/stable/3598794 | 200 but bot-challenge 페이지 | 내용 없음 |
| 20:43 | https://api.openalex.org/works/doi:10.1111/j.1468-0262.2005.00585.x | 200 성공(메타데이터) | oa_status green, oa_url=Wiley pdfdirect; SSRN 455020 = submittedVersion |
| 20:43 | https://api.crossref.org/works/10.1111/j.1468-0262.2005.00585.x | 200 (메타) | pages 459-480; Wiley TDM 링크(토큰 필요) |
| 20:43 | https://onlinelibrary.wiley.com/doi/pdfdirect/... + Wiley TDM API | 미시도 — 자동 권한분류기가 거부 | TDM은 토큰 필요라 생략 |
| 20:43 | https://sites.wustl.edu/nachbar/ (+sitemap, wp-json media search) | 200, 논문 페이지 없음 | course notes/food만; media search 'belief' 결과 [] |
| 20:43 | https://nachbar.wustl.edu/ | 연결 실패(000) | |
| 20:43 | https://economics.wustl.edu/people/john-nachbar | 200 → economics.washu.edu | 미확인 내용 |
| 20:43 | WebSearch: Nachbar "Beliefs in Repeated Games" Econometrica 2005 pdf | 성공(결과목록) | 출판본 무료 PDF 없음; ISER DP0597(2003)만 |
| 20:43 | https://econometricsociety.org/publications/econometrica/2005/03/01/beliefs-repeated-games | 200, 로그인요구(full text) | PDF 링크 없음 |
| 20:43 | https://core.ac.uk/works/2513273 | 403 차단 | |
| 20:43 | https://ideas.repec.org/a/ecm/emetrp/v73y2005i2p459-480.html | 200 텍스트추출성공(초록) | "subscribers only"; 초록에 "CSP" 확인 |
| 20:43 | https://econpapers.repec.org/RePEc:ecm:emetrp:v:73:y:2005:i:2:p:459-480 | 200 | 동일 정보 |
| 20:44 | https://scholar.archive.org/search?q="Beliefs in Repeated Games" Nachbar | 200 but JS bot-check 차단 | |
| 20:44 | https://api.semanticscholar.org/graph/v1/paper/search?query=... | 429 rate limit | |
| 20:44 | https://api.fatcat.wiki/v0/release/lookup?doi=... | 연결실패(000) | |
| 20:45 | https://web.archive.org/cdx/search/cdx?url=artsci.wustl.edu/~jnachbar/* (및 econ.wustl.edu/~jnachbar/*) | 빈 결과 → 3번째 질의 "Temporarily Offline" | Internet Archive 일시 다운 |
| 20:45 | WebSearch x2 ("CSP" conventional wustl / caution symmetry purity) | 성공(목록) | 출판본 무료본 없음 |
| 20:45 | https://www.iser.osaka-u.ac.jp/library/dp/2021/DP1119RR.pdf, DP1119.pdf | 200 PDF, 텍스트추출성공 | 무관 (Aoyagi–Fréchette–Yuksel 실험논문, 동명 제목) |
| 20:45 | https://arxiv.org/pdf/1611.08944 (Leike PhD thesis) | 200 PDF, 텍스트추출성공 | §7.6 p.143-144: Nachbar(1997,2005) 재진술 — Learnability / Caution&Symmetry / Purity(ε) / Consistency [간접] |
| 20:46 | WebFetch https://onlinelibrary.wiley.com/doi/abs/10.1111/j.1468-0262.2005.00585.x | 403 차단 | |
| 20:46 | WebFetch https://www.jstor.org/stable/3598794 | Client Challenge 차단 | |
| 20:46 | WebSearch: Nachbar 2005 "CSP" "caution, symmetry, and purity" | 성공(목록), 관련 결과 없음 | |
| 20:46 | https://users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf (Norman 2022 preprint, GEB 136) | 200 PDF, 텍스트추출성공 | **출판본 정의 재진술**: Def 2 CS (g1 ∈ Ĝ1 = F̂1의 순수전략), Def 3 P "pure strategies"(ν>0), "CS and P ⇒ CSP"; "second part of Nachbar's (2005) Theorem 1" [간접] |
| 20:48 | WebSearch: Nachbar "Learning in games" encyclopedia ... CSP | 성공(목록) | New Palgrave 항목(Springer, 유료); 새 무료본 없음 |
| 20:48 | https://onlinelibrary.wiley.com/doi/pdfdirect/... (단독 재시도) | 미시도 — 자동 권한분류기 거부 | 우회하지 않음 |
| 20:48 | https://web.archive.org/cdx/search/cdx?url=artsci.wustl.edu/~jnachbar (prefix) | 200, 빈 결과 | 구 홈페이지 아카이브 없음 |

## 발췌
### Norman (2022 preprint, users.ox.ac.uk/~sjoh0644/files/BayesP6.pdf, p.8) — 출판본(2005) 정의 재진술 [간접]
- "Definition 2 (Nachbar 2005) A set F̂ ⊆ F of strategy vectors satisfies caution and symmetry (CS) if and only if, for any pure strategy g1 belonging to the set Ĝ1 of pure strategies in F̂1 and for any function γ12 : Σ1 → Σ2 there is a pure strategy g2 belonging to the set Ĝ2 of pure strategies in F̂2 such that ... There is a set Nγ(z) ⊆ N of density 1 such that for any n ∈ Nγ(z), g2(z(n)) = γ12(g1(z(n)))." (Norman 표기: Σi=행동집합, F=전략)
- "Definition 3 (Nachbar 2005) A set F̂ ⊆ F ... satisfies pure strategies (P) if and only if there is an ν > 0 such that, for each i ... Consider any fi ∈ F̂i. There is a pure strategy gi ∈ F̂i such that, for any history h, if gi(h) = ai, then fi|h(ai) > ν."
- "A strategy set satisfying both conditions CS and P is said to satisfy CSP."
- p.10: "by contrast with Nachbar's (2005) inconsistency result for the class MM—Proposition 1 imposes a maximum discount factor ... as in Nachbar's result for his widest class of games NWD"; p.11: "This follows from the second part of Nachbar's (2005) Theorem 1" (fully mixed 관련).
- p.?: "A natural strategy set satisfying Nachbar's (2005) CSP condition is the set F^κ ... memory at most κ".
### Leike thesis (arXiv 1611.08944, §7.6 pp.143-144) [간접]
- "• Purity. There is an ε>0 such that for any stochastic policy π∈Π there is a deterministic policy π′∈Π such that if π′(æ<t)=a, then π(a|æ<t)>ε." ; "Caution and Symmetry. The set Π is closed under simple policy modifications such as renaming actions."
### IDEAS 초록 (출판본) [원문확인-초록만]
- "there are no beliefs that satisfy three properties: learnability, a diversity of belief condition called CSP, and consistency."
### WP 2003 (비교)
- Def 6 CS = (1) ξ-조건 + (2) 'γ-relabel' 조건; WP 텍스트에서 hat은 "ˆΣ"로 보존되는데 (2)는 "s1 ∈ S1"로 hat 없이 추출됨. Lemma 2 증명은 "any pure strategy s1 ∈ ˆΣ1".
- "the name CS is derived from Caution and Symmetry"; Lemma 2, Example 1 (Turing machines ... randomization devices), fn 4 (Nachbar 1997 Prop 5, computability).

## 질문별 답 (N1–N4, N6)
- N1: 출판본 CS 조건의 s1 정의역 = Σ̂1의 순수전략 (Norman 재진술 "pure strategy g1 belonging to the set Ĝ1 of pure strategies in F̂1") [간접]. 출판본 원문 [미확인]. WP의 "S1"은 오타/추출 문제 가능성 — WP 자체 Lemma 2 증명이 Σ̂1 사용 [WP확인].
- N2: P = "pure strategies" (Norman) / "Purity" (Leike). WP의 CS 조건 (1) (ξ-bound)이 출판본에서 별도 조건 P로 분리됨: ∃ξ>0 ∀σi∈Σ̂i ∃ pure si∈Σ̂i: si(h)=ai ⇒ σi(h)(ai)>ξ [간접; Norman은 ν로 표기].
- N3: 출판본 Theorem 1 원문 [미확인]. Norman에 따르면 Theorem 1은 (적어도) 두 부분: MM 하에서 임의 할인율, NWD 하에서 작은 할인율; "second part" 는 fully mixed 관련 [간접]. WP Thm 1 구조와 동일 추정.
- N4: 출판본의 Lemma 2/Example 1 대응물 [미확인]. 출판본에서 Lemma 번호 등 [미확인]. Norman: bounded-memory F^κ가 CSP 만족 [간접].
- N6: 출판본의 Turing/computable 각주 [미확인]; WP fn4 [WP확인].

## 미해결
- 출판본 전문 미확보 (Wiley 403/Cloudflare, JSTOR bot challenge, Econometric Society 로그인 필요, Wiley pdfdirect/TDM은 권한분류기 거부, CORE 403, IA 다운/빈결과, S2 429, Unpaywall generic email 거부).
- 사용자가 기관 접속으로 Wiley/JSTOR PDF를 직접 받으면 N1-N6 원문확인 가능.
