# Paper 3 선행연구 감사 v0.2 확장 (PRIOR_WORK_AUDIT_V02) — 2026-12-14

대상: `paper3_v0_2.tex`에서 v0.2에 새로 들어간 결과.
- Thm 4.4 (fair response, stopping-time energy = "G2")
- Cor 4.6 (개선 상수 b⁻¹)
- Thm 5.2 (E1), Prop 5.3 (tilt energy), Thm 5.4 (E2), Thm 5.5 (E+), Prop 5.6 (E2mono), 진리표 (Table 2)
- §7: Thm 7.1 (상호 학습 에너지 경계 2(b²+b⁻¹)log(1/(w₁w₂))), Cor 7.2, Thm 7.3 (하한족 b²·log(1/(w₁w₂)) 차수)

요청 근거: REDTEAM_OPUS_V02.md MINOR-9, MINOR-13. 그리고 PRIOR_WORK_AUDIT.md l.178(Nachbar 1997과 Jordan 1993 전문 미확인).

형식은 v0.1 감사(PRIOR_WORK_AUDIT.md)를 따른다. 각 결과마다 다음을 적는다.
- 가장 가까운 선행 명제(직접 연 출처)
- 선행 명제가 증명하는 내용
- 판정: **NEW / KNOWN / PARTIALLY KNOWN / IMPLIED BY**
- 판정 근거 한 문단

표기 규칙
- **[원문]**: 이번 세션에서 원문(또는 출판본 PDF)을 직접 열어 해당 위치를 읽음.
- **[초록]**: 출판사·IDEAS·Semantic Scholar·arXiv의 초록이나 메타데이터만 확인함.
- **[2차]**: 다른 문헌이 요약한 내용으로만 확인함.
- **UNVERIFIED**: 서지 사항이나 내용 일부를 확인하지 못함. 원고에 넣기 전에 확인해야 함.

주의: 이 감사를 쓰는 동안 `paper3_v0_2.tex`가 동시에 수정되었다. Car19, Hut03, KL94, San98 bibitem과 TODO-PRIORWORK 주석이 추가되었다. 아래 위치 표기는 줄 번호 대신 `\label`로 적는다. 정리 번호(4.4, 5.2–5.6, 7.1–7.3)는 수정 후 파일에서 다시 셌다.

---

## 0. 이번에 연 문헌과 확인 수준

| 문헌 | 확인 방식 | 읽은 위치 |
|---|---|---|
| Gossner 2011, Econometrica 79(5):1627–1641 | **[원문]** 저자 사이트의 출판본 PDF (gossner.me/wp-content/uploads/2017/01/SimpleBounds.pdf; 표지 "Econometrica, Vol. 79, No. 5 (September, 2011), 1627–1641") | Thm 1 (p.1630), Lemma 3–5 (pp.1636–1637), §3.2.1 식 (5)–(6) (FL92와의 비교), 참고문헌 |
| Hutter 2003, IEEE TIT 49(8):2061–2067 | **[원문]** arXiv cs/0301014 PDF | Thm 1 (Dₙ ≤ ln w_μ⁻¹), Thm 2 (loss bound), **Thm 4(i)**: Σₜ E[(l_t^Λξ − l_t^Λμ)²] ≤ 2Dₙ ≤ 2 ln w_μ⁻¹ |
| Leike 2016, PhD thesis, ANU (arXiv 1611.08944) | **[원문]** arXiv PDF | Thm 3.43, Cor 3.44–3.45, Ex 3.46–3.47, **Thm 3.48**; Lemma 4.17; **Thm 4.19, Cor 4.20**; §5 결론(p.~5407행: "precise regret bounds or PAC convergence rates … impossible in this general setting") |
| Nachbar 1997, Econometrica 65(2):275–309 | **[원문]** D. K. Levine 아카이브의 JSTOR 출판본 PDF (dklevine.com/archive/refs4576.pdf). 2026-12-03 로그(literature/logs/B_nachbar1997.md)에서도 이미 읽었고, 이번에 다시 내려받아 대조함 | p.282 (본문과 fn. 9–10), pp.284–285 (Matching Pennies 예), p.287 (Jordan 1993 인용), p.302 Remark 7 |
| Sandroni 1998, GEB 22(1):121–147 | **[원문, WP판]** CARESS WP 95-08 (Penn, 2000-04-25 개정판) 초록·서론. 출판본은 **[초록]**(IDEAS, Crossref) | 초록, §1 |
| Kalai–Lehrer 1994, J. Math. Econ. 23(1):73–86 | **[초록]** IDEAS + Crossref. 내용은 **[2차]**: Leike 2016 Thm 3.31/3.33 (KL94 Prop 5a/5b), Thm 2 인용 | — |
| Gossner–Tomala 2008, J. Math. Econ. 44(1):24–32 | **[초록]** IDEAS + Crossref. 본문 미확인 | — |
| Fudenberg–Levine 1992, RES 59:561–579 | 서지는 **[원문]** Gossner 2011 참고문헌에서 확인. 내용은 **[2차]**: Gossner 2011 §3.2.1 식 (6)과 MIT 14.126 (Wolitzky, 2024) 강의노트 | — |
| Fudenberg–Kreps 1993, GEB 5(3):320–367 | **[초록]** Semantic Scholar (출판사 초록 전문) + Crossref | — |
| Harsanyi 1973, IJGT 2(1):1–23 | **[초록/메타]** Crossref | — |
| Jordan 1993, GEB 5(3):368–386 | **전문 미확보.** Unpaywall: OA 사본 없음(closed). 초록도 출판사가 비공개. **[2차]**: FY01 (PMC 전문), Nachbar 1997 p.287 | — |
| Ryabko–Hutter 2008, TCS 405(3):274–284 | **[초록]** Crossref + arXiv 0810.5636 목록 | — |
| Sorin 1999, GEB 29(1–2):274–308 | **[초록/메타]** Crossref. 내용은 **[2차]**: MIT 14.126 강의노트("shorter proof using results on merging") | — |
| Lattimore–Hutter 2014, TCS 519:140–154 | 메타는 Crossref. WHLT 참고문헌 [LH14]를 **[원문]**(로컬 whlt_v1.txt l.1516)으로 확인 | — |
| Leike–Hutter 2015, COLT, PMLR 40:1244–1259 | **[원문 메타]** PMLR 페이지 + WHLT [LH15] | — |
| Kallenberg; Csiszár–Körner; Pinsker 1964; de Moura–Ullrich; Carneiro | Crossref / Dagstuhl DROPS / Gossner 2011 참고문헌 | §6 참조 |

검색했지만 겹치는 진술을 찾지 못한 키워드:
- "Bayesian learning zero-sum repeated game rate relative entropy prior weight saddle"
- "exactly indifferent Bayesian learner matching pennies epsilon tolerance threshold"
- "Bayes mixture discounted value error bound ln w sum squared value difference"

가장 가까운 최근 문헌은 Balsubramani, arXiv 2608.18061 (2026-08)이다. 초록을 보면 학습자 대 자연의 zero-sum 게임으로 Bayes 갱신과 지수 가중 regret을 설명하는 논문이다. 지배나 grain 조건, 안장 간극(saddle gap) 경계는 없다(**[초록]**).

---

## 1. 핵심 발견 (요약)

1. **에너지·계수 기법은 경제학 평판(reputation) 문헌에 명시적으로 있다.** 이것이 이번 확장 감사의 가장 큰 발견이다. v0.1 감사와 원고 Rem 4.3은 이 기법을 Hutter와 Blackwell–Dubins에만 귀속했다.
   - **Gossner 2011 Lemma 3–5 [원문]**: 지배(grain) ⇒ 전체 KL ≤ −ln μ(ω). 연쇄 법칙(chain rule)으로 기대 1단계 예측 KL의 합 = 전체 KL ≤ −ln μ(ω). 할인 판본은 d^δ ≤ −(1−δ) ln μ(ω).
   - 같은 논문 §3.2.1 [원문]: Fudenberg–Levine 1992는 "δ와 무관한 K"로 오예측 기간 수를 묶었지만 명시적 수렴 속도는 주지 않았다고 Gossner가 지적한다. Gossner의 식 (5)는 명시적이다.
   - 이 구조(dominance ⇒ chain-rule KL 합 ≤ log(1/w) ⇒ Pinsker ⇒ "간극 η를 넘는 기간의 기대 개수 ≤ C·log(1/w)/η²")는 Thm 4.1, Thm 4.4, Prop 5.3, Thm 7.1, Cor 7.2(i)의 증명 골격 (L3)과 같다.
2. **에너지 형태(제곱합 ≤ C·ln w⁻¹)도 이미 있다.** Hutter 2003 Thm 4(i) [원문]: Σₜ E[(l^Λξ − l^Λμ)²] ≤ 2 ln w_μ⁻¹. 다만 예측자의 행동이 환경에 영향을 주지 않는 수동 예측 설정이다.
3. **우리 진술에서 선행 문헌에 없는 부분**은 다음 셋이다.
   - (a) 할인된 *능동* 의사결정자의 연속 가치 오차 D(h)를 시뮬레이션 재귀 D ≤ d + δ·E[D(child)]로 묶는 단계
   - (b) on-path ε-최적성을 국소 간극 부등식으로 바꾸는 단계 (임계 상대, 안장 간극)
   - (c) 두 Bayes 플레이어 모두 학습하는 상수합 게임에서 실현 단계 안장 간극의 에너지 경계와 그 차수 하한

   셋 다 표준 기법의 **조합**이다. 그러므로 Thm 4.4와 Thm 7.1의 판정은 **PARTIALLY KNOWN**이다. "standard technique; not yet audited"가 아니다.
4. **ε=b/2 경계(Thm 5.2–5.6, 진리표)** 에 대응하는 선행 진술은 찾지 못했다. **NEW**다. 다만 Thm 5.2는 Prop 5.3(i)을 w=1에 적용하면 한 줄로 나오는 **내부 따름정리**다.
5. **Nachbar 1997 전문은 v0.1 판정을 바꾸지 않는다.** 원고에 넣을 만한 두 군데는 p.282 fn.9–10과 p.285의 Matching Pennies 예다(§4). **Jordan 1993 전문은 여전히 미확보**다. 2차 요약상 v0.1 판정을 바꿀 근거는 없다. 다만 원고 서술은 "근시적(myopic) 플레이어"로 좁혀야 한다.
6. **REDTEAM MINOR-9의 서지 오류.** MINOR-9는 "Leike–Hutter 2014/15 ([LH14] in WHLT) for the existence of optimal policies"라고 적었다. 그러나 WHLT의 **[LH14]는 Lattimore–Hutter, "General time consistent discounting", TCS 519 (2014) 140–154**다(로컬 whlt_v1.txt l.1516–1517, l.757 "nonempty by [LH14]"). Leike–Hutter는 [LH15](COLT 2015)이고, WHLT §7(l.866–867)에서 Bayes 수렴이 어렵다는 근거로 인용된다. 최적 정책 존재에는 LH14를 인용해야 한다.

---

## 2. 결과별 대조

### 2.1 Thm 4.4 (fair response, stopping-time energy; `fair_response`, `stopping_energy`)

**진술(요지).**
- (i) 지배 상수 w인 사전 아래에서, **모든** 행 정책 π와 모든 k에 대해 E Σ_{t<k} D(H_t)² ≤ log(1/w)/(2b).
- (ii) ν=C_{1/2}이고 π가 on-path ε-최적이면 E Σ [b·z − ε]₊² ≤ (b²+b⁻¹) log(1/w). 여기서 z = |ν(1|h) − ½|.
- (iii) ε=0이면 E Σ (ν(1|H)−½)² ≤ (1+b⁻³) log(1/w).

**가장 가까운 선행 명제.**
1. Gossner 2011 Lemma 4–5 (pp.1636–1637) [원문]:
   - Lemma 4: d(P^{2n}_{ωσ} ‖ P^{2n}_σ) ≤ −ln μ(ω).
   - Lemma 5: 할인 예측 오차 합 d^δ_{ωσ} := (1−δ) Σ_t δ^{t−1} E[d(p₂ωσ(h) ‖ p₂σ(h))] ≤ −(1−δ) ln μ(ω).
   - 증명은 연쇄 법칙과 Lemma 3(혼합 Q=εP+(1−ε)P′ ⇒ d(P‖Q) ≤ −ln ε)이다.
2. Hutter 2003 Thm 1 [원문]: Dₙ = Σ E[d_t] ≤ ln w_μ⁻¹. Thm 4(i): 순간 손실 차이의 제곱합 ≤ 2 ln w_μ⁻¹.
3. Leike 2016 Lemma 4.17 [원문]: |V^{π₁}_{ν₁,m} − V^{π₂}_{ν₂,m}| ≤ D_{m−1}(ν₁^{π₁}, ν₂^{π₂} | æ<t). 가치 차이를 미래 궤적의 TV로 묶는다.
4. Leike 2016 Thm 4.19 / Cor 4.20 [원문]: on-policy 가치 수렴 V_ξ^π − V_μ^π → 0 (μ^π-a.s.). **속도는 없다.** Leike는 이를 Hutter 2005 Thm 5.36(평균 수렴)의 강화로 소개한다.

**유도 시도.** (i)은 다음 세 단계로 거의 기계적으로 나온다.
- D(h) ≤ Σ_j δ^j·E[d(H_{t+j})] (재귀, 또는 Leike Lemma 4.17을 한 단계씩 적용)
- Cauchy–Schwarz로 D² ≤ (1/b)·Σ_j δ^j·E[d²]
- 합을 바꾸고 E Σ d² ≤ log(1/w)/2 (Hutter Thm 1 + Pinsker, 또는 Gossner Lemma 4 + Pinsker)를 대입

이렇게 하면 (1/b)·(1/b)·log(1/w)/2가 나오는데, 이것은 v0.1의 log(1/w)/(2b²)다. 원고 (i)의 개선 상수 1/(2b)는 "stopping-time" 논증에서 온다. 대응하는 선행 진술은 찾지 못했다.

(ii)와 (iii)은 임계 상대 C_{1/2}의 구조(비동률이면 상대가 결정적)와 on-path ε-최적성을 결합한 국소 부등식에 (i)과 (L3)을 대입한 것이다. 이 국소 부등식은 게임 특유의 단계이고, 선행 문헌에서 찾지 못했다.

**판정: PARTIALLY KNOWN.**
- (i)의 형태(가치 오차의 제곱합 ≤ C·log(1/w), 정책에 대해 균일)는 Hutter 2003 Thm 4(i)(수동 예측)와 Gossner 2011 Lemma 5(할인 예측 오차)의 직계다. 능동 할인 가치로 옮기는 단계는 Leike Lemma 4.17 + Cauchy–Schwarz로 표준적이다.
- 1/(2b) 상수와 (ii)·(iii)의 "상대가 공정한 동전으로 끌려간다"는 진술은 선행 문헌에서 찾지 못했다.
- 원고에는 "(i) is a discounted-value form of standard KL-chain-rule bounds [Hut03, Thm 4; Gos11, Lemma 4–5]; (ii)–(iii) are new in this setting"으로 적는다.
- Leike Cor 4.20이 a.s. 수렴만 주고 속도를 주지 않는다는 점은 대비로 인용할 가치가 있다. Leike 2016 §5도 일반 설정에서는 regret 경계나 PAC 속도가 불가능하다고 적는다. 우리 경계는 on-policy 가치 오차에 대한 것이라 이와 모순되지 않는다.

### 2.2 Cor 4.5 (a.s. fair response) — 참고

**판정: IMPLIED BY** [KL93 / Blackwell–Dubins merging + Thm 4.4의 국소 부등식]. Cor 4.2(v0.1에서 따름정리 판정)와 같은 구조다. Lean의 path-measure 형식화가 기여다.

### 2.3 Cor 4.6 (개선 상수 (b²+b⁻¹)/(b/2−ε)²; \stP)

**진술.** S_k ≤ log(1/w)·(b²+b⁻¹)/(b/2−ε)².

**가장 가까운 선행 명제.**
- 내부적으로는 Thm 4.4(ii) + "비동률이면 z=½"(`fg_corollaries`(a))의 두 줄 조합이다.
- 외부적으로 가장 가까운 것은 다음과 같다.
  - Gossner 2011 / Fudenberg–Levine 1992: 오예측 기간 수의 기대값 ≤ −2 log μ/ε². Gossner 식과 MIT·Northwestern 강의노트의 정리 형태다. Pei(2021) 강의노트에 **[2차]**로 T(ε,ω) = ⌈−2 log π(ω)/ε²⌉가 있다.
  - Leike 2016 Thm 3.48 [원문]: 이진 예측에서 참 확률이 ½에서 ε 이상 떨어져 있으면 E[E^Q_t − E^P_t] ≤ KL_t(P,Q)/ε. **1/ε 차수**로 우리 1/g²보다 낫다. 다만 수동 예측이다.

**판정: IMPLIED BY** [Thm 4.4(ii)] (내부 따름정리). 형태 자체(비동률 횟수 ≤ C·log(1/w)/g²)는 **PARTIALLY KNOWN**이다(Gossner 2011, FL92). v0.1 감사는 Thm 4.1 계수 경계를 "강화(명시 상수, 점유 횟수)"로 판정했다. 그중 "점유 횟수 형태가 새롭다"는 부분은 **철회해야 한다**. 평판 문헌은 이미 기대 *기간 수*를 log(1/μ)/ε²로 묶는다. 새로운 것은 능동 할인 가치를 거친 상수 (b²+b⁻¹)와, 이 게임에서 "비동률"이 국소 손실 간극 b/2를 갖는다는 연결뿐이다.

**v0.1 판정 수정 권고(Thm 4.1).** "quantitative strengthening" → "**PARTIALLY KNOWN**: explicit-constant instance of the Fudenberg–Levine/Gossner count bound for a discounted active learner". Rem 4.3의 기법 출처에 [Gos11]과 [FL92]를 추가한다.

### 2.4 Thm 5.2 (E1: ε=b/2, w=1 ⇒ S_k=0, π=½ on jointly supported histories)

**가장 가까운 선행 명제.** 없음. 가장 가까운 것은 LTF16 Ex 27(dogmatic prior)이지만, 원인이 다르다(v0.1 §2.4).

**유도 시도.** Prop 5.3(i)에 w=1을 넣으면 우변이 0이다. 비동률 h에서는 [b(½+|p−½|) − b/2]₊ = b|p−½| > 0이므로 기대값 안에서 NT·|p−½| = 0이다. 따라서 결론이 나온다. Prop 5.3(i)도 Thm 4.1과 같은 (L2)–(L4) 기법이다.

**판정: NEW (초등적), Prop 5.3(i)의 내부 따름정리.** 문헌에는 "정확한 사전 아래에서 허용 오차가 정확히 경계값일 때 동률이 유지된다"는 진술이 없다. 증명이 한 줄임을 원고에 밝힌다. Theorem 대신 Corollary로 내리는 것도 고려할 만하다. 디렉티브의 "A corollary must be called a corollary" 규칙에 해당한다.

### 2.5 Prop 5.3 (tilt energy)

**판정: PARTIALLY KNOWN.** 기법은 Thm 4.1, 4.4와 같다(§2.1의 Gossner / Hutter 계열). 경계에서 "기울기 *크기*는 제곱합 가능하지만 *개수*는 무한할 수 있다"는 대비(Thm 5.4와 짝)는 선행 문헌에서 찾지 못했다. 이 대비가 기여다.

### 2.6 Thm 5.4 (E2), Thm 5.5 (E+), Prop 5.6 (E2mono)

**진술.** ε=b/2(또는 ε≥b/2)이고 0<w<1이면, 전역 ε-최적인 π와 지배하는 사전을 갖지만 비동률이 무한히 많은 깊이에서 나오는 증인(witness)이 있다. 그중 한 증인에서는 S_k ≥ c·k/log(k+2)다.

**가장 가까운 선행 명제.**
- Hutter 2003은 "[Hut02a] shows loss bounds are tight"라고만 말한다 [원문, 결론부]. 이는 예측 손실 경계의 일반적 tightness다.
- Leike 2016 Ex 3.47 [원문]: 균등 측도에서 동률 예측자 둘의 regret 차가 √t로 커진다. 이 예도 **정확히 ½인 동률 지점**에서 최악이 나온다는 점에서 같은 정신이다. 그러나 수동 예측이고, ε-최적성 경계 문제가 아니다.
- 경계 허용 오차 ε=b/2에서의 행동을 다룬 게임·RL 문헌은 찾지 못했다.

**판정: NEW.** 명시적 구성(외부 증인)이다. 원고가 이미 "반사 구성의 인스턴스가 아니다"라고 제한한 것은 정확하다. 원고에 Leike Ex 3.47을 "ties at ½ are where Bayes regret bounds are worst" 대비로 인용하는 것도 고려할 만하다(선택).

### 2.7 진리표 (Table 2)

**판정: NEW (조합).**
- 칸마다 출처는 내부 정리들이다.
- 좌상단 칸(ε<b/2, w=1 ⇒ S_k=0)은 Thm 4.1에서 log 1 = 0을 넣은 것이다.
- 우하단 칸은 Prop 5.6이다.
- "b/2가 w<1에서 수평선 균일 계수 경계의 정확한 문턱"이라는 문장은 위 결과들의 조합이다. 이 문턱을 다룬 선행 진술은 없다.

### 2.8 Thm 7.1 (상호 학습, 에너지 경계 2(b²+b⁻¹) log(1/(w₁w₂)))

**진술.** 유한 상수합 게임에서 상호 지배 상수가 w₁, w₂이고 각자 on-path εᵢ-최적이면 다음이 성립한다.

E Σ_{t<k} [b·g(H_t) − ε₁ − ε₂]₊² ≤ 2(b²+b⁻¹)·log(1/(w₁w₂))

여기서 g는 실현 단계 안장 간극이다.

**가장 가까운 선행 명제.**
1. KL93 (Econometrica 61:1019–1045): grain of truth(절대 연속) ⇒ 결국 ε-Nash에 가까운 플레이. 질적·점근적이다.
2. Sandroni 1998 [원문 WP판 초록·서론]:
   - KL93의 절대 연속은 충분조건이지 필요조건이 아니다.
   - "almost absolute continuity"는 Bayes 갱신이 결국 Nash로 가기 위한 **필요충분조건**이다.
   - 절대 연속은 Nash와 점근적으로 일치하는 어떤 관측 가능 행동도 배제하지 않는다.
   - 질적이고, 속도는 없다.
3. Kalai–Lehrer 1994 [초록; 2차 Leike 2016 Thm 3.31/3.33]: 약한·강한 병합(merging)의 정의와 충분조건(likelihood ratio Y_{t+1}/Y_t → 1 ⇒ 약한 병합). 질적이다.
4. Gossner 2011 Lemma 4–5 [원문]: 한 학습자 쪽 예측 오차의 KL 합 ≤ −ln μ. 상대가 고정 유형(commitment type)인 평판 모형이며, 양쪽이 모두 학습하는 설정이 아니다.
5. Gossner–Tomala 2008 [초록]: n기까지 조건부 확률 간 평균 거리를 n기 주변분포의 상대 엔트로피 함수로 묶고, 순차 의사결정에서 학습 비용에 적용한다. 본문은 미확인이므로 **UNVERIFIED**다. 순차 의사결정의 학습 비용 경계라는 점에서 Thm 4.4(i)·7.1과 가장 가까울 가능성이 있다. **저널 제출 전 본문 대조 필수.**
6. Ryabko–Hutter 2008 [초록]: 임의 의존 반응 환경에서 최선의 점근 평균 보상을 얻는 에이전트가 존재할 충분조건. 점근적이고, 속도는 없다.
7. Leike–Hutter 2015 COLT와 WHLT §7 l.866–867 [원문]: 일반 클래스에서 Bayes 수렴은 어렵거나 불가능하다. 주된 장애는 탐색을 너무 위험하다고 믿는 것이다. 우리 정리는 on-path 안장 간극에 대한 것이라 이 장애를 우회한다. 상수합 구조 덕분에 탐색 없이도 단계 간극이 예측 오차로 묶인다.

**유도 시도.**
- 각 플레이어에 Thm 4.4형 에너지 경계를 따로 적용한다(Gossner Lemma 4를 플레이어별로 적용한 것과 같다).
- 상수합 구조에서 g(h) ≤ (행 플레이어의 국소 결손 + 열 플레이어의 국소 결손)/b 형태의 국소 부등식을 얻는다.
- (x+y)² ≤ 2(x²+y²)를 쓰면 log(1/w₁) + log(1/w₂) = log(1/(w₁w₂))와 계수 2가 나온다.

이 유도는 원고 증명과 같다. 국소 부등식 단계만 게임 특유이고, 나머지는 표준이다.

**판정: PARTIALLY KNOWN.**
- 질적 결론(Cor 7.2(ii), g(H_n)→0 a.s.)은 KL93 병합 + 국소 부등식의 따름정리로 읽는 것이 안전하다. 판정은 **IMPLIED BY** [KL93 + 국소 간극 부등식]이며, v0.1의 Cor 4.2와 같은 처리다.
  - 주의: KL93의 결론(반복 게임의 ε-Nash 근접)에서 "단계 안장 간극 → 0"으로 가는 단계는 상수합 구조를 쓰므로 KL93만으로 즉시 나오지는 않는다. 이 단계는 원고의 국소 부등식이 제공한다.
- 정량 경계 2(b²+b⁻¹) log(1/(w₁w₂))와 상호 지배 상수 곱의 형태는 찾지 못했다. 기법은 Gossner 2011 / Hutter 2003 계열의 표준이다.
- 원고 §8 "Merging and mutual learning" 문단의 "We have not checked them against the literature on rates of merging"은 "explicit-rate analogues exist for one-sided learning in reputation models [Gos11, FL92] and for passive prediction [Hut03]; we found no two-sided statement for constant-sum games"로 바꿀 수 있다.

### 2.9 Cor 7.2 (counts, a.s.)

- (i) η-초과 횟수 ≤ 2(b²+b⁻²) log(1/(w₁w₂))/(bη)²: Thm 7.1의 Markov 부등식 따름정리다(내부). 형태는 FL92/Gossner와 같은 계열로, **PARTIALLY KNOWN**이다.
- (ii) a.s. 수렴: **IMPLIED BY** [KL93 / Blackwell–Dubins merging + 국소 부등식] (§2.8).

### 2.10 Thm 7.3 (하한족, 에너지 = b²·min(k,N), w₁=w₂=4^{−N})

**가장 가까운 선행 명제.** Hutter 2003 결론부 [원문]: "[Hut02a] … there are M and µ and weights such that the derived loss bounds are tight". 예측 손실 경계가 일반적으로 개선 불가능하다는 진술이다. 게임에서 상호 학습 에너지의 log(1/(w₁w₂)) 차수 하한은 찾지 못했다.

**판정: NEW (초등적 구성).** log(1/(w₁w₂)) 의존이 고정 δ에서 차수상 빡빡(tight)하다는 것을 보인다. δ에 대한 결합 의존은 빡빡하지 않다고 원고가 이미 밝혔고, 이는 정확하다.

---

## 3. 요약표 (원고 Table 3, `tab:audit` 갱신안)

| 결과 | 가장 가까운 선행 (확인 수준) | 판정 |
|---|---|---|
| Thm 4.1 계수 경계 (v0.1 재판정) | FL92 (2차) / Gossner 2011 Lemma 4–5 (원문); Hutter 2003 Thm 1, 4 (원문) | **PARTIALLY KNOWN** (v0.1 "강화"에서 하향: 점유 횟수 형태는 기존) |
| Thm 4.4 (i) | Hutter 2003 Thm 4(i); Gossner 2011 Lemma 5; Leike 2016 Lemma 4.17, Cor 4.20 (모두 원문) | **PARTIALLY KNOWN** (1/(2b) 상수는 새로움) |
| Thm 4.4 (ii)(iii) | 같은 기법; 게임 특유 국소 부등식은 없음 | **PARTIALLY KNOWN** (진술은 새로움, 기법은 표준) |
| Cor 4.5 | KL93 / BD62 병합 | **IMPLIED BY** (+국소 부등식) |
| Cor 4.6 | Thm 4.4(ii) (내부); FL92 / Gossner 계수 형태 | **IMPLIED BY** Thm 4.4(ii) |
| Thm 5.2 (E1) | 없음 | **NEW (초등적)**; Prop 5.3(i)의 내부 따름정리 |
| Prop 5.3 | Thm 4.1과 같은 기법 | **PARTIALLY KNOWN** (크기 대 개수 대비는 새로움) |
| Thm 5.4, 5.5, Prop 5.6 | 없음 (Leike Ex 3.47은 정신만 유사) | **NEW** |
| 진리표 | 내부 조합 | **NEW (조합)** |
| Thm 7.1 | KL93, San98, KL94 (질적); Gossner 2011, Hutter 2003 (기법); Gossner–Tomala 2008 (UNVERIFIED 본문) | **PARTIALLY KNOWN** |
| Cor 7.2 (i) / (ii) | Thm 7.1 + Markov / KL93 + 국소 부등식 | 내부 따름정리 / **IMPLIED BY** |
| Thm 7.3 | Hutter 2003의 일반 tightness 언급 | **NEW (초등적)** |

**KNOWN 판정은 없다.** IMPLIED BY 판정은 Cor 4.5, Cor 4.6, Cor 7.2(ii), 그리고 내부 따름정리인 Thm 5.2 넷이다.

---

## 4. Nachbar 1997과 Jordan 1993 전문: v0.1 판정에 미치는 영향

### 4.1 Nachbar 1997 (원문 확인)

- **p.282 본문:** "if a nonpure strategy is a best response to some belief, then so is every pure strategy in its support." fn.9는 할인 무한 반복 게임에서도 이것이 성립한다는 증명을 Appendix에 둔다. 이 사실 때문에 Theorem이 "permits pure strategies" 조건(neutrality 5번) 아래 혼합 전략까지 확장된다.
  - v0.1 판정 "A1은 purity와 직교"를 **지지한다**. A1의 최적 정책은 동률에서만 섞으므로 이 사실과 양립한다.
  - Nachbar 정리가 막는 것은 *클래스*가 순수 전략을 허용할 때다. 반사 클래스는 그 조건을 위반한다(WHLT §8).
- **p.282 fn.10:** 무작위화에 대한 엄격한 선호(strict preference for randomization)를 허용하면 부정적 결과가 뒤집히는지는 "will not be pursued here"다. 우리 결과는 엄격한 선호가 아니라 정확 무차별로 섞는 경우다. 관계 없음.
- **pp.284–285 Matching Pennies 예:** conventional set {50:50, H, T}에서 ex ante ε-최적 플레이어는 "will strictly prefer either H or T to 50:50 … unless his prior happens to put exactly equal weight on H or T. In the latter case, the player will be indifferent." 여기서 정확 무차별은 **사전의 칼날(knife-edge) 경우**다.
  - 우리 A1/A3의 대비점("섭동 없는 가산 반사 사전에서는 정확 무차별이 *강제*된다")을 Nachbar 자신의 예로 보여 주는 문장이다.
  - **원고 §8 "Indifference as obstacle versus as necessity" 문단에 [Nac97, p.285]로 인용할 것을 권고한다.**
- **p.287:** Jordan 1993을 fictitious play의 결합 빈도 불일치와 비수렴의 출처로 인용한다(Fudenberg–Kreps 1993, Young 1993과 함께).
- **p.302 Remark 7:** Prop 5(무작위 TM)가 인내심 있는 플레이어로 확장되는지는 "not known"이다. 단 Matching Pennies에서는 "does extend"라고 하며 증명은 없다. 이것은 v0.1 감사와 무관하다(이전 T2+ 감사에서 다룸).
- **결론: v0.1의 A1 NEW, A2 NEW, "Nachbar를 우회·반박한다고 쓰지 않는다" 규칙은 모두 유지한다.**

### 4.2 Jordan 1993 (전문 미확보)

- 시도한 곳: ScienceDirect(403), Unpaywall(OA 위치 없음, closed), Semantic Scholar(초록 비공개), IDEAS(초록 없음), Penn State Pure(403).
- 2차 근거:
  - FY01 (PMC 전문): "Following Jordan, we claim that the probability is zero that the above equation will be satisfied." 그리고 "Jordan was the first to employ this kind of argument to show that **myopic** players effectively cannot learn mixed equilibria."
  - Nachbar 1997 p.287: 2×2 fictitious play에서 결합 빈도가 Nash와 어긋남, 그리고 비수렴.
- **영향:** v0.1 판정은 바뀌지 않는다. 다만 원고 §8의 "Foster and Young and Jordan use … as an obstacle: under payoff perturbations exact indifference has probability zero"는 Jordan에 대해서는 **"for myopic players"**로 한정해야 정확하다. Jordan 1993의 세 문제가 정확히 무엇인지는 여전히 **UNVERIFIED**다. 원고에서 Jordan 1993의 특정 정리나 명제를 인용하지 않는다.

### 4.3 v0.1 판정 중 바뀌는 것

- **Thm 4.1 정량 계수 경계: "강화" → PARTIALLY KNOWN** (§2.3). 이유는 Gossner 2011 / FL92가 기대 오예측 *기간 수*를 log(1/μ)/ε²로 이미 묶기 때문이다. 이 하향은 Nachbar나 Jordan 때문이 아니라 이번 평판 문헌 확인 때문이다.
- 그 밖의 v0.1 판정(A1, A2 NEW; Cor 4.2 corollary; Thm 5.1 NEW 초등적; OLCOND corollary; DETCAP·KLMERGE standard)은 유지한다.
  - DETCAP의 "표준 보조정리" 판정은 Leike 2016 Ex 3.46 [원문]으로 더 굳어진다: 결정적 P를 지배하면 기대 오예측 ≤ −2 ln c_P, 오예측 횟수 ≤ −log c_P.

---

## 5. 원고 반영 규칙 (추가)

1. Rem 4.3과 §8의 기법 출처를 [BD62, Hut05]에서 **[BD62, Hut03 Thm 1 & 4, Gos11 Lemma 3–5, FL92]**로 넓힌다. "occupation count rather than last-error time"을 새로움으로 주장하지 않는다.
2. Thm 4.4와 Thm 7.1은 "standard technique; not yet audited"를 "explicit-constant discounted/two-sided analogue of [Hut03, Gos11]; partially known"으로 바꾼다.
3. Cor 4.5와 Cor 7.2(ii)는 Cor 4.2처럼 "also follows from merging [KL93] plus the local inequality"로 표기한다.
4. Thm 5.2가 Prop 5.3(i)에서 한 줄로 나온다는 점을 밝힌다.
5. §8 "Indifference" 문단: Jordan을 "myopic"으로 한정하고, [Nac97, p.285]의 칼날 무차별 예와 [Har73], [FK93]을 추가한다.
6. 최적 정책의 존재(§2.2, WHLT Thm 18 인용 부근)에는 **[LH14] = Lattimore–Hutter 2014**를 인용한다. MINOR-9의 "Leike–Hutter 2014"는 잘못된 귀속이다.
7. Gossner–Tomala 2008 본문은 저널 제출 전에 반드시 읽는다. 순차 의사결정 학습 비용에 대한 엔트로피 경계로, Thm 4.4(i)와 가장 가까울 수 있다.

---

## 6. Bibliography additions

양식: "A. Author, Title, Journal Vol (Year), pages." 확인 출처와 원고 인용 위치를 함께 적는다. 확인하지 못한 항목은 UNVERIFIED로 표시한다.

### 6.1 새로 추가할 항목

- **[Gos11]** O. Gossner, Simple bounds on the value of a reputation, Econometrica 79 (2011), no. 5, 1627–1641.
  - 확인: 출판본 PDF 표지 [원문].
  - 인용 위치: Rem 4.3(기법), Thm 4.1 증명 (L3), Thm 4.4 뒤 문단, §7 Thm 7.1 뒤, §8 "Merging and mutual learning", Table 3의 Thm 4.1, 4.4, 7.1 행.
- **[FL92]** D. Fudenberg and D. K. Levine, Maintaining a reputation when strategies are imperfectly observed, Rev. Econom. Stud. 59 (1992), no. 3, 561–579.
  - 확인: Gossner 2011 참고문헌 [원문] + Crossref(issue 3, 시작 p.561).
  - 인용 위치: Rem 4.3과 §8(δ와 무관한 오예측 기간 수 경계의 원조).
- **[Har73]** J. C. Harsanyi, Games with randomly disturbed payoffs: A new rationale for mixed-strategy equilibrium points, Internat. J. Game Theory 2 (1973), no. 1, 1–23.
  - 확인: Crossref.
  - 인용 위치: §8 "Indifference as obstacle versus as necessity"(purification).
- **[FK93]** D. Fudenberg and D. M. Kreps, Learning mixed equilibria, Games Econom. Behav. 5 (1993), no. 3, 320–367.
  - 확인: Crossref + 출판사 초록. 초록에 "convergence is natural when the stage game is perturbed in the manner of Harsanyi's purification theorem"이 있다.
  - 인용 위치: §8 "Indifference" 문단. 선택 항목이지만 Har73과 짝으로 권장한다.
- **[Kal]** O. Kallenberg, Foundations of Modern Probability, 3rd ed., Probability Theory and Stochastic Modelling, Springer, 2021.
  - 확인: Crossref(DOI 10.1007/978-3-030-61871-1). 2판은 Probability and Its Applications, Springer, 2002.
  - Ionescu–Tulcea 정리의 정리 번호는 **UNVERIFIED**다. 번호 없이 인용하거나, 책을 대조한 뒤 번호를 붙인다.
  - 인용 위치: Cor 4.2 뒤 "The law of infinite play is the Ionescu–Tulcea measure" 문장.
- **[Pin64]** M. S. Pinsker, Information and Information Stability of Random Variables and Processes, Holden-Day, San Francisco, 1964.
  - 확인: Gossner 2011 참고문헌 [원문], Crossref 서평 레코드(1964).
  - 인용 위치: Thm 4.1 증명 (L3) "binary Pinsker", §7 "n-outcome Pinsker".
- **[CK11]** (Pin64 대안 또는 병기) I. Csiszár and J. Körner, Information Theory: Coding Theorems for Discrete Memoryless Systems, 2nd ed., Cambridge University Press, 2011.
  - 확인: Crossref(DOI 10.1017/cbo9780511921889, edition 2, 2011-06-30).
  - 인용 위치: [Pin64]와 같다.
- **[dMU21]** L. de Moura and S. Ullrich, The Lean 4 theorem prover and programming language, in: Automated Deduction – CADE 28, Lecture Notes in Comput. Sci., Springer, 2021, pp. 625–635.
  - 확인: Crossref(DOI 10.1007/978-3-030-79876-5_37).
  - LNCS 권호(12699로 알려짐)는 **UNVERIFIED**다. Springer 페이지 접근 실패.
  - 인용 위치: 초록 아래 status tag 정의("a Lean 4 declaration"), §9 Lean verification 첫 문단.
- **[LH14]** T. Lattimore and M. Hutter, General time consistent discounting, Theoret. Comput. Sci. 519 (2014), 140–154.
  - 확인: Crossref + WHLT 참고문헌 [원문].
  - 인용 위치: §2.2 Optimality and reachability, WHLT Thm 18을 인용하는 문장. 최적 정책 집합이 비어 있지 않다는 근거로, WHLT l.757 "nonempty by [LH14]"와 같다.
- **[LH15]** J. Leike and M. Hutter, Bad universal priors and notions of optimality, in: Proc. 28th Conf. on Learning Theory (COLT 2015), Proc. Mach. Learn. Res. 40 (2015), 1244–1259.
  - 확인: PMLR 페이지 [원문].
  - 인용 위치: §8 "Merging and mutual learning". 일반 클래스에서 Bayes 수렴이 어렵다는 근거로 인용하고, 우리 on-path 경계가 그 장애와 다른 대상임을 밝힌다.
- **[Lei16]** J. Leike, Nonparametric General Reinforcement Learning, PhD thesis, Australian National University, 2016; arXiv:1611.08944.
  - 확인: arXiv PDF [원문].
  - 인용 위치: Thm 4.4 뒤. Lemma 4.17은 가치 차이 ≤ TV이고, Thm 4.19 / Cor 4.20은 속도 없는 on-policy 가치 수렴이다. 대비로 인용한다.
- **[RH08]** D. Ryabko and M. Hutter, On the possibility of learning in reactive environments with arbitrary dependence, Theoret. Comput. Sci. 405 (2008), no. 3, 274–284.
  - 확인: Crossref.
  - 인용 위치: §8 "Merging and mutual learning". 점근 결과의 예로 짧게 인용한다(선택).
- **[GT08]** O. Gossner and T. Tomala, Entropy bounds on Bayesian learning, J. Math. Econom. 44 (2008), no. 1, 24–32.
  - 확인: Crossref + IDEAS. 본문 내용은 **UNVERIFIED**.
  - 인용 위치: §8 "Merging and mutual learning". 본문 확인 전에는 초록 수준 서술만 쓴다.
- **[Sor99]** S. Sorin, Merging, reputation, and repeated games with incomplete information, Games Econom. Behav. 29 (1999), no. 1–2, 274–308.
  - 확인: Crossref. 내용은 2차 자료만 봤다.
  - 인용 위치: 선택. Rem 4.3에서 병합을 이용한 평판 경계로 인용할 수 있다.

### 6.2 이미 bibitem이 있으나 TODO가 남은 항목 (현재 tex에 맞춘 수정값)

- **[KL94]** E. Kalai and E. Lehrer, Weak and strong merging of opinions, J. Math. Econom. 23 (1994), no. 1, 73–86.
  - 확인: Crossref + IDEAS. 쪽수가 TODO였다.
  - 인용 위치: Rem 4.3(병합 개념), §8 "Merging and mutual learning".
- **[San98]** A. Sandroni, Necessary and sufficient conditions for convergence to Nash equilibrium: The almost absolute continuity hypothesis, Games Econom. Behav. 22 (1998), no. 1, 121–147.
  - 확인: Crossref(저자 Alvaro Sandroni) + IDEAS. 내용은 WP판 초록과 서론 [원문].
  - 인용 위치: §8 "Merging and mutual learning". 우리 지배 가정은 KL93 절대 연속보다 강하고, San98이 보인 필요충분조건(almost absolute continuity)보다도 훨씬 강하다. 대신 정량 경계를 준다. 이 대비를 한 문장으로 적는다.
- **[Car19]** M. Carneiro, Formalizing computability theory via partial recursive functions, in: 10th International Conference on Interactive Theorem Proving (ITP 2019), Leibniz Int. Proc. Inform. (LIPIcs) 141 (2019), 12:1–12:17.
  - 확인: Dagstuhl DROPS 페이지(DOI 10.4230/LIPIcs.ITP.2019.12) [원문 메타].
  - 인용 위치: §6.3 machine model, `Nat.Partrec.Code` 문장(이미 인용됨).
- **[Nor22]** T. W. L. Norman, The possibility of Bayesian learning in repeated games, Games Econom. Behav. 136 (2022), 142–152.
  - 확인: Crossref(DOI 10.1016/j.geb.2022.09.002). NIT-6의 TODO를 해소한다.
- **[Hut03]**: 현재 tex 값이 맞다. 호수까지 적으려면 "49 (2003), no. 8, 2061–2067"로 한다(Crossref).
  - 인용 위치 추가: Rem 4.3과 Thm 4.4 뒤에 Thm 1과 Thm 4(i)를 핀 인용한다.
- **[Nac97]**: 서지값은 맞다. 출판본 표지는 "pp. 275-309"다. §8 Indifference 문단에 p.282 fn.9와 p.285 핀 인용을 추가한다.
- **[Jor93]**: 서지값은 맞다(Crossref). 본문 미확인이므로 특정 명제 인용을 금지한다. "myopic" 한정을 추가한다.

### 6.3 MINOR-9 항목별 처리 결과

| MINOR-9 항목 | 처리 |
|---|---|
| Kallenberg | [Kal] 추가. 정리 번호 UNVERIFIED |
| Pinsker 1964 / Csiszár–Körner | [Pin64], [CK11] 추가. 둘 다 확인됨 |
| de Moura–Ullrich CADE 2021 | [dMU21] 추가. LNCS 권호 UNVERIFIED |
| Carneiro ITP 2019 | [Car19] 보완 (LIPIcs 141, 12:1–12:17) |
| "Leike–Hutter 2014/15 ([LH14] in WHLT)" | **귀속 오류**. [LH14] = Lattimore–Hutter 2014 (존재성), [LH15] = Leike–Hutter COLT 2015 (수렴의 어려움). 둘 다 추가 |
| Kalai–Lehrer 1994 | [KL94] 쪽수 보완 (73–86) |
| Sandroni 1998 | [San98] 보완 (22(1), 121–147), 내용 확인(WP판) |
| Harsanyi 1973 | [Har73] 추가 |
| (MINOR-9 밖, 이번 감사로 필요해짐) | [Gos11], [FL92] **필수**; [Lei16], [GT08], [FK93], [RH08], [Sor99] 권장 또는 선택 |

---

## 7. 미확인 사항 (정직 기록)

- **Jordan 1993 전문**: 여전히 미확보(closed access, OA 사본 없음). 2차 요약에만 의존했다.
- **Gossner–Tomala 2008 본문**: 미확인. Thm 4.4(i)·7.1의 선점 위험이 가장 큰 남은 항목이다. 위험도는 **중간**으로 기록한다.
- **Kalai–Lehrer 1994, Sorin 1999, Fudenberg–Levine 1992 본문**: 미확인(초록 또는 2차 자료). 셋 다 질적이거나 한쪽 학습 설정으로 요약되므로 판정을 바꿀 가능성은 낮다.
- **Kallenberg의 Ionescu–Tulcea 정리 번호**와 **CADE 28 LNCS 권호**: UNVERIFIED.
- **Hutter 2005 Thm 5.36**: Leike 2016의 요약(평균 수렴, Bayes 혼합 한정)에만 의존했다.
- 경제학의 "Bayesian learning rate in zero-sum repeated games" 계열은 표본 검색만 했다. Thm 7.1 정량 형태의 선점 가능성은 **낮음~중간**으로 기록한다.
