# Paper 3 선행연구 감사 (closest-prior-work audit) — v1, 2026-12-13

디렉티브 요구 항목(원문): *"Search prior work for exact range, tie forcing, diagonal policies, diversity, purification and prediction of rational play. Compare theorem by theorem with Nachbar 1997/2005, Foster–Young 2001, FTC 2015, LTF 2016, WHLT 2025 §8 and later versions/citations. Record the closest proposition and a derivation attempt. A corollary must be called a corollary."*

이 문서는 각 헤드라인마다 다음을 적는다.
- 가장 가까운 선행 명제(원문 인용 포함)
- 선행 결과만으로 우리 명제를 유도해 보는 시도와 그 결과
- 판정: **NEW**, **강화(quantitative/exact strengthening)**, **따름정리(COROLLARY)** 중 하나

## 0. 대조한 원문과 판본

| 문헌 | 판본·확인 방식 | 확인한 위치 |
|---|---|---|
| WHLT = Wyeth, Hutter, Leike, Taylor, arXiv 2508.16245 | **v1만 존재**(2025-08-22). 로컬 전문 `literature/whlt2025_v1/whlt_v1.txt`, sha256은 LEDGER_0에 고정 | §7 (l.860–895), §8 (l.1123–1170) |
| LTF16 = Leike, Taylor, Fallenstein, UAI 2016 (arXiv 1609.05058) | PDF 전문을 pdftotext로 읽음 | Thm 22 증명, Cor 24, §4.3, Thm 25, Ex 27, Thm 28, Cor 29 |
| FTC15 = Fallenstein, Taylor, Christiano, arXiv 1508.04145 | PDF 전문을 pdftotext로 읽음 | 정의, Thm 2.1, 3.1, 4.1, 5.1, App A |
| FY01 = Foster & Young, PNAS 98:12848 | PMC 전문 | 정리, Lemma 2 |
| Nachbar 1997 (Econometrica 65) / 2005 (Econometrica 73:459–480) | 초록, 그리고 WHLT §8·LTF16의 요약 | 조건 목록 |
| Jordan 1993, GEB 5:368–386 | 초록과 2차 요약만 확인, 전문 미확인 | 세 번째 문제(Bayesian 불안정성) |
| Noguchi 2015, Econometrica 83:353–373 | 초록 | smooth approximate optimality |
| Norman 2022, GEB | 초록 | Nachbar 반론 |
| Hutter 2003/2005 (cs/0301014, cs/0311014; UAI 책 Thm 5.36) | 초록과 스니펫 | 지배 ⇒ KL ≤ ln w⁻¹, 누적 오차 경계 |
| 후속 인용 | Kusum, arXiv 2611.14454 (rOSI, 예측만 다룸); Meulemans et al., arXiv 2511.22226 (MUPI, 공유 반사 구조) | 동률 강제나 정확 범위를 다루는 진술 없음 |

## 1. 키워드별 탐색 결과

- **exact range / dense range of Bayes-optimal play:** 해당 진술을 찾지 못함. 선행연구는 정책 *클래스* 수준만 다룬다(WHLT §8의 purity 위반). 에이전트 자신의 출력값 집합을 다룬 진술은 없다.
- **tie forcing (정확 무차별의 강제):**
  - 선행연구의 방향은 정반대다. FY01은 섭동 아래에서 정확 무차별이 확률 0이라서 학습이 불가능하다고 본다. Jordan 93은 "합리적 행위자는 정확히 무차별할 때만 섞는다"를 학습의 장애물로 본다.
  - WHLT §8에는 "오라클이 두 행동 값을 정확히 같게 *만들 수 있다*"는 **가능성** 서술 한 줄만 있다.
  - 동률을 **강제하는** 진술(필연성)은 찾지 못함.
- **diagonal policies:** WHLT §8은 π = 1 − flip(O₁(T_t, æ, ½))로 purity 위반을 보인다. FTC15 §2는 거짓말쟁이식 대각화를 무작위 응답으로 피한다.
- **diversity:** Nachbar 2005의 CS(caution & symmetry) 조건. 우리 클래스는 계산 가능한 수정에 닫혀 있으므로 이 조건을 만족한다(WHLT §8과 같다).
- **purification:** Harsanyi 1973과 FY01의 ν-섭동. 둘 다 정확 동률을 *제거하는* 방향이다. 우리 결과는 섭동이 없는 가산 사전에서 동률이 *필연적으로* 생긴다는 것이므로 purification과 양립한다. 어긋나는 지점은 섭동이 없다는 점 하나다.
- **prediction of rational play:**
  - KL93, LTF16 §4.3, WHLT §7/Thm 20–21: grain of truth ⇒ 학습 ⇒ ε-Nash.
  - Noguchi 2015: 근사 최적 행동이면 FY01을 우회한다.
  - Norman 2022: 많은 게임에서 합리적 학습이 가능하다.

## 2. 정리별 대조

### 2.1 A1 `forced_mixing` (Games/ForcedMixing.lean, got-batch21)

**진술(요지).** 다음을 가정한다.
- π는 전역 ε-최적이다.
- 접두사 s는 유효하다. 즉 위협 상대 `hardcodeOpp s (thresholdOpp π t)` 아래에서 s의 질량이 1이다.
- ε < t < 1−ε이다.
- 동률이 없는 영역에서 지배가 성립한다.

그러면 길이가 |s| + detcapDepth 미만인 확장 h ⊒ s가 존재하고 π(1|h) = t이다.

**가장 가까운 선행 명제.**
1. WHLT §8 (l.1155–1160), 비형식 문단이다:
   - "in a matching pennies game, rational agents randomize only if the (subjective) values of both actions are exactly equal … If the agents do not randomize, they either fail to learn to predict each other, or they are not acting rationally according to their beliefs: otherwise they would seize the opportunity to exploit the other player's deterministic action."
2. WHLT §8 (l.1168–1169): "the oracle has enough influence on the exact values in the Bayesian mixture that the values of two actions in matching pennies can be made exactly equal." (가능성 서술)
3. LTF16 Thm 22 증명: "if V(α) = V(β), then both actions are optimal … (This is the case where the oracle may randomize.)" (허용 서술)
4. Jordan 1993과 FY01: 정확 무차별일 때만 섞는다는 사실을 *장애물*로 사용한다.

**유도 시도.**
- 출발점은 1번 문단이다. "결정적 상대 ⇒ 학습 ⇒ 착취 가능"은 A1 증명의 뼈대와 같다(DETCAP: 결정적 상대 위에서 사후 확률이 무너짐 ⇒ 착취).
- 그러나 KL93/LTF16/WHLT의 병합 결과로 A1을 유도하는 데는 세 군데가 막힌다.
  - (i) 병합은 **점근적·거의 확실한** 진술이고, 실제 경로(on-path)에 대한 것이다. A1은 **모든 유효 접두사의 모든 부분트리**에서 **유한 깊이** 안에 해가 있다고 말한다.
  - (ii) 병합은 |π − t| → 0 같은 **근사 값**만 준다. A1은 **정확 값** π(1|h) = t를 준다.
  - (iii) 위협 상대 `thresholdOpp π t`는 π 자신을 참조한다. 이 상대가 사전의 지지 안에 있다는 것 자체가 반사적 grain이 필요한 지점이다. Lean에서는 이것이 지배 가정으로 들어가고, OLCOND에서 WHLT Thm 11/43+18+20에 조건부로 연결된다.
- 정확성은 임계 상대의 **불연속성**에서 나온다. π(1|h) ≠ t가 모든 h에서 성립하면 상대가 결정적이 되고, DETCAP 붕괴로 이어진다. 선행 문헌에는 이 논증 형태가 없다.
- 결론: 1번 문단의 **정량적·정확값·부분트리 판본**이다. 1번 문단을 정리로 만든 것이 아니고, 1번에서 따라 나오지도 않는다.

**판정: NEW.** 질적 직관은 WHLT §8 l.1155–1160과 같다. 원고에서는 이 문단을 직관의 출처로 반드시 인용한다.
- 따름정리: "ε<½이면 유한 출력 격자가 배제된다"는 A1의 **따름정리**다.
- 따름정리: "ε=0이면 모든 부분트리에 모든 내부 유리수가 나온다"도 A1의 **따름정리**다.

**Nachbar와의 관계.** Purity는 *클래스 P* 안에 ε-근접한 결정적 정책이 있느냐는 조건이다. A1은 *최적 정책 자신*에 대한 진술이다. 따라서 A1은 purity 위반을 함의하지도 않고 purity 위반에서 따라 나오지도 않는다. 둘은 직교한다. WHLT §8의 대각 정책은 클래스 수준의 위반이다. "A1이 Nachbar 정리를 우회한다"고 쓰면 안 된다.

### 2.2 A2 `moving_target` (Games/MovingTarget.lean, got-batch22)

**진술.** A1에서 상수 t를 히스토리 의존 목표 t(h) ∈ [ε+κ, 1−ε−κ]로 바꾼 것이다.

**가장 가까운 선행 명제.** A1과 같다. 위치마다 목표가 바뀌는 판본은 선행연구에서 찾지 못했다.

**유도 시도.** 상수 t는 t(h) ≡ t의 특수한 경우이므로 **A1은 A2의 따름정리**다(Lean에서도 리뷰어가 컴파일로 확인함). 반대 방향은 성립하지 않는다.

**판정: NEW(A1의 일반화).** 원고에서는 A2를 본정리로 두고 A1을 그 따름정리로 표기해도 된다. 다만 디렉티브가 A1을 첫 목표로 지정했으므로 둘 다 명시한다. "한 경로에서 동시에 맞춘다"는 주장은 하지 않는다(디렉티브 금지 사항).

### 2.3 A3 `actual_play_tie` + 계수 경계 (ActualPlayTie / Count / Local / KLMerge, got-batch17–20)

**진술.** 다음을 가정한다.
- C_{1/2}에 대해 사전이 상대를 가중치 w로 지배한다.
- 0 ≤ δ < 1이고 ε < (1−δ)/2이다.
- π는 경로 위에서 ε-최적이다.

그러면 비동률(π(1|h) ≠ ½) 지시함수의 경로 합에 대해, 모든 k에서 다음이 성립한다.

pathSum ≤ log(1/w)·((1−δ)² + (1−δ)⁻²) / ((1−δ)/2 − ε)²

**가장 가까운 선행 명제.**
1. KL93 (LTF16 §4.3이 인용): grain of truth ⇒ "almost surely a t₀ such that for all t ≥ t₀ the policy πᵢ is an ε-best response."
2. LTF16 Lemma 21 / Hutter 2005 Thm 5.36: 실제 경로에서의 가치 수렴, V_μ^π − V_ξ^π → 0 (μ^π-a.s.).
3. Hutter 2003 (cs/0301014): 지배 ⇒ E[KL] ≤ ln w⁻¹, 누적 제곱 오차 ≤ ln w⁻¹.
4. Pinsker 부등식(표준).

**유도 시도 (질적 부분).** 1과 2를 합치면, 충분히 큰 t부터 π는 참 환경에서 ε′-최선 반응이다. C_{1/2}에 대해 비동률 한 번의 비용은 (1−δ)/2 이상이다(A3 LOCAL의 국소 손실 하한). 그러므로 ε′ < (1−δ)/2이면 결국 비동률이 사라진다(a.s.). 질적 진술 **"거의 확실히 결국 정확히 동률"**은 KL93/LTF16 병합과 국소 손실 하한을 합친 **따름정리**다.

**유도 시도 (정량 부분).** 3과 4로 TV 예측 오차 합을 ln w⁻¹로 묶고, 국소 손실 하한 g = (1−δ)/2 − ε로 나누면 우리 상수에 가까운 형태가 나온다. 이것은 Hutter식 오차 계수 기법의 **직접 적용**이다. 상수 (1−δ)² + (1−δ)⁻²는 실행 가치 오차 D를 예측 TV d로 바꾸는 할인 인자에서 온다. 선행 문헌에서 이 게임 설정에 대해 명시된 경계는 찾지 못했다. 다만 기법 자체는 표준이다.

**판정.**
- 질적 A3(결국 정확 동률): **따름정리(COROLLARY of KL93/LTF16 merging + local loss gap).** 원고에 반드시 그렇게 표기한다. 헤드라인으로 내세우지 않는다.
- 정량 계수 경계(기대 비동률 횟수 ≤ C·log(1/w)/g²): **강화**. 기법은 표준(Hutter + Pinsker)이고, 게임 설정에 대한 명시적 상수, 그리고 마지막 오차 시점이 아닌 점유 횟수 형태가 새롭다.
- 정확성 자체: 근사 학습 결과와 달리 *정확* 값 ½이다. 이는 C_{1/2}가 불연속이라서 생기는 일이고, 별도의 정리가 아니다. 국소 손실 하한 보조정리(A3 LOCAL)에 포함되어 있다.
- 기여 범위: Lean 형식화(KL·Pinsker 자체 증명 포함)는 형식화 기여일 뿐, 수학적 신규성 주장이 아니다.

### 2.4 A3SHARP `actual_play_sharp` (경계 예, got-batch25)

**진술.** ε > (1−δ)/2이면 다음 조건을 모두 만족하는 π와 ν가 존재한다.
- 사전이 w = 1로 정확하다.
- π는 모든 양의 증거 히스토리에서 *전역* ε-최적이다.

그런데도 비동률 횟수는 무한하다. 반대쪽 경계는 A3이 준다.

**가장 가까운 선행 명제.** LTF16 Ex 27은 dogmatic prior로 ε-Nash 수렴이 실패하는 예를 준다. 그러나 그 원인은 사전 실패(grain 결여)다. 우리 예는 사전이 정확할 때도 **허용 오차 ε의 문턱이 정확히 (1−δ)/2**임을 보인다. 원인이 다르다.

**유도 시도.** 마진 (1−δ)/2보다 큰 ε을 허용하면 항상 결정적 행동을 고르는 정책이 ε-최적이 된다는 계산은 초등적이다. 다만 경계 상수가 A3과 정확히 맞물린다는 날카로움(sharpness)을 다룬 진술은 문헌에서 찾지 못했다.

**판정: NEW(초등적 경계 예).** 증명이 쉽다는 점을 원고에서 숨기지 않는다. ε = (1−δ)/2 정확히는 **OPEN**이다.

### 2.5 OLINST / OLCOND (OracleLayer, OracleConditional; got-batch23–24)

**진술.**
- OLINST: ThresholdSemantics 인터페이스가 일관적이다. 즉 비자명한 인스턴스가 존재한다.
- OLCOND: GloballyOptimal을 가정하면 ThresholdSemantics에서 A1과 A3 헤드라인이 동시에 나온다.

**가장 가까운 선행 명제.**
- FTC15 정의: "O(M,p)=1 if P(M=1)>p, 0 if <p, random at equality."
- FTC15 Thm 3.1: "O reflective on {(E,½)} iff A^O := O(E,½) returns a utility-maximizing action."
- FTC15 Thm 4.1: 일회성 정규형 게임에서 Nash ⇔ reflective.
- WHLT Thm 11/43, 18, 20: 완성된 혼합 ξ̄^O의 지배, 그리고 Bayes 최적 전략이 클래스 안에 있다는 것.

**유도 시도.** OLINST는 FTC15/WHLT 정의를 Lean 인터페이스로 옮긴 것이다. 수학적 신규성은 없다. OLCOND의 조건부 함의는 A1/A3를 인터페이스 위에서 다시 쓴 것이므로 **A1·A3의 따름정리**다.

**판정: 형식화 기여 + 따름정리.**
- OLINST는 "semantic interface consistency"라고만 부른다.
- OLCOND 헤드라인은 "conditional on ReflectiveBridge (WHLT Thm 11/43 + 18 + 20 + C3 + LEDGER_0 §5)"로 표기한다. 비자명 인스턴스도 조건부다.
- FTC15와의 관계:
  - FTC15는 일회성 게임에서 **균형을 구성하여** ½을 얻는다. A3은 반복 게임에서 **학습하는 Bayes 에이전트가** ½에 **강제된다**는 결과다.
  - FTC15 App A(matching pennies 변형)는 Nash의 성질을 다룰 뿐, 학습과 관계가 없다.
  - 결론: A3은 FTC15의 따름정리가 아니다. FTC15는 A3의 일회성 정적 짝이다.

### 2.6 DETCAP `det_cap_collapse` (got-batch16), KLMERGE `kl_merge` (got-batch17)

- **DETCAP:** 결정적 상대 위에서 사후 오예측 질량이 유한 깊이 안에 무너진다. Hutter의 결정적 환경 오차 경계(오차 수 ≤ ln w⁻¹ 형태)와 같은 종류다. **표준 보조정리**로 표기한다.
- **KLMERGE:** 지배 ⇒ 기대 KL ≤ log(1/w), 그리고 Pinsker. Hutter 2003과 Blackwell–Dubins 계열의 **표준 보조정리**다. Lean 자체 증명은 형식화 기여일 뿐이다.

## 3. 요약표 (원고 Related Work 절의 뼈대)

| 헤드라인 | 가장 가까운 선행 | 판정 |
|---|---|---|
| A1 forced_mixing (정확 범위, 모든 부분트리, 깊이 경계) | WHLT §8 l.1155–1160 비형식 문단; WHLT l.1168 (가능성) | **NEW** |
| └ 유한 격자 배제 (ε<½), ε=0 조밀 범위 | — | A1의 **따름정리** |
| A2 moving_target | 없음 | **NEW** (A1이 A2의 **따름정리**) |
| A3 질적 (a.s. 결국 정확 동률) | KL93 + LTF16 §4.3/Lemma 21 + 국소 손실 하한 | **따름정리** |
| A3 계수 경계 log(1/w)·C(δ)/g² | Hutter 2003 + Pinsker (기법) | **강화** (명시 상수, 점유 횟수) |
| A3SHARP 경계 예 | LTF16 Ex 27 (원인이 다름) | **NEW (초등적)** |
| OLINST | FTC15 정의, Thm 3.1 | 형식화 |
| OLCOND | WHLT Thm 11/43/18/20 | A1·A3의 **따름정리**, **조건부** |
| DETCAP, KLMERGE | Hutter 오차 경계, Blackwell–Dubins | **표준 보조정리** |

## 4. 원고 반영 규칙 (주장 금지와 필수 표기)

1. "Bayes 학습자는 결국 정확히 ½을 낸다"를 신규 정리처럼 쓰지 않는다. KL93/LTF16 병합의 따름정리로 표기하고, 기여는 정량 경계와 날카로움에 둔다.
2. A1을 쓸 때 WHLT §8의 비형식 논증(l.1155–1160)을 직관의 출처로 인용한다. 우리 기여는 정확값·부분트리·깊이 경계·형식화다.
3. A1이 Nachbar를 "우회"하거나 "반박"한다고 쓰지 않는다. purity는 클래스 수준이고 A1은 정책 수준이다.
4. FY01·Jordan 93과의 관계는 "정확 무차별이 확률 0이라는 섭동 논증의 반대편: 섭동 없는 가산 반사 사전에서는 정확 무차별이 강제된다"로 쓴다. 모순이 아니라 가정이 다르다.
5. Noguchi 2015의 smooth approximate optimality는 정확 최적을 포기한다. 우리 ε-최적은 정확 동률을 강제하는 쪽이다. 이 대비를 한 문장으로 적는다.
6. 오라클 층은 조건부로 표기한다(§2.5).
7. 후속 인용 문헌 중 Kusum 2611.14454와 Meulemans 2511.22226에는 겹치는 진술이 없다. WHLT는 v1만 있다(2026-12-13 확인).

## 5. 미확인 사항 (정직 기록)

- Nachbar 1997과 Jordan 1993 전문은 확인하지 못했다. 초록과 2차 요약(WHLT §8, LTF16, FY01 본문)에 의존했다. 원고 제출 전에 전문을 대조해야 한다.
- 경제학 쪽 "Bayesian learning error count bound in repeated games"(예: Sandroni 1998, Kalai–Lehrer 1993b merging rates)는 표본 조사만 했다. 정량 경계의 선점 가능성은 **낮음~중간**으로 기록한다. A3 계수 경계를 "강화"로만 주장하는 이유다.
