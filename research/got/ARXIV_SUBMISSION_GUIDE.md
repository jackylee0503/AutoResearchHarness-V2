# arXiv 제출 가이드 (3편 시리즈) — 2026-12-14

## 0. 제출 전에 꼭 본인이 할 일

1. **엔도스먼트(endorsement) 받기.** arXiv에 처음 올리는 사람은 해당 분야에 이미 논문을 올린 사람의 추천이 필요합니다.
   - 2026년 1월부터는 대학 이메일(@fau.de)만으로는 자동 승인되지 않습니다.
   - 제출 화면에서 cs.GT를 고르면 6자리 엔도스먼트 코드가 나옵니다. 이 코드를 cs.GT 논문 저자(지도교수, 관련 연구자)에게 보내 승인을 부탁하세요.
   - 시간이 걸릴 수 있으니 제일 먼저 하세요.
2. **소속과 이메일 확인.** 세 논문 모두 `Friedrich-Alexander-Universität Erlangen-Nürnberg (FAU)`, `junwoo.lee@fau.de`로 되어 있습니다.
   - 실제로 쓰는 주소인지 확인하세요.
   - 학생이어도 소속 표기는 괜찮지만, 학교 연구자인 것처럼 보이게 쓰면 안 됩니다.
3. **본인이 한 번은 읽기.** arXiv 정책(2026년 5월)상 저자가 LLM 출력을 확인하지 않았다는 명백한 증거가 나오면 1년 정지입니다.
   - 인용은 세 편 모두 독립 에이전트가 원문을 열어 검증했고 결과는 `paperN/CITATION_AUDIT.md`에 있습니다.
   - 그래도 최종 책임은 저자에게 있습니다. 최소한 초록, 서론, 각 주장의 범위는 본인이 이해하고 설명할 수 있어야 합니다.

## 1. 각 논문의 메타데이터 (제출 폼에 그대로 입력)

| | Paper 1 | Paper 2 | Paper 3 |
|---|---|---|---|
| 업로드 파일 | `paper1/paper1_arxiv.tex` (단일 파일) | `paper2/paper2_arxiv.tex` | `paper3/paper3_arxiv.tex` |
| Primary | cs.GT | cs.GT | cs.GT |
| Cross-list | cs.LO, cs.AI, econ.TH | cs.LO, cs.AI, econ.TH | cs.LO, econ.TH |
| License | CC BY 4.0 권장 | 같음 | 같음 |
| Comments | `12 pages. Paper 1 of a series of three. Lean 4 code: https://github.com/jackylee0503/computable-grain-of-truth (tag paper1-v1)` | `13 pages. Paper 2 of a series of three. Lean 4 code: https://github.com/jackylee0503/computable-grain-of-truth (tag paper2-v1)` | `29 pages. Paper 3 of a series of three. Lean 4 code: https://github.com/jackylee0503/reflective-bayesian-play-lean (tag paper3-v0.2)` |

- 제목과 초록은 각 PDF에서 그대로 복사합니다. 단 **Paper 3은 초록이 arXiv 한도(1,920자)를 넘으므로** `paper3/ARXIV_ABSTRACT.txt`(1,520자)를 붙여 넣으세요.
- 초록에 LaTeX 수식이 있으면 `$...$`는 그대로 둬도 됩니다.
- 세 파일 모두 pdfLaTeX로 컴파일되는 것을 로컬 TeX Live 2026에서 확인했습니다(오류 0, overfull 0). arXiv 기본 컴파일러가 pdfLaTeX입니다.

## 2. 시리즈로 내는 순서

arXiv 번호는 **제출하는 순간** 바로 부여됩니다(공개는 다음 날). 그래서 순서는 이렇게 합니다.

1. Paper 1을 제출하고 번호(예: `2612.0xxxx`)를 받습니다.
2. 그 번호를 Claude에게 알려주면 Paper 2·3의 참고문헌 `[Lee26a]`를 "arXiv:2612.0xxxx"로 바꿔 줍니다.
3. Paper 2를 제출하고 번호를 받은 뒤, Paper 3의 `[Lee26b]`에 반영합니다.
4. Paper 3을 제출합니다.
5. 셋 다 번호가 나오면 Paper 1·2에도 서로의 번호를 넣어 **v2로 교체(replace)** 합니다. 선택 사항이고, 안 해도 됩니다.

한 번에 다 하기 싫으면 셋 다 지금 상태("preprint, 2026" + GitHub 링크)로 내도 됩니다. 나중에 v2에서 번호만 넣으면 됩니다.

## 3. 이후

- 학술지에 낸다면 시리즈 세 편을 한꺼번에 내지 말고 따로 냅니다. 학술지는 "Part I/II/III" 분할을 싫어합니다. 지금처럼 각각 독립된 제목으로 두는 게 맞습니다.
- 코드는 태그(`paper1-v1`, `paper2-v1`, `paper3-v0.2`)를 고정해 두었습니다. 논문 내용을 고치면 새 태그(`paper2-v2` 등)를 달고, 옛 태그는 지우지 않습니다.
