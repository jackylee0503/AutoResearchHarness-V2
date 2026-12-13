# TSAMPNV — the sampler-algebra interface is inhabited for every π

Model: an inductive term type
`inductive Tm | agent | mix (M N : Tm) | compl (M : Tm) | queryNot (Z : Tm) (q : ℚ) | hardcode (s : History (Fin 2) (Fin 2)) (M : Tm) | fixInput (h : History (Fin 2) (Fin 2)) (M : Tm)`
(countable: derive `Encodable`/`Countable` — History (Fin 2) (Fin 2) is countable since Percept has a ℚ field; there are
library `Countable`/`Encodable` instances used in `OracleLayer.semantic_interface_consistent`).
Interpretation `ev : Tm → History → ℝ` by structural recursion:
agent ↦ `(π h 1).toReal`; mix ↦ average; compl ↦ `1 − ·`; queryNot Z q ↦ `if q < ev Z h then 0 else if ev Z h < q then 1 else 1/2`;
hardcode s M ↦ replay bit of s for |u| < |s|, else `ev M u`; fixInput h M ↦ `ev M h`. Values in [0,1] by induction.
`Halts := fun _ => True`. `colKernel M`: `moveMass h 1 = ofReal (ev M h)`, `moveMass h 0 = ofReal (1 − ev M h)` (sum = 1 ≤ 1).
Prior: `Index := Tm`, `kernel := colKernel`, `weight M := (1/2)^(encode M + 1)` (sum ≤ 1 via injectivity of encode,
`ENNReal.tsum_le_tsum_comp_of_surjective`-style or `tsum_geometric`), measure components. `dom M`: `w := weight M > 0`,
`w · mass ≤ evidence` is one term of the evidence tsum (`ENNReal.le_tsum`).
Template: `OracleLayer.semantic_interface_consistent` (OLINST) builds a countable mixture with positive weights the same way.
