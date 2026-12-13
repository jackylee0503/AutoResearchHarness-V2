# TLIT — the same-O sampler algebra is inhabited WITH optimality (closes AUDIT3 caveat 1 on T)

Take `O` from S2B (KFG), `cr` = crossing points (choice), `A` from S2F (agent, halting, optimal under `zeta cr`).
Build `S : SamplerAlgebra (policyOf O A)`:
- `Mach := Code` (countable), `prob M h := clip (cr M (enc h))` (or `cr` itself; it lies in [0,1] by the step bounds),
  `Halts M := ∀ h, outProb O M (enc h) true + outProb O M (enc h) false = 1`.
- C3 (S2C(ii)): if `M` halts on `enc h`, `cr M (enc h) = outProb O M (enc h) true`. All closure laws are then statements
  about `outProb` of explicit programs (built like S2C's sampler, `Primrec` + `Nat.Partrec.Code.exists_code`):
  * `mix M N`: one coin, then run `M` or `N` (law average when both halt);
  * `compl M`: run `M`, flip its output;
  * `queryNot Z q`: one query `(Z, x, q)`, output complement (halts surely; step property gives 0 / 1);
  * `hardcode s M`: if `|u| < |s|` output `s`'s column bit, else run `M`;
  * `fixInput h M`: run the S2C BISECTION SAMPLER of `(M, enc h)` (NOT `M` itself: `fixInput_prob` has no halting
    hypothesis, and the sampler outputs 1 w.p. exactly `cr M (enc h)` and halts a.s. — S2C(iii));
  * `agent := A` (`agent_prob`: C3 + `policyOf` definition).
- `ζ := zeta cr`, `colKernel := machKernel cr` (then `colKernel_one/zero` are definitional up to `clip`/`ofReal`),
  `dom M _ := ⟨wt M, …, le_tsum⟩` — every machine is a prior component.
- `Optimal S δ` is S2F's conclusion; evidence equality is `rfl`.
Reference proofs: `Work/_ref/` (S2A, S2C, S2F when available, TSAMPNV for the shape of an inhabitation proof).

**Premise.** The statement now takes `S2FStatement` (the literal optimal-agent theorem, proved separately in the S2F run) as a HYPOTHESIS: use it to obtain the agent `A` for the given `O`, `cr` and rational `δ`; do not reprove it. Final assembly composes the two proofs.
