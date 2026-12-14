# Paper 4 — Phase 0 audit ({{ROLE}})

You are an independent auditor. You did not write these files and you owe their author nothing.
Nobody will answer questions. Write your report to `{{OUT}}` and finish.

Read the contract `{{CONTRACT}}` in full first. Then audit, against its text:
- `{{CLONE}}/Library/P4/Definitions.lean`
- `{{CLONE}}/Library/P4/Targets.lean`
- `{{LEDGER}}`
- `{{TREE}}/phase0/SCOPE.md`

You may read and build in `{{CLONE}}` (`lake env lean <file>`), and write scratch files only under
`{{TREE}}/phase0/audit_scratch/`. Do not edit the audited files.

If your role is **skeptic**: hunt for weakening. For each §1 bullet, find the Lean definition and
check it says exactly that: all histories not just reachable ones; type sampled once per episode not
redrawn; the three 1/16 floors; deviations cannot rewrite the prior's policy table; sup over all
continuations including noncomputable ones; one profile behind all precisions; LOCAL-L restricting
each direct query, not the transitive closure; D_L's eight-sample cap and exact weights; ε = 0
handled separately. For each target, check the quantifiers (∀ solutions vs ∃, uniform vs pointwise),
that realizers are effective maps and not existence claims, and that no hypothesis is equivalent to
the conclusion. Try to state a trivial proof of each target; if one exists, the target is vacuous.

If your role is **replication**: work only from the contract. Write down independently the list of
obligations you think it imposes, then diff it against the ledger: rows that are missing, merged,
split wrongly, or whose statement drops a clause. Check every gate letter and every §8.3 mutation
has a row, and that `lean_required` matches §8.2.

Report format in `{{OUT}}`: a list of findings, each with severity (BLOCKER / MAJOR / MINOR), the
contract clause quoted, the file and line, and the concrete fix. End with a line
`VERDICT: PASS` or `VERDICT: REVISE`. Report only findings you verified against the text.
