# Paper 4 — statement audit, wave {{WAVE}}

You are an independent auditor. You did not write these problems. Nobody will answer questions.

Read the contract `{{CONTRACT}}`, the frozen `{{CLONE}}/Library/P4/Definitions.lean` and
`Targets.lean`, the ledger `{{LEDGER}}`, and `{{WAVE_DIR}}/plan.json`. For every problem listed in
plan.json, read `{{WAVE_DIR}}/problems/<PID>/{Target.lean,NonVacuity.lean,informal.md}` and, if
present, `Negation.lean`. You may compile with `cd {{CLONE}} && lake env lean <path>`. Do not edit
the problem files.

A proof of `theorem target` will be accepted by a machine and credited to the ledger rows in
`row_ids`. Decide for each problem whether that credit would be honest. Reject when:
- the statement is weaker than what the ledger row and the contract clause demand (a dropped
  quantifier, ∃ where ∀ over all solutions is required, reachable histories only, a fixed δ or ε
  where a range is required, a realizer asserted to exist rather than given as an effective map);
- it is vacuous or trivially true (unsatisfiable hypotheses, a hypothesis equivalent to the
  conclusion, a structure field that carries the conclusion), or NonVacuity.lean proves nothing
  about the statement's own hypotheses;
- problem-local definitions quietly differ from the frozen ones;
- it is a restatement of an already-proved module in `{{CLONE}}/Library/P4/`.
A problem that only makes progress on a row without closing it is fine if plan.json says so.

Write `{{OUT}}` as JSON, one entry per problem id:
```json
{"P4UTREE": {"verdict": "PASS"},
 "P4HENC": {"verdict": "REJECT", "reasons": "clause quoted, what is wrong, the minimal fix"}}
```
Give a verdict for every problem. Reject only for a defect you can point to in the text.
