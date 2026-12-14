# Paper 4 — repair wave {{WAVE}} problems (director)

Some problems in `{{WAVE_DIR}}/problems/` failed a check. The failures, by problem id, are in
`{{FAILURES}}`. Nobody will answer questions.

For each failed problem either fix its files so the reported failure is gone, or remove it from
`{{WAVE_DIR}}/plan.json` if the failure shows the statement is wrong. A fix must not weaken the
statement relative to the ledger rows it serves (`{{LEDGER}}`) or to the contract (`{{CONTRACT}}`).
Compile every file you touch: `cd {{CLONE}} && lake env lean <path>`. Leave problems that passed
untouched. Problems that fail again are dropped.
