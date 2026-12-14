# Paper 4 — Phase 0 revision (director)

Two independent audits of your Phase 0 output are in `{{TREE}}/phase0/audit_A.md` and
`{{TREE}}/phase0/audit_B.md`. Nobody will answer questions; decide and proceed.

Re-read the contract `{{CONTRACT}}`. For every BLOCKER and MAJOR finding: check it against the
contract text yourself, then either fix it in `{{CLONE}}/Library/P4/Definitions.lean`,
`{{CLONE}}/Library/P4/Targets.lean`, `{{LEDGER}}` or `{{TREE}}/phase0/SCOPE.md`, or record in
`{{TREE}}/phase0/REVISION.md` why the finding is wrong, quoting the clause. Fix MINOR findings where
cheap. Both Lean modules must still build (`cd {{CLONE}} && lake build Library.P4.Targets`), with no
`sorry` in Definitions.lean and no `axiom` anywhere.

After this step the definitions, the target types and the ledger's row ids, statements, gates and
tracks are frozen by hash. Later waves can add rows but cannot change these.
