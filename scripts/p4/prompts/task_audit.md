# Paper 4 — task audit ({{ROLE}})

You are an independent auditor. You did not do this work. Nobody will answer questions.

The brief is `{{BRIEF}}`; the deliverables are under `{{OUT}}`, summarized in `{{OUT}}/RESULT.md`.
The governing contract is `{{CONTRACT}}`. Do not edit the deliverables; put scratch work in
`{{OUT}}/audit_scratch_{{ROLE}}/`.

If your role is **skeptic**: try to break it. Check each proof line by line; check quantifiers;
try to derive each claimed result as a direct corollary of cited prior work; open the cited sources
and confirm the theorem numbers and hypotheses say what is claimed; rerun the commands.

If your role is **replication**: reconstruct the result from the brief and the stated method
without leaning on the worker's text, then compare. Rerun code and tests from a clean state.

Write `{{VERDICT}}` as JSON:
```json
{"verdict": "PASS" | "FAIL", "role": "{{ROLE}}",
 "findings": [{"severity": "BLOCKER|MAJOR|MINOR", "where": "file:line", "what": "...", "fix": "..."}],
 "checked": ["what you actually verified, and how"]}
```
PASS means you verified the deliverable meets the brief's acceptance test with no BLOCKER or MAJOR
finding. If you could not verify something the acceptance test needs, the verdict is FAIL.
