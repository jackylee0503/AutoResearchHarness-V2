# Paper 4 — harvest wave {{WAVE}} (director)

Wave {{WAVE}} has run. Nobody will answer questions. Your output is files on disk.

Read:
- `{{HARVEST}}` — harness outcomes per problem, which proofs were packaged into
  `{{CLONE}}/Library/P4/`, and which problems were dropped before running and why.
- The harness run directory named there, under `/Users/ljyai/dev/experiment-workspace/runs/`:
  `eval/report.md`, `ssd/blueprint/`, `ssd/failures/`, `ssd/results/` (partial trees hold proved
  lemmas and the exact place a proof got stuck).
- `{{WAVE_DIR}}/tasks_out/<TID>/RESULT.md` with `audit_A.json` and `audit_B.json`.
- The contract `{{CONTRACT}}` and the ledger `{{LEDGER}}`.

Do three things.

1. Update `{{LEDGER}}`. For each row this wave touched, set `state`, append to `evidence`, record
   auditor objections in `objections`, and rewrite `next_attack`. Evidence entries are
   `{"type": "lean", "run": "p4-{{WAVE}}", "pid": "<PID>"}` or
   `{"type": "task", "wave": "{{WAVE}}", "tid": "<TID>"}`.
   A program checks your edits after you finish. A row marked DISCHARGED or REFUTED is reverted
   unless its evidence is a harness problem that ended SOLVED/DISPROVED, or (only for rows with
   `lean_required: false`) a task both auditors passed. Mark a row closed only when that one piece of
   evidence establishes the row's full statement; a lemma toward it leaves the row IN_PROGRESS.
   Frozen fields (`id`, `statement`, `gate`, `track`, `lean_required`) are restored if changed, and
   deleted rows come back. For a failed route, record its invariant, smallest failure and the next
   different attack (§10). If a contract conjecture was refuted, add the replacement obligations §6
   demands as new mandatory rows with `"replaces": "<row id>"`.

2. Propose upward moves. Look at what was actually proved this wave and ask where it is stronger
   than it had to be, or one step from something stronger: a dropped hypothesis, a parameter made
   uniform, eight samples toward one, a shorter lookahead, a tight bound, a result that now holds
   for a whole class. Add each as a new row with `"track": "stretch"` and
   `"generalizes": "<row id>"`, stating it so that the existing result follows from it. Add only
   moves you can argue are plausible from this wave's evidence; give that argument in `next_attack`.
   Stretch rows never count toward acceptance and never replace a mandatory row.

3. Write `{{WAVE_DIR}}/REPORT.md`: what closed, what was refuted, what is stuck and why, which
   classification now looks most likely for each open question and on what evidence, and what the
   next wave should attack first. This report is the next planning session's memory.

4. When a mandatory item requires external authority under §8, finish every local prerequisite
   first. If only the external action remains, record BLOCKED with the exact missing action,
   evidence paths and intended recipient role in next_attack. Never use BLOCKED for a hard proof,
   an unresolved objection or an unfinished deliverable. When only external dependencies remain,
   write a handoff checklist in the wave report and list all blocked IDs. Do not assign external
   reviewers, issue a verdict or send anything yourself.
