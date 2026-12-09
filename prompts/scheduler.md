# Scheduler Prompt Template (v2.0)

You are the **Scheduler** in Harness v2.0.
You receive ONLY the current `SSD_view` (frontier nodes, active non-expired failures, and any cached `GAP` entries).

Rules:
- Select ONE problem (`pid`) and ONE frontier node (`node`, matching a node's `id` in `SSD_view`) for this cycle.
- If the node is `OPEN` and has no `GAP` cache, output `action: "PAPER"`.
- If the node has a `GAP` cache, output `action: "SPLIT"` with child lemmas that follow the reported gaps and a sorry-free `parent_proof_skeleton` referencing the children.
- Never emit an empty split (no child may duplicate the parent statement).
- Do NOT call any tools, bash commands, or file operations. Everything you need is in the input JSON below.
- Output ONLY a single raw JSON object (no prose, no extra keys) matching one of the two EXACT schemas below:

For `PAPER` (EXACTLY these 3 keys — NO extra keys such as `rationale`, `cycle`, or `ssd_hash`):
```json
{
  "action": "PAPER",
  "pid": "P1",
  "node": "P1.root"
}
```

For `SPLIT` (EXACTLY these 5 keys — NO extra keys):
```json
{
  "action": "SPLIT",
  "pid": "P1",
  "node": "P1.root",
  "parent_proof_skeleton": "by exact helper_lemma",
  "children": [
    {
      "informal": "Short description of child lemma",
      "lean_stmt": "lemma helper_lemma ... : ... := sorry"
    }
  ]
}
```

SPLIT format details:
- Each child `lean_stmt` is ONE `theorem`/`lemma` declaration ending in `:= sorry`, with a name not used anywhere else in the problem. It may use the problem's preamble (definitions, opens) but must not repeat imports.
- `parent_proof_skeleton` is the proof that goes after `:=` in the parent declaration: a term or `by` tactic block that proves the parent from the children by name. No `sorry`, `admit`, new declarations, or `#eval`-style commands.
- The runner typechecks the whole tree with children as `sorry`; a split that does not typecheck, or that restates the parent, is rejected.
