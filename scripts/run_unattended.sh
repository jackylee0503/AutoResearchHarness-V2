#!/usr/bin/env bash
# Unattended run wrapper for Mac mini (Phase 5 / §10-3).
# Prevents idle sleep via `caffeinate -i` and runs:
#   preflight -> run -> replay -> eval
#
# Usage:
#   scripts/run_unattended.sh \
#     --run-dir ~/dev/experiment-workspace/runs/ctrl01 \
#     --lean-proj ~/dev/experiment-workspace/lean_proj \
#     --pools ~/dev/experiment-workspace/configs/pools.json \
#     --gate-cmd "~/dev/harness-gate/.venv/bin/gate" \
#     --gate-repo ~/dev/harness-gate \
#     [--expected-lean 4.36.0] [--allow-dirty] [--skip-canary] [--max-cycles 1000]

set -euo pipefail

export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
HARNESS_BIN="${HARNESS_BIN:-$SCRIPT_DIR/../.venv/bin/harness}"

RUN_DIR=""
LEAN_PROJ=""
POOLS=""
GATE_CMD=""
GATE_REPO=""
EXPECTED_LEAN=""
ALLOW_DIRTY=""
SKIP_CANARY=""
EXTRA_RUN_ARGS=()

while [[ $# -gt 0 ]]; do
  case "$1" in
    --run-dir) RUN_DIR="$2"; shift 2 ;;
    --lean-proj) LEAN_PROJ="$2"; shift 2 ;;
    --pools) POOLS="$2"; shift 2 ;;
    --gate-cmd) GATE_CMD="$2"; shift 2 ;;
    --gate-repo) GATE_REPO="$2"; shift 2 ;;
    --expected-lean) EXPECTED_LEAN="$2"; shift 2 ;;
    --allow-dirty) ALLOW_DIRTY="--allow-dirty"; shift ;;
    --skip-canary) SKIP_CANARY="--skip-canary"; shift ;;
    *) EXTRA_RUN_ARGS+=("$1"); shift ;;
  esac
done

if [[ -z "$RUN_DIR" || -z "$LEAN_PROJ" || -z "$POOLS" || -z "$GATE_CMD" ]]; then
  echo "error: --run-dir, --lean-proj, --pools, and --gate-cmd are required" >&2
  exit 2
fi

PREFLIGHT_ARGS=(
  preflight
  --run-dir "$RUN_DIR"
  --lean-proj "$LEAN_PROJ"
  --pools "$POOLS"
  --gate-cmd "$GATE_CMD"
)
[[ -n "$GATE_REPO" ]] && PREFLIGHT_ARGS+=(--gate-repo "$GATE_REPO")
[[ -n "$EXPECTED_LEAN" ]] && PREFLIGHT_ARGS+=(--expected-lean "$EXPECTED_LEAN")
[[ -n "$ALLOW_DIRTY" ]] && PREFLIGHT_ARGS+=("$ALLOW_DIRTY")
[[ -n "$SKIP_CANARY" ]] && PREFLIGHT_ARGS+=("$SKIP_CANARY")

RUN_ARGS=(
  run
  --run-dir "$RUN_DIR"
  --lean-proj "$LEAN_PROJ"
  --pools "$POOLS"
  --gate-cmd "$GATE_CMD"
)
[[ -n "$GATE_REPO" ]] && RUN_ARGS+=(--gate-repo "$GATE_REPO")
if [[ ${#EXTRA_RUN_ARGS[@]} -gt 0 ]]; then
  RUN_ARGS+=("${EXTRA_RUN_ARGS[@]}")
fi

echo "==> [1/4] harness preflight"
"$HARNESS_BIN" "${PREFLIGHT_ARGS[@]}"

echo "==> [2/4] caffeinate -i harness run"
if command -v caffeinate >/dev/null 2>&1; then
  caffeinate -i "$HARNESS_BIN" "${RUN_ARGS[@]}"
else
  "$HARNESS_BIN" "${RUN_ARGS[@]}"
fi

echo "==> [3/4] harness replay"
"$HARNESS_BIN" replay --run-dir "$RUN_DIR"

echo "==> [4/4] harness eval"
"$HARNESS_BIN" eval --run-dir "$RUN_DIR"
echo "Done. Report at: $RUN_DIR/eval/report.md"
