#!/usr/bin/env bash
# Start (or resume) the Paper 4 outer loop, detached, awake, and restarted if it crashes.
#   scripts/p4/launch.sh [extra driver.py flags...]
# Stops for good on exit 0 (CHECKPOINT / CANDIDATE_READY, see <tree>/RESUME.md) or 3 (BLOCKED).
set -uo pipefail
export PATH="$HOME/.elan/bin:$HOME/.local/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
TREE="${P4_TREE:-$HOME/dev/experiment-workspace/p4}"
# Sponsor-supplied digest from P4_START.txt. Never recomputed from the file.
CONTRACT_SHA="db739c7e11eb595c4163d6125627a2eb24f944681d86c827ca91dbf5dbd69862"
mkdir -p "$TREE"

if [[ "${1:-}" != "--foreground" ]]; then
  nohup "$0" --foreground "$@" >>"$TREE/launch.log" 2>&1 &
  echo "started pid $! ; log: $TREE/driver.log ; status: $TREE/STATE.json"
  exit 0
fi
shift

for attempt in $(seq 1 30); do
  caffeinate -i "$REPO/.venv/bin/python" "$REPO/scripts/p4/driver.py" \
    --contract-sha "$CONTRACT_SHA" --tree "$TREE" \
    --gemini-model "${P4_GEMINI_MODEL:-gemini-4-neon-high}" --gemini-after "${P4_GEMINI_AFTER:-0}" "$@"
  rc=$?
  echo "$(date -u +%FT%TZ) driver exit $rc (attempt $attempt)"
  if [[ $rc -eq 0 || $rc -eq 3 ]]; then exit $rc; fi
  sleep $(( attempt < 6 ? 120 : 900 ))
done
echo "$(date -u +%FT%TZ) gave up after 30 crashes"
exit 1
