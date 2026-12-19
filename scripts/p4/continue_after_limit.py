"""One-time handoff from a running, capped P4 launcher without interrupting its wave."""
import json
import os
from pathlib import Path
import sys
import time


def eligible(status):
    return status.startswith(("CHECKPOINT: wave limit ", "CHECKPOINT: wall clock ",
                              "CHECKPOINT: token budget ")) or (
        status.startswith("CHECKPOINT: ") and status.endswith(" waves in a row closed no ledger row"))


if __name__ == "__main__":
    pid = int(sys.argv[1])
    tree = Path(os.environ.get("P4_TREE", Path.home() / "dev/experiment-workspace/p4"))
    print(f"Waiting for capped launcher {pid}", flush=True)
    while True:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            break
        time.sleep(5)
    status = json.loads((tree / "STATE.json").read_text())["status"]
    if not eligible(status) or (tree / "driver.pid").exists():
        sys.exit(f"No handoff: {status} or driver still present")
    launch = str(Path(__file__).resolve().with_name("launch.sh"))
    print(f"Resuming after {status}", flush=True)
    os.execv(launch, [launch, "--foreground", "--until-review", *sys.argv[2:]])
