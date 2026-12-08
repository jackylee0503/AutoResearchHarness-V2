"""Tests for `harness init` and `harness preflight` operational glue (Phase 2 glue / Phase 5)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from harness.cli import REPO_ROOT
from harness.cli import main as cli_main
from harness.core.config import RunConfig
from harness.ops import init_run_config, run_preflight

FIXTURES = Path(__file__).parent / "fixtures" / "mock_demo"


def _git(cwd: Path, *args: str) -> str:
    res = subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True, check=True)
    return res.stdout.strip()


def _init_git_repo(path: Path) -> str:
    path.mkdir(parents=True, exist_ok=True)
    _git(path, "init", "-b", "main")
    _git(path, "config", "user.email", "test@example.com")
    _git(path, "config", "user.name", "Test")
    (path / ".gitkeep").write_text("", encoding="utf-8")
    _git(path, "add", ".gitkeep")
    _git(path, "commit", "-m", "init")
    return _git(path, "rev-parse", "HEAD")


def _write_problem(run_dir: Path, pid: str = "C1") -> Path:
    pdir = run_dir / "problems" / pid
    pdir.mkdir(parents=True, exist_ok=True)
    (pdir / "Target.lean").write_text("theorem target_c1 : True := by sorry\n", encoding="utf-8")
    (pdir / "Negation.lean").write_text("theorem neg_c1 : False := by sorry\n", encoding="utf-8")
    (pdir / "NonVacuity.lean").write_text("theorem nv_c1 : True := trivial\n", encoding="utf-8")
    (pdir / "informal.md").write_text("# C1\nProve True.\n", encoding="utf-8")
    (pdir / "lit_brief.md").write_text("Trivial.\n", encoding="utf-8")
    return pdir


def _write_stub_gate(path: Path, *, canary_pass: bool = True) -> list[str]:
    script = path / "stub_gate.py"
    script.write_text(
        f"""import json, sys
cmd = sys.argv[1]
if cmd == "preflight":
    print(json.dumps({{"verdict": "PASS", "gate_sha": "stub", "lean_version": "4.36.0", "checks": {{}}, "violations": [], "errors": []}}))
    sys.exit(0)
if cmd == "canary":
    ok = {canary_pass!r}
    print(json.dumps({{"verdict": "PASS" if ok else "FAIL", "cases": []}}))
    sys.exit(0 if ok else 1)
sys.exit(3)
""",
        encoding="utf-8",
    )
    return [sys.executable, str(script)]


def test_init_and_preflight_pass_and_detect_tamper(tmp_path: Path) -> None:
    harness_repo = tmp_path / "harness_repo"
    gate_repo = tmp_path / "gate_repo"
    _init_git_repo(harness_repo)
    gate_sha = _init_git_repo(gate_repo)

    run_dir = tmp_path / "ws" / "runs" / "r01"
    lean_proj = tmp_path / "ws" / "lean_proj"
    lean_proj.mkdir(parents=True)
    _write_problem(run_dir, "C1")

    cfg = init_run_config(
        run_dir=run_dir,
        harness_repo=harness_repo,
        stop_conditions_path=REPO_ROOT / "configs" / "stop_conditions.example.json",
        gate_repo=gate_repo,
    )
    assert cfg.gate_sha == gate_sha
    assert (run_dir / "run_config.json").is_file()
    loaded = RunConfig.load(run_dir / "run_config.json")
    assert loaded.config_sha() == cfg.config_sha()

    gate_cmd = _write_stub_gate(tmp_path)
    report = run_preflight(
        run_dir=run_dir,
        lean_proj=lean_proj,
        pools_path=FIXTURES / "pools.json",
        gate_cmd=gate_cmd,
        harness_repo=harness_repo,
        gate_repo=gate_repo,
    )
    assert report["verdict"] == "PASS", report

    (run_dir / "problems" / "C1" / "Target.lean").write_text("theorem hacked : True := by sorry\n", encoding="utf-8")
    tampered = run_preflight(
        run_dir=run_dir,
        lean_proj=lean_proj,
        pools_path=FIXTURES / "pools.json",
        gate_cmd=gate_cmd,
        harness_repo=harness_repo,
        gate_repo=gate_repo,
    )
    assert tampered["verdict"] == "FAIL"
    assert tampered["checks"]["problems_intact"] is False


def test_preflight_fails_on_dirty_gate_or_failing_canary(tmp_path: Path) -> None:
    harness_repo = tmp_path / "harness_repo"
    gate_repo = tmp_path / "gate_repo"
    _init_git_repo(harness_repo)
    _init_git_repo(gate_repo)

    run_dir = tmp_path / "ws" / "runs" / "r02"
    lean_proj = tmp_path / "ws" / "lean_proj"
    lean_proj.mkdir(parents=True)
    _write_problem(run_dir, "C1")

    init_run_config(
        run_dir=run_dir,
        harness_repo=harness_repo,
        stop_conditions_path=REPO_ROOT / "configs" / "stop_conditions.example.json",
        gate_repo=gate_repo,
    )
    (gate_repo / "dirty.txt").write_text("oops", encoding="utf-8")

    report = run_preflight(
        run_dir=run_dir,
        lean_proj=lean_proj,
        pools_path=FIXTURES / "pools.json",
        gate_cmd=_write_stub_gate(tmp_path, canary_pass=False),
        harness_repo=harness_repo,
        gate_repo=gate_repo,
    )
    assert report["verdict"] == "FAIL"
    assert report["checks"]["gate_clean"] is False
    assert report["checks"]["gate_canary"] is False


def test_cli_init_smoke(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    run_dir = tmp_path / "runs" / "cli01"
    _write_problem(run_dir, "C1")
    rc = cli_main([
        "init",
        "--run-dir", str(run_dir),
        "--gate-sha", "abc123",
        "--allow-dirty",
    ])
    assert rc == 0
    out = json.loads(capsys.readouterr().out)
    assert out["run_id"] == "cli01"
    assert out["problems"] == ["C1"]
