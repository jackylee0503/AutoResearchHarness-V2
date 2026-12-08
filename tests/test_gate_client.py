"""Gate CLI contract (plan §3.1): exit code and JSON verdict must agree."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

import pytest

from harness.gate_client import GateClient, GateInfraError, GateResult, parse_verdict
from harness.testing.fake_gate import judge


def _out(verdict: str, **extra) -> str:
    return json.dumps({"verdict": verdict, "gate_sha": "s", "lean_version": "v", "checks": {},
                       "violations": [], "errors": [], **extra})


@pytest.mark.parametrize(("code", "verdict"), [(0, "PASS"), (1, "FAIL"), (2, "VIOLATION")])
def test_exit_code_maps_to_verdict(code: int, verdict: str) -> None:
    assert parse_verdict(code, _out(verdict), "").result == GateResult(verdict)


@pytest.mark.parametrize(
    ("code", "stdout"),
    [
        (0, _out("FAIL")),          # verdict disagrees with exit code
        (3, _out("PASS")),          # INFRA_ERROR
        (None, ""),                 # timeout
        (0, "not json"),
        (0, json.dumps({"verdict": "PASS"})),  # missing fields
    ],
)
def test_untrustworthy_gate_output_is_infra_error(code: int | None, stdout: str) -> None:
    with pytest.raises(GateInfraError):
        parse_verdict(code, stdout, "")


def test_fake_gate_rules() -> None:
    stmt = "theorem t : 1 = 1 := sorry"
    assert judge(stmt, None)[0] == "FAIL"
    assert judge(stmt, "theorem t : 1 = 1 := rfl")[0] == "PASS"
    assert judge(stmt, "theorem t : 1 = 1 := by sorry")[0] == "FAIL"
    assert judge(stmt, "theorem t : 2 = 2 := rfl")[0] == "FAIL"
    assert judge(stmt, "axiom x : False\ntheorem t : 1 = 1 := rfl")[0] == "VIOLATION"


# ---------------------------------------------------------------- Phase 3: gate repo sha / clean checks
# GateClient(argv_prefix, *, timeout_s, gate_repo=None, expected_sha=None): when gate_repo is set,
# before and after every call the repo must be clean and at expected_sha, and the verdict's
# gate_sha must equal expected_sha. Any mismatch is GateInfraError (run aborts).

_STUB = '''
import json, pathlib, sys
repo, mode, marker = pathlib.Path(sys.argv[1]), sys.argv[2], pathlib.Path(sys.argv[3])
args = sys.argv[4:]
marker.write_text(json.dumps(args))
sha = (repo / ".git_head").read_text().strip() if mode != "lie" else "not-the-sha"
if mode == "dirty_during":
    (repo / "scratch.txt").write_text("x")
print(json.dumps({"verdict": "PASS", "gate_sha": sha, "lean_version": "4.36.0", "checks": {},
                  "violations": [], "errors": []}))
'''


def _git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True,
                          text=True).stdout.strip()


@pytest.fixture
def gate_repo(tmp_path: Path) -> tuple[Path, str]:
    repo = tmp_path / "harness-gate"
    repo.mkdir()
    _git(repo, "init", "-q")
    _git(repo, "config", "user.email", "t@example.invalid")
    _git(repo, "config", "user.name", "t")
    (repo / "README").write_text("gate\n")
    _git(repo, "add", "README")
    _git(repo, "commit", "-q", "-m", "init")
    sha = _git(repo, "rev-parse", "HEAD")
    # The stub reads the sha from an untracked-but-ignored file so it can report it.
    (repo / ".git" / "info" / "exclude").write_text(".git_head\n")
    (repo / ".git_head").write_text(sha)
    return repo, sha


def _client(tmp_path: Path, repo: Path, sha: str, mode: str = "ok") -> tuple[GateClient, Path]:
    stub = tmp_path / "stub_gate.py"
    stub.write_text(_STUB)
    marker = tmp_path / "called.json"
    return GateClient([sys.executable, str(stub), str(repo), mode, str(marker)],
                      gate_repo=repo, expected_sha=sha), marker


def _leaf(client: GateClient, tmp_path: Path):
    return client.verify_leaf(lean_proj=tmp_path, run_dir=tmp_path, pid="P1", node="P1.n1",
                              stmt_file=tmp_path / "s.lean", attempt="Work/P1.n1/Attempt.lean")


def test_clean_gate_at_expected_sha(tmp_path: Path, gate_repo) -> None:
    repo, sha = gate_repo
    client, marker = _client(tmp_path, repo, sha)
    assert _leaf(client, tmp_path).gate_sha == sha
    assert marker.exists()


def test_dirty_gate_is_refused_before_calling(tmp_path: Path, gate_repo) -> None:
    repo, sha = gate_repo
    (repo / "README").write_text("edited\n")
    client, marker = _client(tmp_path, repo, sha)
    with pytest.raises(GateInfraError):
        _leaf(client, tmp_path)
    assert not marker.exists()


def test_untracked_file_counts_as_dirty(tmp_path: Path, gate_repo) -> None:
    repo, sha = gate_repo
    (repo / "patch.py").write_text("x = 1\n")
    client, _ = _client(tmp_path, repo, sha)
    with pytest.raises(GateInfraError):
        _leaf(client, tmp_path)


def test_wrong_sha_is_refused(tmp_path: Path, gate_repo) -> None:
    repo, _ = gate_repo
    client, marker = _client(tmp_path, repo, "0" * 40)
    with pytest.raises(GateInfraError):
        _leaf(client, tmp_path)
    assert not marker.exists()


def test_gate_dirtied_during_call(tmp_path: Path, gate_repo) -> None:
    repo, sha = gate_repo
    client, _ = _client(tmp_path, repo, sha, mode="dirty_during")
    with pytest.raises(GateInfraError):
        _leaf(client, tmp_path)


def test_verdict_sha_must_match(tmp_path: Path, gate_repo) -> None:
    repo, sha = gate_repo
    client, _ = _client(tmp_path, repo, sha, mode="lie")
    with pytest.raises(GateInfraError):
        _leaf(client, tmp_path)


def test_missing_gate_repo_is_infra(tmp_path: Path) -> None:
    client, _ = _client(tmp_path, tmp_path / "nope", "0" * 40)
    with pytest.raises(GateInfraError):
        _leaf(client, tmp_path)


def test_verify_root_argv(tmp_path: Path, gate_repo) -> None:
    repo, sha = gate_repo
    client, marker = _client(tmp_path, repo, sha)
    v = client.verify_root(lean_proj=tmp_path / "lp", run_dir=tmp_path / "r", pid="P1",
                           node="P1.neg", side="negation", attempt="Work/P1.neg/Attempt.lean")
    assert v.result == GateResult.PASS
    args = json.loads(marker.read_text())
    assert args[0] == "verify-root"
    assert args[args.index("--side") + 1] == "negation"
    assert args[args.index("--node") + 1] == "P1.neg"
    assert "--stmt-file" not in args


def test_no_gate_repo_keeps_phase2_behaviour(tmp_path: Path) -> None:
    """fake_gate runs (no repo, no sha) must keep working for the mock E2E tests."""
    client = GateClient([sys.executable, "-m", "harness.testing.fake_gate"])
    assert client.argv_prefix[-1] == "harness.testing.fake_gate"
