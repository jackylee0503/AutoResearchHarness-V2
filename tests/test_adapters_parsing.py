"""Phase 4: real CLI adapters (claude / codex / gemini), tested offline against captured JSON.

Contract (every module `harness.pools.adapters.<kind>`, kind ∈ {claude, codex, gemini}):
- `parse_result(proc: ProcessResult) -> AdapterResult` maps one finished CLI process to the
  common result. Tokens are `cli_reported` or all-null: never estimated (§7.1, phase0_findings §2).
  A rate-limit (HTTP 429 or a subscription usage-limit message) is `CallExit.RATE_LIMITED`.
  A timeout (`proc.returncode is None`) is `CallExit.TIMEOUT`. Any other failure is not OK.
  `raw_log` always keeps the raw stdout so the archive holds the evidence.
- `<Kind>Adapter(name, *, model, command=None)`: `command` overrides the executable argv prefix
  (default e.g. `["claude"]`), so tests can point it at a stub. `argv(role) -> list[str]` is the
  argument list after the prefix. The prompt goes in on stdin, never in argv.
- `harness.pools.adapters.ADAPTER_KINDS` maps the pool-file `"adapter"` value to the class.

Fixtures: `tests/fixtures/cli/<kind>_*.json` + sibling `<same>.expected.json`. Dropping in a new
captured sample with its expected sidecar adds a test case; no code change needed. `*.synthetic.*`
fixtures are hand-made until a real capture exists.
"""

from __future__ import annotations

import importlib
import json
import sys
from pathlib import Path

import pytest

from harness.core.proc import ProcessResult
from harness.core.schemas import CallExit, RoleKind

CLI = Path(__file__).parent / "fixtures" / "cli"
KINDS = ("claude", "codex", "gemini")


def _cases() -> list:
    cases = []
    for kind in KINDS:
        found = sorted(p for p in CLI.glob(f"{kind}_*.json") if not p.name.endswith(".expected.json"))
        for sample in found:
            expected = sample.with_name(sample.name.removesuffix(".json") + ".expected.json")
            cases.append(pytest.param(kind, sample, expected, id=sample.stem))
        if not found:
            cases.append(pytest.param(kind, None, None, id=f"{kind}-no-sample", marks=pytest.mark.skip(
                reason=f"{kind}: no captured CLI sample yet (Phase 0 leftover: install + smoke run)")))
    return cases


def _parse(kind: str):
    return importlib.import_module(f"harness.pools.adapters.{kind}").parse_result


@pytest.mark.parametrize(("kind", "sample", "expected_path"), _cases())
def test_captured_output_parses_to_expected(kind: str, sample: Path, expected_path: Path) -> None:
    assert expected_path.exists(), f"{sample.name} needs a sidecar {expected_path.name}"
    expected = json.loads(expected_path.read_text(encoding="utf-8"))
    raw = sample.read_text(encoding="utf-8")
    result = _parse(kind)(ProcessResult(expected["returncode"], raw, ""))

    assert result.exit_kind == CallExit(expected["exit"])
    assert raw.strip() in result.raw_log
    if "stdout" in expected:
        assert result.stdout == expected["stdout"]
    if "model" in expected:
        assert result.model == expected["model"]
    if "tokens" in expected:
        t = result.tokens
        got = {"input": t.input, "cached_input": t.cached_input, "output": t.output,
               "reasoning": t.reasoning, "source": t.source}
        assert got == expected["tokens"]


# ---------------------------------------------------------------- claude specifics

def _claude_sample() -> dict:
    return json.loads((CLI / "claude_print_json.sample.json").read_text(encoding="utf-8"))


def test_claude_token_mapping_follows_phase0_findings() -> None:
    from harness.pools.adapters.claude import parse_result

    data = _claude_sample()
    data["usage"].update(input_tokens=10, cache_creation_input_tokens=5, cache_read_input_tokens=7,
                         output_tokens=3)
    data["usage"]["output_tokens_details"]["thinking_tokens"] = 2
    t = parse_result(ProcessResult(0, json.dumps(data), "")).tokens
    assert (t.input, t.cached_input, t.output, t.reasoning, t.source) == (15, 7, 3, 2, "cli_reported")


def test_claude_missing_usage_means_null_tokens_not_estimates() -> None:
    from harness.pools.adapters.claude import parse_result

    data = _claude_sample()
    del data["usage"]
    del data["modelUsage"]
    result = parse_result(ProcessResult(0, json.dumps(data), ""))
    assert result.exit_kind == CallExit.OK
    t = result.tokens
    assert (t.input, t.cached_input, t.output, t.reasoning, t.source) == (None, None, None, None, None)


def test_claude_missing_thinking_details_leaves_reasoning_null() -> None:
    from harness.pools.adapters.claude import parse_result

    data = _claude_sample()
    del data["usage"]["output_tokens_details"]
    t = parse_result(ProcessResult(0, json.dumps(data), "")).tokens
    assert t.reasoning is None and t.output == 9 and t.source == "cli_reported"


@pytest.mark.parametrize(
    ("returncode", "stdout"),
    [
        (0, "this is not json"),
        (0, "[1, 2, 3]"),
        (1, ""),
        (2, json.dumps({**_claude_sample(), "is_error": True, "api_error_status": 500,
                        "result": "API Error: 500 internal"})),
    ],
    ids=["non-json", "non-object", "empty-crash", "api-500"],
)
def test_claude_failures_are_not_ok_and_not_rate_limited(returncode: int, stdout: str) -> None:
    from harness.pools.adapters.claude import parse_result

    result = parse_result(ProcessResult(returncode, stdout, "boom"))
    assert result.exit_kind not in (CallExit.OK, CallExit.RATE_LIMITED)
    assert stdout in result.raw_log and "boom" in result.raw_log


def test_claude_is_error_with_zero_exit_is_still_not_ok() -> None:
    from harness.pools.adapters.claude import parse_result

    data = {**_claude_sample(), "is_error": True, "subtype": "error_max_turns"}
    assert parse_result(ProcessResult(0, json.dumps(data), "")).exit_kind != CallExit.OK


def test_timeout_is_timeout_for_every_adapter() -> None:
    for kind in KINDS:
        try:
            parse = _parse(kind)
        except ModuleNotFoundError:
            pytest.fail(f"adapter module harness.pools.adapters.{kind} is missing")
        result = parse(ProcessResult(None, "partial", ""))
        assert result.exit_kind == CallExit.TIMEOUT, kind
        assert result.tokens.source is None, kind


def test_claude_argv_restricts_tools_by_role() -> None:
    from harness.pools.adapters.claude import ClaudeAdapter

    a = ClaudeAdapter("claude", model="claude-sonnet-5-5")
    for role in RoleKind:
        argv = a.argv(role.value)
        assert "-p" in argv
        assert argv[argv.index("--output-format") + 1] == "json"
        assert "--no-session-persistence" in argv
        assert argv[argv.index("--model") + 1] == "claude-sonnet-5-5"
        if role == RoleKind.LEAN:
            # The Lean agent edits Attempt.lean, so it needs (restricted) tools, not none.
            assert not ("--tools" in argv and argv[argv.index("--tools") + 1] == "")
            assert "--allowedTools" in argv or "--tools" in argv
        else:
            # Paper / scheduler / redteam answer in text only: no tools at all.
            assert argv[argv.index("--tools") + 1] == ""


# ---------------------------------------------------------------- run() through a stub executable

_STUB = """
import json, os, pathlib, sys, time
out = pathlib.Path(sys.argv[1]); mode = sys.argv[2]
out.write_text(json.dumps({"argv": sys.argv[3:], "stdin": sys.stdin.read(), "cwd": os.getcwd()}))
if mode == "sleep":
    time.sleep(30)
sys.stdout.write(pathlib.Path(__file__).with_name("reply.json").read_text())
"""


@pytest.fixture
def claude_stub(tmp_path: Path):
    from harness.pools.adapters.claude import ClaudeAdapter

    stub_dir = tmp_path / "stub"
    stub_dir.mkdir()
    (stub_dir / "stub.py").write_text(_STUB)
    (stub_dir / "reply.json").write_text((CLI / "claude_print_json.sample.json").read_text())
    record = tmp_path / "record.json"

    def make(mode: str = "ok") -> ClaudeAdapter:
        return ClaudeAdapter("claude", model="claude-haiku-5-5",
                             command=[sys.executable, str(stub_dir / "stub.py"), str(record), mode])

    return make, record


def test_claude_run_sends_prompt_on_stdin_in_cwd(tmp_path: Path, claude_stub) -> None:
    make, record = claude_stub
    cwd = tmp_path / "agent_cwd"
    cwd.mkdir()
    prompt = "PROVE THIS " + "x" * 200_000  # too long for argv on some systems; stdin is the path

    result = make().run(prompt, role="paper.sketchA", cwd=cwd, timeout_s=30)

    seen = json.loads(record.read_text())
    assert seen["stdin"] == prompt
    assert all(prompt[:20] not in arg for arg in seen["argv"])
    assert Path(seen["cwd"]).resolve() == cwd.resolve()
    assert result.exit_kind == CallExit.OK and result.stdout == '{"ok": true}'
    assert result.tokens.source == "cli_reported" and result.tokens.input == 3472


def test_claude_run_timeout_kills_and_reports_timeout(tmp_path: Path, claude_stub) -> None:
    make, _ = claude_stub
    result = make("sleep").run("p", role="lean", cwd=tmp_path, timeout_s=1.0)
    assert result.exit_kind == CallExit.TIMEOUT
    assert result.tokens.source is None


# ---------------------------------------------------------------- pool file wiring

def test_pool_file_builds_real_adapters(tmp_path: Path) -> None:
    from harness.pools.adapters import ADAPTER_KINDS
    from harness.pools.router import load_router

    assert set(KINDS) <= set(ADAPTER_KINDS)
    pools = {
        "pools": {
            "claude": {"adapter": "claude", "model": "claude-sonnet-5-5"},
            "codex": {"adapter": "codex", "model": "gpt-x"},
            "gemini": {"adapter": "gemini", "model": "gemini-x"},
        },
        "roles": {
            "scheduler": "claude", "paper.sketchA": "claude", "paper.attackA": "claude",
            "paper.sketchB": "codex", "paper.attackB": "codex", "redteam": "gemini", "lean": "codex",
        },
    }
    path = tmp_path / "pools.json"
    path.write_text(json.dumps(pools))
    router = load_router(path)
    pool, adapter = router.adapter_for(RoleKind.REDTEAM)
    assert pool == "gemini" and isinstance(adapter, ADAPTER_KINDS["gemini"])
    assert isinstance(router.adapter_for(RoleKind.SCHEDULER)[1], ADAPTER_KINDS["claude"])


def test_pool_file_rejects_real_adapter_without_model(tmp_path: Path) -> None:
    from harness.pools.router import PoolConfigError, load_router

    pools = {"pools": {k: {"adapter": "mock", "script": "s.json"} for k in "ab"} |
             {"c": {"adapter": "claude"}},
             "roles": {"scheduler": "a", "paper.sketchA": "a", "paper.attackA": "a",
                       "paper.sketchB": "b", "paper.attackB": "b", "redteam": "c", "lean": "b"}}
    (tmp_path / "s.json").write_text("{}")
    (tmp_path / "pools.json").write_text(json.dumps(pools))
    with pytest.raises(PoolConfigError, match="model"):
        load_router(tmp_path / "pools.json")


def test_claude_model_is_the_one_that_wrote_the_output_not_the_first_listed() -> None:
    from harness.pools.adapters.claude import parse_result

    data = _claude_sample()
    data["modelUsage"] = {
        "claude-haiku-5-5": {"outputTokens": 40, "canonicalModel": "claude-haiku-5-5"},
        "claude-opus-5-5": {"outputTokens": 4000, "canonicalModel": "claude-opus-5-5"},
    }
    assert parse_result(ProcessResult(0, json.dumps(data), "")).model == "claude-opus-5-5"
    # On a short call the auxiliary request can out-write the main model.
    data["modelUsage"]["claude-opus-5-5"]["outputTokens"] = 4
    assert parse_result(ProcessResult(0, json.dumps(data), ""), default_model="opus").model == "claude-opus-5-5"
    assert parse_result(ProcessResult(0, json.dumps(data), ""), default_model="haiku").model == "claude-haiku-5-5"


def test_claude_worker_env_disables_auto_memory(monkeypatch, tmp_path) -> None:
    from harness.pools.adapters import claude as mod

    seen = {}

    def fake_run_process(argv, *, cwd, stdin_text, timeout_s, env=None):
        seen["env"] = env
        raise RuntimeError("stop")

    monkeypatch.setattr(mod, "run_process", fake_run_process)
    try:
        mod.ClaudeAdapter("c", model="opus").run("x", role="lean", cwd=tmp_path, timeout_s=1)
    except RuntimeError:
        pass
    assert seen["env"]["CLAUDE_CODE_DISABLE_AUTO_MEMORY"] == "1"
    assert "PATH" in seen["env"]
