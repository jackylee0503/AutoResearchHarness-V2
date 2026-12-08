"""Gate CLI contract (plan §3.1): exit code and JSON verdict must agree."""

from __future__ import annotations

import json

import pytest

from harness.gate_client import GateInfraError, GateResult, parse_verdict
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
