"""④ Sprint: hand the Register to the Lean agent (design §4, §5.5).

The agent's stdout is logged but never judged: only the gate's verdict on `write_path` counts
(design §1-4). The runner checks write scope and calls the gate afterwards.
"""

from __future__ import annotations

from harness.core.schemas import InputLayer, RegisterPacket, RoleKind
from harness.roles.common import AgentCall


def run_prover(call: AgentCall, register: RegisterPacket) -> str:
    return call(RoleKind.LEAN, "prover", InputLayer.REGISTER, register.to_dict(), lambda raw: raw)
