"""③ Paper session for one node: sketch A/B → cross-attack → red team verdict (design §4).

The paper session never splits. The red team sees the comment-stripped statement, the sketches
and the attacks, but not the planner's intent or any earlier verdict (design §6).
"""

from __future__ import annotations

from harness.core.schemas import InputLayer, PaperVerdictOutput, RoleKind, TaskPacket
from harness.roles.common import (
    AgentCall,
    extract_json_object,
    non_empty_text,
    strip_lean_comments,
)


def run_paper_session(call: AgentCall, packet: TaskPacket) -> PaperVerdictOutput:
    dram = packet.to_dict()
    sketch_a = call(RoleKind.PAPER_SKETCH_A, "paper_sketch", InputLayer.DRAM, dram, non_empty_text)
    sketch_b = call(RoleKind.PAPER_SKETCH_B, "paper_sketch", InputLayer.DRAM, dram, non_empty_text)
    attack_a = call(
        RoleKind.PAPER_ATTACK_A, "paper_attack", InputLayer.DRAM,
        {**dram, "opponent_sketch": sketch_b}, non_empty_text,
    )
    attack_b = call(
        RoleKind.PAPER_ATTACK_B, "paper_attack", InputLayer.DRAM,
        {**dram, "opponent_sketch": sketch_a}, non_empty_text,
    )
    redteam_input = {
        "lean_stmt": strip_lean_comments(packet.lean_stmt),
        "k": packet.k,
        "sketches": [sketch_a, sketch_b],
        "attacks": [attack_a, attack_b],
    }

    def parse(raw: str) -> PaperVerdictOutput:
        return PaperVerdictOutput.from_dict(extract_json_object(raw), max_k=packet.k)

    return call(RoleKind.REDTEAM, "paper_redteam", InputLayer.DRAM, redteam_input, parse)
