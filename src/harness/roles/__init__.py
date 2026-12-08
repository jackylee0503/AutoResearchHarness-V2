"""Agent roles: prompt payload assembly and output validation only. Roles never write (§6)."""

from harness.roles.common import (
    AgentCall,
    AgentCallError,
    extract_json_object,
    strip_lean_comments,
)
from harness.roles.paper import run_paper_session
from harness.roles.scheduler import run_scheduler, validate_choice
from harness.roles.sprint import run_prover

__all__ = [
    "AgentCall",
    "AgentCallError",
    "extract_json_object",
    "run_paper_session",
    "run_prover",
    "run_scheduler",
    "strip_lean_comments",
    "validate_choice",
]
