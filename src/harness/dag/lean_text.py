"""Plain-text handling of Lean statements: preamble/declaration split, headers, forbidden tokens.

A node's statement is a single `theorem`/`lemma` declaration ending in `:= sorry`. A root's
statement is the whole locked file (Target.lean / Negation.lean): a *preamble* (imports, opens,
definitions) followed by the target declaration. Every node of a problem shares its root's
preamble.
"""

from __future__ import annotations

import re

from harness.roles.common import strip_lean_comments

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+(?P<name>[^\s:({\[⦃]+)",
    re.MULTILINE,
)
_SORRY_TAIL = re.compile(r":=\s*(?:by\s+)?sorry\s*$")

# Tokens no agent-written Lean may contain. Most are proof escapes; the `#eval` family runs
# code while the file elaborates, which matters because the gate builds untrusted files.
FORBIDDEN = {
    "sorry": r"\bsorry\b",
    "admit": r"\badmit\b",
    "axiom": r"\baxiom\b",
    "native_decide": r"\bnative_decide\b",
    "set_option": r"\bset_option\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"@\[\s*extern\b",
    "unsafe": r"\bunsafe\b",
    "opaque": r"\bopaque\b",
    "#eval": r"#eval\b",
    "#exit": r"#exit\b",
    "run_cmd": r"\brun_(?:cmd|tac|elab|meta)\b",
    "initialize": r"\b(?:builtin_)?initialize\b",
    "elab/macro/syntax": r"^\s*(?:elab|macro|syntax|macro_rules|elab_rules)\b",
    "import": r"^\s*import\b",
}


class LeanTextError(ValueError):
    pass


def split_preamble(src: str) -> tuple[str, str]:
    """(preamble, last theorem/lemma declaration). Concatenation gives back `src` exactly."""
    matches = list(DECL_RE.finditer(src))
    if not matches:
        raise LeanTextError("no theorem/lemma declaration found")
    start = matches[-1].start()
    return src[:start], src[start:]


def decl_name(decl: str) -> str:
    m = DECL_RE.search(decl)
    if m is None or decl[: m.start()].strip():
        raise LeanTextError("statement must start with a single theorem/lemma declaration")
    return m.group("name")


def decl_header(decl: str) -> str:
    """Everything before the final `:= sorry` (also accepts `:= by sorry`)."""
    m = _SORRY_TAIL.search(decl.rstrip())
    if m is None:
        raise LeanTextError("statement must end with `:= sorry`")
    return decl.rstrip()[: m.start()].rstrip()


def decl_type(decl: str) -> str:
    """Binders + type with the name removed and whitespace normalised (for empty-split checks)."""
    header = strip_lean_comments(decl_header(decl))
    m = DECL_RE.search(header)
    assert m is not None
    return re.sub(r"\s+", " ", header[m.end():]).strip()


def with_proof(decl: str, proof: str) -> str:
    return f"{decl_header(decl)} :=\n  {proof.strip()}"


def forbidden_tokens(src: str, *, allow: frozenset[str] = frozenset()) -> list[str]:
    text = strip_lean_comments(src)
    return [name for name, pat in FORBIDDEN.items()
            if name not in allow and re.search(pat, text, re.MULTILINE)]


def single_decl_count(src: str) -> int:
    return len(DECL_RE.findall(strip_lean_comments(src)))
