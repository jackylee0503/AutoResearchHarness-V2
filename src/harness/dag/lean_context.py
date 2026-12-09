"""Lightweight local Lean definition extractor for Paper session context.

Reads `import ...` lines from a node's `lean_stmt`, locates the corresponding local `.lean`
files under `lean_proj` (and their transitive local imports), and extracts referenced
`structure`, `class`, `inductive`, `abbrev`, and `def` declarations so Paper agents never
hallucinate or reject statements due to missing definitions.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)", re.MULTILINE)
_DECL_START_RE = re.compile(
    r"^(?:(?:noncomputable|private|protected|partial)\s+)*"
    r"(structure|class|inductive|abbrev|def)\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)
_TOP_CMD_RE = re.compile(
    r"^(?:(?:noncomputable|private|protected|partial|local|scoped)\s+)*"
    r"(?:structure|class|inductive|abbrev|def|theorem|lemma|instance|example|"
    r"axiom|opaque|namespace|end|section|open|variable|universe|attribute|"
    r"set_option|import|export|notation|macro|syntax|elab|#|@\[|/-!)"
)
_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")

# Common Lean / Mathlib keywords that should never trigger broad matches
_STOP_IDENTS = frozenset({
    "import", "open", "namespace", "end", "section", "variable", "universe",
    "theorem", "lemma", "def", "structure", "class", "inductive", "abbrev",
    "where", "extends", "by", "sorry", "fun", "let", "in", "if", "then", "else",
    "match", "with", "for", "do", "return", "have", "show", "from", "exact",
    "Prop", "Type", "Sort", "Nat", "Int", "Real", "Bool", "List", "Option",
    "Fin", "Set", "True", "False", "And", "Or", "Not", "Exists", "NeZero",
    "a", "b", "c", "d", "e", "f", "g", "h", "i", "k", "m", "n", "p", "q", "r",
    "s", "t", "u", "v", "w", "x", "y", "z", "G", "P", "R", "S", "T", "U", "V",
    "h0", "h1", "hp", "hq", "hg", "hP", "hG", "hθ", "hδ", "hπ", "hρ", "Index",
})


@dataclass(frozen=True)
class _Decl:
    module: str
    kind: str
    name: str
    short_name: str
    text: str


def _module_to_path(lean_proj: Path, module: str) -> Path | None:
    rel = Path(*module.split(".")).with_suffix(".lean")
    cand = lean_proj / rel
    return cand if cand.is_file() else None


def _collect_local_modules(
    lean_proj: Path,
    root_imports: list[str],
    *,
    max_depth: int = 3,
    max_files: int = 40,
) -> list[tuple[str, Path]]:
    seen: set[str] = set()
    found: list[tuple[str, Path]] = []
    frontier = [(m, 0) for m in root_imports]
    while frontier and len(found) < max_files:
        mod, depth = frontier.pop(0)
        if mod in seen:
            continue
        seen.add(mod)
        path = _module_to_path(lean_proj, mod)
        if path is None:
            continue
        found.append((mod, path))
        if depth < max_depth:
            try:
                head = path.read_text(encoding="utf-8", errors="ignore")[:8192]
            except OSError:
                continue
            for sub in _IMPORT_RE.findall(head):
                if sub not in seen:
                    frontier.append((sub, depth + 1))
    return found


def _extract_decls_from_file(module: str, path: Path, *, max_decl_lines: int = 40) -> list[_Decl]:
    try:
        lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
    except OSError:
        return []
    decls: list[_Decl] = []
    i, n = 0, len(lines)
    while i < n:
        m = _DECL_START_RE.match(lines[i])
        if not m:
            i += 1
            continue
        kind, raw_name = m.group(1), m.group(2)
        start = i
        i += 1
        while i < n and (i - start) < max_decl_lines:
            line = lines[i]
            if line and not line[0].isspace() and _TOP_CMD_RE.match(line):
                break
            i += 1
        # Trim trailing blank lines and trailing single-line comments
        end = i
        while end > start + 1 and (not lines[end - 1].strip() or lines[end - 1].lstrip().startswith("--")):
            end -= 1
        body = "\n".join(lines[start:end]).rstrip()
        if end < i and (end - start) >= max_decl_lines:
            body += "\n  -- (truncated)"
        short = raw_name.rsplit(".", 1)[-1]
        decls.append(_Decl(module=module, kind=kind, name=raw_name, short_name=short, text=body))
    return decls


def _identifiers(text: str) -> set[str]:
    return {tok for tok in _IDENT_RE.findall(text) if len(tok) >= 2 and tok not in _STOP_IDENTS}


def extract_lean_context(
    lean_proj: Path,
    lean_stmt: str,
    *,
    max_chars: int = 12000,
) -> str:
    """Return a concise Lean snippet of local definitions referenced by `lean_stmt`.

    Returns `""` when `lean_proj` has no matching local imports or declarations.
    """
    imports = _IMPORT_RE.findall(lean_stmt)
    if not imports:
        return ""
    modules = _collect_local_modules(lean_proj, imports)
    if not modules:
        return ""

    all_decls: list[_Decl] = []
    for mod, path in modules:
        all_decls.extend(_extract_decls_from_file(mod, path))
    if not all_decls:
        return ""

    # 0-hop: directly referenced in lean_stmt
    direct_ids = _identifiers(lean_stmt)
    direct: list[_Decl] = []
    rest: list[_Decl] = []
    for d in all_decls:
        if d.name in direct_ids or d.short_name in direct_ids:
            direct.append(d)
        else:
            rest.append(d)

    # 1-hop: structures/defs referenced inside the directly-matched declarations
    hop1_ids: set[str] = set()
    for d in direct:
        hop1_ids |= _identifiers(d.text)
    hop1 = [d for d in rest if d.name in hop1_ids or d.short_name in hop1_ids]

    ordered = direct + hop1
    if not ordered:
        return ""

    chunks: list[str] = []
    used = 0
    seen_keys: set[tuple[str, str]] = set()
    for d in ordered:
        key = (d.module, d.name)
        if key in seen_keys:
            continue
        seen_keys.add(key)
        block = f"-- from {d.module}\n{d.text}"
        if used + len(block) + 2 > max_chars:
            if not chunks:
                chunks.append(block[: max(0, max_chars - 20)] + "\n-- (truncated)")
            break
        chunks.append(block)
        used += len(block) + 2
    return "\n\n".join(chunks)
