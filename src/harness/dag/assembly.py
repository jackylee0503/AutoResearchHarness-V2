"""Split check, whole-tree re-verification and upward assembly (design §3, §3.1, §5.6).

* `check_split`: static rules for a proposed split (statement shape, no empty split, unique
  names, no forbidden tokens in the skeleton). The Lean part is the tree check below, run on
  the state the split would produce.
* `verify_tree`: principle 2 of §5.6. Every live node must hang off the locked root through
  passed splits, and the whole live tree, assembled into one Lean file (leaves as `sorry`,
  split nodes proved by their skeleton), must typecheck with `sorry` only at leaves.
* `assemble_parent_proof`: once every child is PROVED, the parent's proof file is the problem
  preamble + the children's proofs + the parent proved by its skeleton. The gate judges it.
"""

from __future__ import annotations

from dataclasses import dataclass

from harness.core.hashing import sha256_text
from harness.core.schemas import Blueprint, BlueprintNode, NodeStatus, SplitChildSpec
from harness.dag.lean_check import LeanChecker
from harness.dag.lean_text import (
    DECL_RE,
    LeanTextError,
    decl_header,
    decl_name,
    decl_type,
    forbidden_tokens,
    single_decl_count,
    split_preamble,
    with_proof,
)


class SplitRejected(ValueError):
    pass


class AssemblyError(ValueError):
    pass


# ---- node text --------------------------------------------------------------
def root_of(bp: Blueprint, nid: str) -> BlueprintNode:
    node = bp.nodes[nid]
    while node.parent is not None:
        node = bp.nodes[node.parent]
    return node


def decl_of(node: BlueprintNode) -> str:
    return split_preamble(node.lean_stmt)[1] if node.parent is None else node.lean_stmt


def preamble_of(bp: Blueprint, nid: str) -> str:
    return split_preamble(root_of(bp, nid).lean_stmt)[0]


def full_stmt(bp: Blueprint, nid: str) -> str:
    """Self-contained statement file for a node: problem preamble + its declaration."""
    node = bp.nodes[nid]
    return node.lean_stmt if node.parent is None else preamble_of(bp, nid) + node.lean_stmt


def _is_internal(node: BlueprintNode) -> bool:
    return node.skeleton is not None and bool(node.children)


# ---- split ------------------------------------------------------------------
def check_split(bp: Blueprint, parent_id: str, skeleton: str, children: list[SplitChildSpec]) -> None:
    parent = bp.nodes[parent_id]
    if parent.status != NodeStatus.OPEN:
        raise SplitRejected(f"{parent_id} is {parent.status.value}, only OPEN nodes can be split")
    parent_type = decl_type(decl_of(parent))
    taken = {decl_name(decl_of(n)) for n in bp.nodes.values()}
    for i, spec in enumerate(children):
        where = f"child {i + 1}"
        try:
            if single_decl_count(spec.lean_stmt) != 1:
                raise SplitRejected(f"{where}: must be exactly one theorem/lemma")
            name, ctype, header = decl_name(spec.lean_stmt), decl_type(spec.lean_stmt), decl_header(spec.lean_stmt)
        except LeanTextError as exc:
            raise SplitRejected(f"{where}: {exc}") from exc
        if bad := forbidden_tokens(header):
            raise SplitRejected(f"{where}: forbidden tokens {bad}")
        if ctype == parent_type:
            raise SplitRejected(f"{where}: empty split, `{name}` restates the parent")
        if name in taken:
            raise SplitRejected(f"{where}: name `{name}` already used in this problem")
        taken.add(name)
    if bad := forbidden_tokens(skeleton):
        raise SplitRejected(f"skeleton: forbidden tokens {bad}")
    if DECL_RE.search(skeleton):
        raise SplitRejected("skeleton must be a proof term or tactic block, not declarations")


def child_nodes(parent: BlueprintNode, children: list[SplitChildSpec], ids: list[str],
                cycle: int) -> list[BlueprintNode]:
    return [
        BlueprintNode(id=cid, parent=parent.id, children=[], status=NodeStatus.OPEN,
                      informal=spec.informal, lean_stmt=spec.lean_stmt,
                      lean_stmt_sha=sha256_text(spec.lean_stmt), split_check=None,
                      depth=parent.depth + 1, visits=0, attempts=0, created_cycle=cycle)
        for cid, spec in zip(ids, children, strict=True)
    ]


# ---- whole tree -------------------------------------------------------------
def _postorder(bp: Blueprint, root_id: str) -> list[str]:
    out: list[str] = []

    def visit(nid: str) -> None:
        node = bp.nodes[nid]
        if _is_internal(node):
            for cid in node.children:
                visit(cid)
        out.append(nid)

    visit(root_id)
    return out


def live_nodes(bp: Blueprint) -> list[str]:
    """Nodes still attached to a root through passed splits (what a PARTIAL result submits)."""
    roots = [r for r in (bp.target_root_id, bp.negation_root_id) if r is not None]
    return [nid for rid in roots for nid in _postorder(bp, rid)]


@dataclass(frozen=True)
class TreeSource:
    source: str
    name_line: dict[str, int]  # node id → 1-based line of its declaration name


def tree_source(bp: Blueprint, root_id: str) -> TreeSource:
    preamble, _ = split_preamble(bp.nodes[root_id].lean_stmt)
    src = preamble.rstrip() + "\n\n" if preamble.strip() else ""
    lines: dict[str, int] = {}
    for nid in _postorder(bp, root_id):
        node = bp.nodes[nid]
        text = with_proof(decl_of(node), node.skeleton) if _is_internal(node) else decl_of(node).rstrip()
        m = DECL_RE.search(text)
        assert m is not None
        lines[nid] = src.count("\n") + text[: m.start("name")].count("\n") + 1
        src += text + "\n\n"
    return TreeSource(source=src, name_line=lines)


def structural_problems(bp: Blueprint, locked_shas: dict[str, str] | None = None) -> list[str]:
    problems: list[str] = []
    roots = [r for r in (bp.target_root_id, bp.negation_root_id) if r is not None]
    reachable: set[str] = set()
    for rid in roots:
        root = bp.nodes[rid]
        if locked_shas is not None and locked_shas.get(rid) != root.lean_stmt_sha:
            problems.append(f"root {rid} statement sha differs from the locked file")
        reachable.update(_postorder(bp, rid))
    for nid, node in bp.nodes.items():
        if sha256_text(node.lean_stmt) != node.lean_stmt_sha:
            problems.append(f"{nid}: lean_stmt_sha does not match lean_stmt")
        if nid not in reachable and node.status not in (NodeStatus.DEAD, NodeStatus.PROVED, NodeStatus.BLOCKED):
            problems.append(f"{nid} is {node.status.value} but not attached to a root")
        if nid in reachable and node.status == NodeStatus.SPLIT and not _is_internal(node):
            problems.append(f"{nid} is SPLIT without children or skeleton")
        if nid in reachable and _is_internal(node):
            for cid in node.children:
                child = bp.nodes.get(cid)
                if child is None or child.parent != nid or child.status == NodeStatus.DEAD:
                    problems.append(f"{nid}: child {cid} is missing, foreign or DEAD")
    return problems


def verify_tree(bp: Blueprint, checker: LeanChecker | None, *, locked_shas: dict[str, str] | None = None,
                root_ids: list[str] | None = None) -> list[str]:
    """[] if the tree is sound. With `checker=None` only the structure is checked."""
    problems = structural_problems(bp, locked_shas)
    if problems or checker is None:
        return problems
    for rid in root_ids or [r for r in (bp.target_root_id, bp.negation_root_id) if r is not None]:
        if not _is_internal(bp.nodes[rid]):
            continue  # nothing split yet: the locked root alone has nothing to assemble
        tree = tree_source(bp, rid)
        result = checker.check(tree.source)
        problems += [f"{rid} tree: {e}" for e in result.errors]
        problems += [f"{nid}: skeleton relies on sorry" for nid in _postorder(bp, rid)
                     if _is_internal(bp.nodes[nid]) and tree.name_line[nid] in result.sorry_lines]
    return problems


# ---- upward -----------------------------------------------------------------
def assemble_parent_proof(bp: Blueprint, parent_id: str, child_proofs: dict[str, str]) -> str:
    parent = bp.nodes[parent_id]
    if not _is_internal(parent):
        raise AssemblyError(f"{parent_id} has no split to assemble")
    preamble = preamble_of(bp, parent_id)
    bodies: list[str] = []
    for cid in parent.children:
        text = child_proofs[cid]
        if not text.startswith(preamble):
            raise AssemblyError(f"{cid}: proof does not start with the problem preamble")
        body = text[len(preamble):].strip()
        if bad := forbidden_tokens(body):
            raise AssemblyError(f"{cid}: forbidden tokens {bad} in proof body")
        bodies.append(body)
    return preamble + "\n\n".join([*bodies, with_proof(decl_of(parent), parent.skeleton or "")]) + "\n"
