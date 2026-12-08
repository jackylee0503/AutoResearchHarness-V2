"""Split check, whole-tree assembly check and upward assembly (design §3, §3.1, §5.6)."""

from __future__ import annotations

import shutil
from dataclasses import replace
from pathlib import Path

import pytest

from harness.core.hashing import sha256_text
from harness.core.schemas import (
    Blueprint,
    BlueprintNode,
    NodeStatus,
    ProblemOutcome,
    RootKind,
    SplitChildSpec,
)
from harness.dag.assembly import (
    AssemblyError,
    SplitRejected,
    assemble_parent_proof,
    check_split,
    child_nodes,
    full_stmt,
    tree_source,
    verify_tree,
)
from harness.dag.lean_check import FakeLeanChecker, LeanFileChecker, parse_diagnostics
from harness.dag.lean_text import decl_type, forbidden_tokens, split_preamble

needs_lean = pytest.mark.skipif(shutil.which("lean") is None, reason="Lean toolchain not installed")

PREAMBLE = "-- problem P1\nopen Nat\n\n"
TARGET = PREAMBLE + "theorem target (p q r : Prop) (hpq : p → q) (hqr : q → r) : p → r := sorry\n"
STEP1 = "theorem step1 (p q : Prop) (h : p → q) : p → q := sorry"
STEP2 = "theorem step2 (q r : Prop) (h : q → r) : q → r := sorry"
SKELETON = "fun hp => step2 q r hqr (step1 p q hpq hp)"
CHILDREN = [SplitChildSpec("first hop", STEP1), SplitChildSpec("second hop", STEP2)]


def root_bp(stmt: str = TARGET) -> Blueprint:
    root = BlueprintNode(id="P1.root", parent=None, children=[], status=NodeStatus.OPEN, informal="",
                         lean_stmt=stmt, lean_stmt_sha=sha256_text(stmt), split_check=None, depth=0,
                         visits=0, attempts=0, created_cycle=0, root_kind=RootKind.TARGET)
    return Blueprint(pid="P1", target_root_id=root.id, target_sha=root.lean_stmt_sha, negation_root_id=None,
                     negation_sha=None, outcome=ProblemOutcome.IN_PROGRESS, nodes={root.id: root})


def split_bp(skeleton: str = SKELETON, children: list[SplitChildSpec] = CHILDREN) -> Blueprint:
    bp = root_bp()
    root = bp.nodes["P1.root"]
    kids = child_nodes(root, children, [f"P1.n{i + 1}" for i in range(len(children))], cycle=2)
    nodes = {**bp.nodes, **{k.id: k for k in kids}}
    nodes["P1.root"] = replace(root, status=NodeStatus.SPLIT, children=[k.id for k in kids], skeleton=skeleton)
    return replace(bp, nodes=nodes)


# ---- text -------------------------------------------------------------------
def test_preamble_split_round_trips() -> None:
    pre, decl = split_preamble(TARGET)
    assert pre == PREAMBLE and pre + decl == TARGET
    assert full_stmt(split_bp(), "P1.n1") == PREAMBLE + STEP1


def test_decl_type_ignores_name_and_whitespace() -> None:
    assert decl_type("theorem a (x : Nat) :\n  x = x := sorry") == decl_type("lemma b (x : Nat) : x = x := by sorry")


def test_forbidden_tokens_ignore_comments() -> None:
    assert forbidden_tokens("-- sorry\n/- #eval 1 -/ rfl") == []
    assert forbidden_tokens("by\n  #eval 1\n  exact rfl") == ["#eval"]


def test_parse_real_lean_diagnostics() -> None:
    out = "A.lean:1:8: warning: declaration uses `sorry`\nA.lean:5:2: error: unknown identifier 'x'\n"
    assert parse_diagnostics(out) == (["line 5: unknown identifier 'x'"], [1])


# ---- split rules -------------------------------------------------------------
def test_valid_split_passes_static_rules() -> None:
    check_split(root_bp(), "P1.root", SKELETON, CHILDREN)


@pytest.mark.parametrize(
    ("skeleton", "children", "message"),
    [
        (SKELETON, [SplitChildSpec("renamed", "theorem t2 (p q r : Prop) (hpq : p → q) (hqr : q → r) : "
                                               "p → r := sorry")], "empty split"),
        (SKELETON, [CHILDREN[0], SplitChildSpec("dup", STEP1)], "already used"),
        (SKELETON, [SplitChildSpec("clash", "theorem target (x : Nat) : x = x := sorry")], "already used"),
        (SKELETON, [SplitChildSpec("proved", "theorem s (x : Nat) : x = x := rfl")], "end with"),
        (SKELETON, [SplitChildSpec("two", STEP1 + "\n" + STEP2)], "exactly one"),
        ("by sorry", CHILDREN, "forbidden"),
        ("by\n  #eval 1\n  exact step1", CHILDREN, "forbidden"),
        ("theorem x : True := trivial", CHILDREN, "not declarations"),
    ],
)
def test_bad_splits_are_rejected(skeleton: str, children: list[SplitChildSpec], message: str) -> None:
    with pytest.raises(SplitRejected, match=message):
        check_split(root_bp(), "P1.root", skeleton, children)


def test_only_open_nodes_can_be_split() -> None:
    with pytest.raises(SplitRejected, match="only OPEN"):
        check_split(split_bp(), "P1.root", SKELETON, CHILDREN)


# ---- whole tree --------------------------------------------------------------
def test_tree_source_puts_children_before_parent() -> None:
    tree = tree_source(split_bp(), "P1.root")
    assert tree.source.startswith(PREAMBLE.rstrip())
    assert tree.name_line["P1.n1"] < tree.name_line["P1.n2"] < tree.name_line["P1.root"]
    assert SKELETON in tree.source


def test_tree_check_with_fake_checker() -> None:
    locked = {"P1.root": sha256_text(TARGET)}
    assert verify_tree(split_bp(), FakeLeanChecker(), locked_shas=locked) == []
    assert verify_tree(split_bp("FAKE_ERROR"), FakeLeanChecker(), locked_shas=locked)
    assert "relies on sorry" in verify_tree(split_bp("by sorry"), FakeLeanChecker())[0]


def test_tree_structure_problems() -> None:
    bp = split_bp()
    assert verify_tree(bp, None, locked_shas={"P1.root": "0" * 64})[0].startswith("root P1.root")
    orphan = replace(bp.nodes["P1.n1"], id="P1.n9", parent="P1.n1")
    assert "not attached" in verify_tree(replace(bp, nodes={**bp.nodes, "P1.n9": orphan}), None)[0]
    tampered = replace(bp.nodes["P1.n1"], lean_stmt=STEP1.replace("p → q :=", "True :="))
    assert "sha" in verify_tree(replace(bp, nodes={**bp.nodes, "P1.n1": tampered}), None)[0]


# ---- upward ------------------------------------------------------------------
PROOF1 = PREAMBLE + "theorem step1 (p q : Prop) (h : p → q) : p → q := h\n"
PROOF2 = PREAMBLE + "namespace Aux_step2\ntheorem helper (q r : Prop) (h : q → r) : q → r := h\nend Aux_step2\n\n" \
                    "theorem step2 (q r : Prop) (h : q → r) : q → r := Aux_step2.helper q r h\n"


def test_assemble_parent_proof_hoists_one_preamble() -> None:
    src = assemble_parent_proof(split_bp(), "P1.root", {"P1.n1": PROOF1, "P1.n2": PROOF2})
    assert src.startswith(PREAMBLE) and src.count("open Nat") == 1
    assert src.rstrip().endswith(SKELETON)


def test_assemble_rejects_proof_without_preamble() -> None:
    with pytest.raises(AssemblyError, match="preamble"):
        assemble_parent_proof(split_bp(), "P1.root", {"P1.n1": PROOF1.replace("open Nat", ""), "P1.n2": PROOF2})


# ---- real Lean -----------------------------------------------------------------
@needs_lean
def test_real_lean_accepts_valid_tree(tmp_path: Path) -> None:
    assert verify_tree(split_bp(), LeanFileChecker(tmp_path)) == []


@needs_lean
@pytest.mark.parametrize(
    "skeleton",
    [
        "fun hp => step1 p q hpq hp",       # proves q, not r: type error
        "fun hp => step2 q r hqr hp",       # wrong argument
        "by\n    intro hp\n    exact absurd hp (by sorry)",  # forbidden in static check, here sorry
    ],
)
def test_real_lean_rejects_broken_skeleton(tmp_path: Path, skeleton: str) -> None:
    assert verify_tree(split_bp(skeleton), LeanFileChecker(tmp_path)) != []


@needs_lean
def test_real_lean_rejects_weakened_children(tmp_path: Path) -> None:
    """Children that are trivially true cannot be glued into the parent."""
    weak = [SplitChildSpec("weak", "theorem w1 (p : Prop) : p → True := sorry")]
    problems = verify_tree(split_bp("fun hp => w1 p hp", weak), LeanFileChecker(tmp_path))
    assert problems


@needs_lean
def test_real_lean_compiles_assembled_parent(tmp_path: Path) -> None:
    src = assemble_parent_proof(split_bp(), "P1.root", {"P1.n1": PROOF1, "P1.n2": PROOF2})
    result = LeanFileChecker(tmp_path).check(src)
    assert result.ok and result.sorry_lines == [], result.raw
