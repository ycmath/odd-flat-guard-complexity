#!/usr/bin/env python3
"""Pytest unit, replay, and negative-control suite for verify_guard_complexity.py & build_paper.py.

Pure Python stdlib imports only (compatible with strict stdlib AST hygiene checks).
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for test_guard_complexity.py"
    )

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
PAPER_DIR = REPO_ROOT / "paper"
for _d in (SRC_DIR, PAPER_DIR):
    if str(_d) not in sys.path:
        sys.path.insert(0, str(_d))

import build_paper as bp  # noqa: E402
import verify_guard_complexity as vgc  # noqa: E402


def _assert_raises(
    exc_types: type[BaseException] | tuple[type[BaseException], ...],
    fn,
    label: str,
) -> None:
    try:
        fn()
    except exc_types:
        return
    raise AssertionError(f"Expected {exc_types} for {label}, but call succeeded")


def test_carrier_automorphism_and_even_subcarrier_laws() -> None:
    """Verify P is an involutive lattice automorphism and M_k \\ {e} is closed under CloneTerm."""
    for k in (1, 2, 3, 4):
        tbl = vgc.get_carrier(k)
        for u in range(tbl.size):
            pu = tbl.inv_p[u]
            assert tbl.inv_p[pu] == u
            for v in range(tbl.size):
                pv = tbl.inv_p[v]
                assert tbl.inv_p[tbl.meet[u][v]] == tbl.meet[pu][pv]
                assert tbl.inv_p[tbl.join[u][v]] == tbl.join[pu][pv]
                if u != vgc.NEUT and v != vgc.NEUT:
                    assert tbl.meet[u][v] != vgc.NEUT
                    assert tbl.join[u][v] != vgc.NEUT


def test_complete_classification_theorems_a_to_h_and_s02() -> None:
    """Verify Theorems A, B, D, E, F, G, H, and S02 uniform +4 Kraft-weighted depth."""
    # T1 three branches: h=0 -> 2n; h>=1,c1=1 -> 2n+2; h>=1,c1>=2 -> 2n+4
    for sig, exp_leaves in (((1, -1, 1), 6), ((0, 0, 1), 8), ((0, 1, -1), 10)):
        cell = vgc.parse_cell_sig(sig)
        guard = vgc.build_optimal_guard(cell)
        assert vgc.leaf_count(guard) == exp_leaves
        assert vgc.verify_exact_guard_exhaustive(guard, cell, 2) == 5 ** cell.n

    # Theorem B (b = 2, h >= 6 -> 2n + 11) and Theorem D + E newly closed optima
    closed_cases = (
        ((0,) * 6 + (1, 2), 27),
        ((0, 0, 1, 2, 3), 39),
        ((0, 0, 1, -1, 2, 3), 41),
        ((0, 0, 0, 1, 2, 3), 41),
        ((0,) * 4 + (1, 2, 3), 42),
        ((0,) * 5 + (1, 2, 3), 44),
        ((0,) * 6 + (1, 2, 3), 45),
        ((0, 0, 1, 2, 3, 4), 67),
        ((0, 0, 0, 1, 2, 3, 4), 68),
        ((0,) * 4 + (1, 2, 3, 4), 70),
        ((0,) * 5 + (1, 2, 3, 4), 71),
        ((0,) * 6 + (1, 2, 3, 4), 72),
        ((0,) * 7 + (1, 2, 3, 4), 74),
        ((0,) * 11 + (1, 2, 3, 4), 82),
        ((0,) * 12 + (1, 2, 3, 4), 84),
        ((0,) * 4 + (1, 2, 3, 4, 5), 105),
        ((0,) * 5 + (1, 2, 3, 4, 5), 107),
        ((0,) * 6 + (1, 2, 3, 4, 5), 108),
        ((0,) * 7 + (1, 2, 3, 4, 5), 109),
    )
    for sig, exp_leaves in closed_cases:
        cell = vgc.parse_cell_sig(sig)
        guard = vgc.build_optimal_guard(cell)
        assert vgc.leaf_count(guard) == exp_leaves == vgc.exact_min_leaves(cell)

    # S02 uniform +4 depth at b = 8, h = 64, m = 8 (where unweighted balanced Gamma_* exceeds +4)
    c_s02 = vgc.parse_cell_sig((0,) * 64 + tuple(range(1, 9)))
    l_min = vgc.exact_min_leaves(c_s02)
    assert l_min == 376  # ceil(log2(376)) = 9
    t_kraft = vgc.build_gamma_star(c_s02, kraft_weighted=True)
    assert 9 <= vgc.term_depth(t_kraft) <= 9 + 4

    # Theorem H + S04: b = 1 unsafe 1-var y_0 v e (maps bot -> e) vs T_0-safe 2-var optimum
    tbl2 = vgc.get_carrier(2)
    c_single = vgc.parse_cell_sig((1,))
    g_unsafe = vgc.build_e_augmented_guard(c_single, require_t0_safe=False)
    g_safe = vgc.build_e_augmented_guard(c_single, require_t0_safe=True)
    assert vgc.leaf_count(g_unsafe, count_constants=False) == 1
    assert vgc.leaf_count(g_unsafe, count_constants=True) == 2
    assert vgc.eval_term_scalar(g_unsafe, [vgc.BOT], tbl2) == vgc.NEUT
    assert vgc.leaf_count(g_safe, count_constants=False) == 2
    assert vgc.eval_term_scalar(g_safe, [vgc.BOT], tbl2) == vgc.BOT


def test_t6_dag_and_negative_guard_mutations_f20() -> None:
    """Verify DAG equivalence and F20 negative-control witnesses (3,5,5)->3 and (2,4,4)->2."""
    cell_dag = vgc.parse_cell_sig((0, 1, -1, 2))
    dag_int = vgc.build_dag_guard(cell_dag, leaf_p_only=False)
    dag_leaf = vgc.build_dag_guard(cell_dag, leaf_p_only=True)
    assert dag_int.binary_gate_count() == 15
    assert dag_leaf.binary_gate_count() == 18

    tbl2 = vgc.get_carrier(2)
    cols2 = vgc.build_all_rk_columns(2, cell_dag.n)
    ref2 = vgc.eval_term_batch(vgc.build_gamma_star(cell_dag), cols2, tbl2)
    assert dag_int.eval_batch(cols2, tbl2) == ref2
    assert dag_leaf.eval_batch(cols2, tbl2) == ref2

    # F20: Dropping the final (-,-) D_X clause (Pu_1 v Pu_2) from the 39-leaf (0,0,1,2,3) guard
    # allows merged-pair words (e, e, bar{a}_1, bar{a}_2, bar{a}_2) = [1, 1, 3, 5, 5] -> 3
    # and (e, e, a_1, a_2, a_2) = [1, 1, 2, 4, 4] -> 2 to leak instead of evaluating to BOT (0).
    tbl3 = vgc.get_carrier(3)
    cell_39 = vgc.parse_cell_sig((0, 0, 1, 2, 3))
    good_39 = vgc.build_gamma_emb(
        cell_39, 3, vgc.build_admissible_e_family(3, cell_39.neutral_indices)
    )
    assert good_39[0] == "meet"
    dropped_last_clause = good_39[1]
    assert vgc.eval_term_scalar(good_39, [1, 1, 3, 5, 5], tbl3) == vgc.BOT
    assert vgc.eval_term_scalar(good_39, [1, 1, 2, 4, 4], tbl3) == vgc.BOT
    assert vgc.eval_term_scalar(dropped_last_clause, [1, 1, 3, 5, 5], tbl3) == 3
    assert vgc.eval_term_scalar(dropped_last_clause, [1, 1, 2, 4, 4], tbl3) == 2
    _assert_raises(
        AssertionError,
        lambda: vgc.verify_exact_guard_exhaustive(dropped_last_clause, cell_39, 3),
        "dropped (-,-) D_X clause in 39-leaf guard",
    )


def test_f13_destination_protections_and_cli_parity(tmp_path: Path) -> None:
    """Verify F13 destination restrictions (--out / --timing-out), -O guard, and replay parity."""
    script = SRC_DIR / "verify_guard_complexity.py"
    frozen = REPO_ROOT / "data" / "guard_complexity_verification.json"
    assert frozen.is_file()
    frozen_bytes = frozen.read_bytes()

    # 1. python -O must fail closed
    proc_opt = subprocess.run(
        [sys.executable, "-O", "-B", "-X", "utf8", str(script), "--help"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc_opt.returncode != 0

    # 2. F13: --out must allow canonical data/guard_complexity_verification.json or external paths,
    #    and reject every other path inside REPO_ROOT (and external hard-link aliases to repo files).
    assert vgc.validate_out_destination(frozen, repo_root=REPO_ROOT) == frozen.resolve()
    for bad_in_repo in (
        REPO_ROOT / "src" / "verify_release28_gate.py",
        REPO_ROOT / "data" / "noncanonical.json",
        REPO_ROOT / "LICENSE",
    ):
        _assert_raises(
            ValueError,
            lambda p=bad_in_repo: vgc.validate_out_destination(p, repo_root=REPO_ROOT),
            f"non-canonical repo --out {bad_in_repo.name}",
        )
        _assert_raises(
            ValueError,
            lambda p=bad_in_repo: vgc._ensure_strictly_outside_repo(p, REPO_ROOT, "--timing-out"),
            f"in-repo --timing-out {bad_in_repo.name}",
        )
    # --timing-out cannot even target canonical data/guard_complexity_verification.json
    _assert_raises(
        ValueError,
        lambda: vgc._ensure_strictly_outside_repo(frozen, REPO_ROOT, "--timing-out"),
        "--timing-out targeting canonical ledger",
    )

    # Hard-linked external path aliasing a repo file (simulated cross-volume via monkeypatched samefile)
    ext_alias = tmp_path / "alias.json"
    ext_alias.write_bytes(b"{}\n")
    orig_samefile = os.path.samefile
    try:
        os.path.samefile = lambda a, b: (
            True
            if {Path(a).resolve(), Path(b).resolve()} == {ext_alias.resolve(), (REPO_ROOT / "LICENSE").resolve()}
            else orig_samefile(a, b)
        )
        _assert_raises(
            ValueError,
            lambda: vgc.validate_out_destination(ext_alias, repo_root=REPO_ROOT),
            "external --out aliasing LICENSE",
        )

        # Simulated OSError during os.path.samefile must fail closed (not be swallowed)
        def _err_samefile(a, b):
            raise OSError("simulated stat failure")

        os.path.samefile = _err_samefile
        _assert_raises(
            OSError,
            lambda: vgc.validate_out_destination(ext_alias, repo_root=REPO_ROOT),
            "OSError fail-closed in validate_out_destination",
        )
    finally:
        os.path.samefile = orig_samefile

    # 3. Replay to tmp_path matches frozen JSON byte-for-byte
    out_json = tmp_path / "replay.json"
    timing_json = tmp_path / "timing.json"
    proc_run = subprocess.run(
        [
            sys.executable,
            "-B",
            "-X",
            "utf8",
            str(script),
            "--out",
            str(out_json),
            "--timing-out",
            str(timing_json),
        ],
        cwd=str(tmp_path),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc_run.returncode == 0, proc_run.stderr
    assert out_json.read_bytes() == frozen_bytes
    assert set(json.loads(timing_json.read_text("utf-8")).keys()) == {"elapsed_sec"}


def test_build_paper_f12_dry_run_render_safety_and_f15_trailer_id(tmp_path: Path) -> None:
    """Verify F12 (read-only dry-run, page-notes.png preservation) and F15 (/ID[...] variants)."""
    # 1. F15: both compact /ID[...] and multiline /ID \n [...] must be rejected
    bp.check_pdf_raw_reproducibility(b"%PDF-1.4\nclean bytes\n%%EOF\n")
    for bad_pdf in (
        b"%PDF-1.4\n/ID[<0123><0123>]\n%%EOF\n",
        b"%PDF-1.4\n/ID\n  [<abcd><abcd>]\n%%EOF\n",
    ):
        _assert_raises(
            RuntimeError,
            lambda raw=bad_pdf: bp.check_pdf_raw_reproducibility(raw),
            "whitespace-variant PDF trailer /ID",
        )

    # 2. F12: _clean_stale deletes only KNOWN_BUILD_ARTIFACTS, preserving unrelated user files
    fake_paper = tmp_path / "fake_paper"
    fake_paper.mkdir()
    (fake_paper / "paper.aux").write_bytes(b"aux\n")
    (fake_paper / "notes.tmp").write_bytes(b"keep me\n")
    _assert_raises(RuntimeError, lambda: bp._assert_clean_tree(fake_paper), "stale paper.aux detected")
    bp._clean_stale(fake_paper)
    assert not (fake_paper / "paper.aux").exists()
    assert (fake_paper / "notes.tmp").read_bytes() == b"keep me\n"

    # 3. F12: _render_pages stages in temp dir first, preserves page-notes.png on success AND failure
    render_dir = tmp_path / "renders"
    render_dir.mkdir()
    (render_dir / "page-notes.png").write_bytes(b"USER_NOTES_PNG")
    (render_dir / "page-1.png").write_bytes(b"OLD_PAGE_1")
    dummy_pdf = tmp_path / "dummy.pdf"
    dummy_pdf.write_bytes(b"%PDF-1.4\n%%EOF\n")

    orig_run = bp.subprocess.run
    orig_which = bp.shutil.which
    try:
        def _fake_which(cmd: str) -> str | None:
            if cmd == "pdftoppm":
                return "/usr/bin/pdftoppm"
            if cmd == "pdfinfo":
                return "/usr/bin/pdfinfo"
            return orig_which(cmd)

        bp.shutil.which = _fake_which

        # Simulated pdftoppm failure MUST leave existing page-1.png and page-notes.png untouched
        def _fail_pdftoppm(cmd, **kwargs):
            if Path(cmd[0]).name.startswith("pdfinfo"):
                return subprocess.CompletedProcess(cmd, 0, stdout="Pages:          2\n", stderr="")
            return subprocess.CompletedProcess(cmd, 1, stdout="", stderr="render error")

        bp.subprocess.run = _fail_pdftoppm
        _assert_raises(
            RuntimeError,
            lambda: bp._render_pages(dummy_pdf, render_dir),
            "failed pdftoppm leaves existing PNGs intact",
        )
        assert (render_dir / "page-1.png").read_bytes() == b"OLD_PAGE_1"
        assert (render_dir / "page-notes.png").read_bytes() == b"USER_NOTES_PNG"

        # Simulated pdftoppm success replaces page-1.png/page-2.png while preserving page-notes.png
        def _ok_pdftoppm(cmd, **kwargs):
            if Path(cmd[0]).name.startswith("pdfinfo"):
                return subprocess.CompletedProcess(cmd, 0, stdout="Pages:          2\n", stderr="")
            prefix = Path(cmd[-1])
            (prefix.parent / "page-1.png").write_bytes(b"NEW_PAGE_1")
            (prefix.parent / "page-2.png").write_bytes(b"NEW_PAGE_2")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        bp.subprocess.run = _ok_pdftoppm
        count = bp._render_pages(dummy_pdf, render_dir)
        assert count == 2
        assert (render_dir / "page-1.png").read_bytes() == b"NEW_PAGE_1"
        assert (render_dir / "page-2.png").read_bytes() == b"NEW_PAGE_2"
        assert (render_dir / "page-notes.png").read_bytes() == b"USER_NOTES_PNG"
    finally:
        bp.subprocess.run = orig_run
        bp.shutil.which = orig_which
