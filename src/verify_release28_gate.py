#!/usr/bin/env python3
"""Independent release gate for Companion Release 28 (odd-flat-guard-complexity, v1.0.0).

Pure Python stdlib only, with ZERO imports from ``verify_guard_complexity``.
Refuses ``python -O`` and writes no bytecode or cache directories.
Strictly P0-1 compliant: uses ONLY generic public hygiene patterns built from split
literals plus an optional external ``--denylist-file PATH`` verified strictly outside
the repository root via canonical ``Path.resolve()`` and ``os.path.samefile`` (failing
closed on ``OSError`` and never echoing denylist entries in diagnostics).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verify_release28_gate.py"
    )

ROOT = Path(__file__).resolve().parents[1]
SRC_SCRIPT_REL = Path("src") / "verify_guard_complexity.py"
FROZEN_JSON_REL = Path("data") / "guard_complexity_verification.json"
PAPER_PDF_REL = Path("paper") / "odd_flat_guard_complexity_v1_0.pdf"
PAPER_BIB_REL = Path("paper") / "refs.bib"

EXPECTED_VERIFICATION_JSON_BYTES = 15232
EXPECTED_VERIFICATION_JSON_SHA256 = (
    "205dc2fbccaa835bdc3778c3105c529153be506484308bf0a8018f1f7581d360"
)
# Backwards-compatible aliases
EXPECTED_FROZEN_JSON_BYTES = EXPECTED_VERIFICATION_JSON_BYTES
EXPECTED_FROZEN_JSON_SHA256 = EXPECTED_VERIFICATION_JSON_SHA256

# Final Round-2 closure manuscript PDF (v4, 49 A4 pages, 682,010 bytes); enforced under --require-pdf.
EXPECTED_PAPER_PDF_SHA256 = (
    "c535e31d0a377e1b6ca5361cfd38b978a25296543f1a700b877d8926fc91e8ce"
)

EXPECTED_LEAN_VERSION = "4.35.0"
EXPECTED_LEAN_COMMIT = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"

CONTINUES_R24_DOI = "10.5281/zenodo.25265560"
R20_CONCEPT_DOI = "10.5281/zenodo.25179276"
SUPERSEDED_R21_V100_ID = "2522" + "1840"

ZENODO_DOI_RE = re.compile(r"10\.5281/zenodo\.\d+")
GENERAL_DOI_RE = re.compile(r"10\.\d{4,9}/[A-Za-z0-9._;()/:+-]+")
PENDING_PLACEHOLDER_RE = re.compile("<PENDING_" + r"ZENODO_[^>]*>", re.IGNORECASE)
RE_PDF_TRAILER_ID = re.compile(rb"/ID\s*\[")

EXPECTED_LEAN_SUBMODULES: tuple[str, ...] = (
    "Carrier",
    "Detectors",
    "Cells",
    "Guards",
    "NNF",
    "ClassBudget",
    "NeutralBudget",
    "UpperBounds",
    "MainTheorems",
    "Secondary",
    "CompleteClassification",
    "NeutralExact",
)
ALLOWED_AXIOM_PROFILE_KEYS = frozenset(
    {
        "[]",
        "[propext]",
        "[Quot.sound]",
        "[propext, Quot.sound]",
        "[Quot.sound, propext]",
    }
)

EXPECTED_LEAN_SUPPORTING_INVARIANTS: dict[str, str] = {
    "L0_pureData": "OddFlatGuardComplexity.pureData",
    "L0_countNe_le_pureW": "OddFlatGuardComplexity.countNe_le_pureW",
    "L1_ClassInv": "OddFlatGuardComplexity.ClassInv",
    "L1_class_budget_inv": "OddFlatGuardComplexity.class_budget_inv",
    "L1'_bCls_eq": "OddFlatGuardComplexity.bCls_eq",
    "L2_B1Inv": "OddFlatGuardComplexity.B1Inv",
    "L2_b1_inv_all": "OddFlatGuardComplexity.b1_inv_all",
    "L3_qCost": "OddFlatGuardComplexity.qCost",
    "L3_LinInv": "OddFlatGuardComplexity.LinInv",
    "L3_lin_inv_all": "OddFlatGuardComplexity.lin_inv_all",
    "L01_SelectorBehaviour": "OddFlatGuardComplexity.SelectorBehaviour",
    "L01_BConj": "OddFlatGuardComplexity.BConj",
    "L01_AdmissibleE": "OddFlatGuardComplexity.AdmissibleE",
    "ThmD_WeakSelectorBehaviour": "OddFlatGuardComplexity.WeakSelectorBehaviour",
    "ThmD_WeakAdmissibleE": "OddFlatGuardComplexity.WeakAdmissibleE",
    "LemC1_IsPruned": "OddFlatGuardComplexity.IsPruned",
    "LemC4_PinUFInv": "OddFlatGuardComplexity.PinUFInv",
}

EXPECTED_LEAN_THEOREM_MAP: dict[str, str] = {
    "P2_eval_all_top": "OddFlatGuardComplexity.eval_all_top",
    "P2_hasseDist_swap_bounds": "OddFlatGuardComplexity.hasseDist_swap_bounds",
    "R24_formula": "OddFlatGuardComplexity.r24LeafCount_formula",
    "R24_baseline": "OddFlatGuardComplexity.r24_baseline_proposition",
    "B0_impossibility": "OddFlatGuardComplexity.no_exact_guard_all_neut",
    "P3.1": "OddFlatGuardComplexity.leafCount_accounting",
    "P3.2_pos": "OddFlatGuardComplexity.dCrossPos_ge_two",
    "P3.2_neg": "OddFlatGuardComplexity.dCrossNeg_ge_two",
    "P3.2_pruned": "OddFlatGuardComplexity.dCross_ge_two_pruned",
    "L0": "OddFlatGuardComplexity.pure_e_term",
    "L0_countNe": "OddFlatGuardComplexity.countNe_le_pureW",
    "L1": "OddFlatGuardComplexity.class_budget_Bi",
    "L1_inv": "OddFlatGuardComplexity.class_budget_inv",
    "L1'_b1": "OddFlatGuardComplexity.b1_bInt_ge_two_c",
    "L1'_bCls": "OddFlatGuardComplexity.bCls_ge_bounds",
    "L1'_reduced": "OddFlatGuardComplexity.leafCount_ge_reduced",
    "L1'_reduced_pruned": "OddFlatGuardComplexity.leafCount_ge_reduced_pruned",
    "L2": "OddFlatGuardComplexity.b1_neutral_budget",
    "L2_inv": "OddFlatGuardComplexity.b1_inv_all",
    "L3": "OddFlatGuardComplexity.aB_add_eB_ge_two_h",
    "L3_inv": "OddFlatGuardComplexity.lin_inv_all",
    "L4": "OddFlatGuardComplexity.outer_eB_clash_bound",
    "L5": "OddFlatGuardComplexity.signed_multigraph_component_bound",
    "GammaStar_exact": "OddFlatGuardComplexity.gammaStar_exact",
    "GammaStar_leafCount": "OddFlatGuardComplexity.gammaStar_leafCount",
    "GammaStar_savings_pos": "OddFlatGuardComplexity.gammaStar_savings_pos",
    "GammaStar_savings_zero": "OddFlatGuardComplexity.gammaStar_savings_zero",
    "T1_even": "OddFlatGuardComplexity.theorem_T1_even",
    "T1_mixed_single": "OddFlatGuardComplexity.theorem_T1_mixed_single",
    "T1_mixed_multi": "OddFlatGuardComplexity.theorem_T1_mixed_multi",
    "T2_h0": "OddFlatGuardComplexity.theorem_T2_h0",
    "T2_h1": "OddFlatGuardComplexity.theorem_T2_h1",
    "T3_b2": "OddFlatGuardComplexity.theorem_T3_lower_b2",
    "T3_b3": "OddFlatGuardComplexity.theorem_T3_lower_b3",
    "T3_b_ge4": "OddFlatGuardComplexity.theorem_T3_lower_b_ge4",
    "T4_gammaEmb_leafCount": "OddFlatGuardComplexity.gammaEmb_leafCount",
    "T4_gammaEmb_exact": "OddFlatGuardComplexity.gammaEmb_exact",
    "T4_gammaEmb_exact_semantic": "OddFlatGuardComplexity.gammaEmb_exact_semantic",
    "T4_admE_h2": "OddFlatGuardComplexity.exists_admissibleE_h2",
    "T4_admE_h3": "OddFlatGuardComplexity.exists_admissibleE_h3",
    "T4_admE_h4": "OddFlatGuardComplexity.exists_admissibleE_h4",
    "T4_admE_h5": "OddFlatGuardComplexity.exists_admissibleE_h5",
    "T4_admE_general": "OddFlatGuardComplexity.exists_admissibleE_general",
    "T5_exact_b2_h_le5": "OddFlatGuardComplexity.theorem_T5_exact_b2_h_le5",
    "T5_exact_b_ge3_h2": "OddFlatGuardComplexity.theorem_T5_exact_b_ge3_h2",
    "T5_exact_b3_h4_h5": "OddFlatGuardComplexity.theorem_T5_exact_b3_h4_h5",
    "T5_exact_b_ge3_large_h": "OddFlatGuardComplexity.theorem_T5_exact_b_ge3_large_h",
    "T5_upper_q": "OddFlatGuardComplexity.theorem_T5_upper_q",
    "T5_upper_h3": "OddFlatGuardComplexity.theorem_T5_upper_h3",
    "T5_upper_h4_h5": "OddFlatGuardComplexity.theorem_T5_upper_h4_h5",
    "T5_upper_b2": "OddFlatGuardComplexity.theorem_T5_upper_b2",
    "T6_depth_lower": "OddFlatGuardComplexity.depth_ge_ceilLog2_leafCount",
    "T6_depth_b1": "OddFlatGuardComplexity.theorem_T6_depth_b1",
    "T6_depth_b_ge2": "OddFlatGuardComplexity.theorem_T6_depth_b_ge2",
    "T6_kraft_weighted_meet": "OddFlatGuardComplexity.kraft_weighted_meet",
    "T6_depth_uniform_additive": "OddFlatGuardComplexity.theorem_T6_depth_uniform_additive",
    "T6_dag_lower": "OddFlatGuardComplexity.theorem_T6_dag_lower",
    "T6_dag_upper_b1": "OddFlatGuardComplexity.theorem_T6_dag_upper_b1",
    "T6_dag_upper_b_ge2": "OddFlatGuardComplexity.theorem_T6_dag_upper_b_ge2",
    "T6_const_bot_top_elim": "OddFlatGuardComplexity.theorem_T6_const_bot_top_elim",
    "T6_const_bot_top_threshold_iff": "OddFlatGuardComplexity.theorem_T6_const_bot_top_threshold_iff",
    "T6_e_guard_b_ge2": "OddFlatGuardComplexity.theorem_T6_e_guard_b_ge2",
    "T6_e_guard_b1_single_even": "OddFlatGuardComplexity.theorem_T6_e_guard_b1_single_even",
    "T6_e_guard_b1_t0_safe": "OddFlatGuardComplexity.theorem_T6_e_guard_b1_t0_safe",
    "T6_e_guard_b1_t0_safe_min": "OddFlatGuardComplexity.theorem_T6_e_guard_b1_t0_safe_min",
    "ThmA_complete": "OddFlatGuardComplexity.theorem_A_complete_classification",
    "ThmA_threshold": "OddFlatGuardComplexity.theorem_A_full_saving_threshold",
    "ThmB_b2_h_ge6": "OddFlatGuardComplexity.theorem_B_b2_h_ge6_exact",
    "ThmB_gamma_exact": "OddFlatGuardComplexity.gammaTwoBlockLargeH_exact",
    "ThmB_gamma_leafCount": "OddFlatGuardComplexity.gammaTwoBlockLargeH_leafCount",
    "LemC1_prune": "OddFlatGuardComplexity.prune_spec",
    "LemC2_neutRows": "OddFlatGuardComplexity.neutRows_accounting",
    "LemC3_defective": "OddFlatGuardComplexity.defective_row_inequality",
    "LemC4_pinUF": "OddFlatGuardComplexity.pinUF_build_spec",
    "LemC4_C5_unified": "OddFlatGuardComplexity.row_deletion_and_budget",
    "LemC5_budget": "OddFlatGuardComplexity.improved_neutral_budget",
    "LemC5_budget_eterm": "OddFlatGuardComplexity.improved_neutral_budget_eterm",
    "LemC5_b3_h3": "OddFlatGuardComplexity.b3_h3_lower_bound",
    "ThmD_univ_leafCount": "OddFlatGuardComplexity.gammaUnivEmb_leafCount",
    "ThmD_univ_exact": "OddFlatGuardComplexity.gammaUnivEmb_exact",
    "ThmD_univ_exact_semantic": "OddFlatGuardComplexity.gammaUnivEmb_exact_semantic",
    "ThmD_Kq_family_weak": "OddFlatGuardComplexity.kqFamily_weak_admissible",
    "ThmD_Kq_family_leafCount": "OddFlatGuardComplexity.kqFamily_leafCount",
    "ThmD_Kq_weak": "OddFlatGuardComplexity.kq_weak_admissible",
    "ThmE_sWeak_opt": "OddFlatGuardComplexity.exists_weakAdmissibleE_opt",
    "ThmE_sWeak_lower": "OddFlatGuardComplexity.weakAdmissibleE_lower",
    "ThmE_sWeak_exact": "OddFlatGuardComplexity.theorem_E_sWeak_exact",
    "ThmF_sStrict_lower": "OddFlatGuardComplexity.sStrict_lower",
    "ThmF_sStrict_exact": "OddFlatGuardComplexity.theorem_F_sStrict_exact",
    "ThmF_threshold": "OddFlatGuardComplexity.theorem_F_strict_threshold",
    "ThmG_rank_independence": "OddFlatGuardComplexity.theorem_G_rank_independence",
    "ThmG_not_automatic": "OddFlatGuardComplexity.theorem_G_individual_guard_not_automatic",
    "ThmG_no_retraction": "OddFlatGuardComplexity.theorem_G_no_lattice_retraction",
    "ThmH_e_exact_b_ge2": "OddFlatGuardComplexity.theorem_H_e_exact_b_ge2",
    "ThmH_e_exact_b1": "OddFlatGuardComplexity.theorem_H_e_exact_b1",
}

STATIC_ROOT_FILES: tuple[str, ...] = (
    ".gitattributes",
    ".gitignore",
    "LICENSE",
    "LICENSE-text",
)
STAGING_METADATA_FILES: tuple[str, ...] = (
    ".zenodo.json",
    "CITATION.cff",
    "README.md",
)

FORBIDDEN_CACHE_DIRS = frozenset(
    {"__pycache__", ".pytest_cache", ".ruff_cache", "target", ".lake", "build"}
)
BINARY_SKIP_EXTS = frozenset(
    {".pdf", ".png", ".jpg", ".jpeg", ".gif", ".gz", ".zip", ".olean", ".ilean", ".trace"}
)
FORBIDDEN_ARTIFACT_EXTS = frozenset(
    {
        ".pyc",
        ".pyo",
        ".exe",
        ".pdb",
        ".obj",
        ".dll",
        ".so",
        ".dylib",
        ".olean",
        ".ilean",
        ".trace",
        ".aux",
        ".bbl",
        ".blg",
        ".fdb_latexmk",
        ".fls",
        ".log",
        ".out",
        ".toc",
        ".tmp",
        ".part",
    }
)
FORBIDDEN_ARTIFACT_SUFFIXES = (".synctex.gz",)

FORBIDDEN_TIMING_KEYS = frozenset(
    {
        "elapsed",
        "elapsed_sec",
        "elapsed_ms",
        "duration",
        "duration_sec",
        "runtime",
        "timestamp",
        "time",
        "utc",
        "verified_utc",
        "generated_at",
        "created_at",
        "hostname",
        "host",
        "cwd",
    }
)

FORBIDDEN_DRIVE_PATH_RE = re.compile(r"(?<![A-Za-z0-9_])[A-Za-z]:[/\\](?=[A-Za-z0-9._~$-])")

GENERIC_HOST_TOKENS_BSLASH: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("d:", "\\etc"),
        ("c:", "\\users"),
        (".gem", "ini"),
    )
)
GENERIC_HOST_TOKENS_POSIX: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("/us", "ers/"),
        ("/ho", "me/"),
    )
)

FORBIDDEN_VENDOR_SUBSTRS: tuple[str, ...] = tuple(
    a + b
    for a, b in (
        ("open", "ai"),
        ("anthro", "pic"),
        ("clau", "de"),
        ("chat", "g" + "pt"),
        ("cod", "ex"),
        ("gem", "ini"),
        ("deep", "mind"),
        ("deep", "seek"),
        ("cop", "ilot"),
        ("anti", "gravity"),
        ("qw", "en"),
        ("g", "pt"),
    )
)

FORBIDDEN_VENDOR_WORD_RE = re.compile(
    r"(?<![A-Za-z])(?:"
    + "|".join(
        a + b
        for a, b in (
            ("op", "us"),
            ("son", "net"),
            ("hai", "ku"),
            ("as", "tra"),
            ("ba", "rd"),
            ("gr", "ok"),
            ("ll", "m"),
            ("lla", "ma"),
            ("mis", "tral"),
        )
    )
    + r")(?![A-Za-z])",
    re.IGNORECASE,
)

LEAN_FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom ", re.compile(r"\baxiom\b")),
    ("unsafe ", re.compile(r"\bunsafe\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("Classical.choice", re.compile(r"\bClassical\.choice\b")),
    ("ofReduceBool", re.compile(r"\bofReduceBool\b")),
    ("trustCompiler", re.compile(r"\btrustCompiler\b")),
)


def _require(cond: bool, msg: str = "Release 28 gate check failed") -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strict_json_loads(path: Path) -> Any:
    """Parse UTF-8 JSON strictly, rejecting NaN/Infinity constants."""

    def _bad_const(val: str) -> Any:
        raise RuntimeError(f"Non-finite JSON constant {val!r} in {path.name}")

    return json.loads(path.read_text(encoding="utf-8"), parse_constant=_bad_const)


def _raise_walk_error(exc: OSError) -> None:
    """Fail closed on any directory-traversal OSError/PermissionError (CP08)."""
    raise RuntimeError(
        f"Directory traversal failed during repository validation ({exc.__class__.__name__})"
    ) from exc


def _path_exists_fail_closed(path: Path, label: str) -> bool:
    """Check whether path exists, failing closed on PermissionError or non-ENOENT OSError."""
    try:
        os.stat(path)
        return True
    except FileNotFoundError:
        return False
    except OSError as exc:
        raise RuntimeError(f"Filesystem stat failed for {label} ({exc.__class__.__name__})") from exc


def _iter_repo_files(repo_root: Path) -> list[Path]:
    out: list[Path] = []
    lean_resolved = (repo_root / "lean").resolve()
    for dirpath, dirnames, filenames in os.walk(repo_root, onerror=_raise_walk_error):
        dirnames[:] = [
            d
            for d in dirnames
            if d != ".git"
            and not (d == ".lake" and Path(dirpath).resolve() == lean_resolved)
        ]
        dp = Path(dirpath)
        for fn in filenames:
            out.append(dp / fn)
    return out


def _safe_samefile(a: Path, b: Path, label: str) -> bool:
    """Compare filesystem identity fail-closed: any OSError aborts validation."""
    try:
        return os.path.samefile(a, b)
    except OSError as exc:
        raise RuntimeError(f"Filesystem identity check failed for {label}") from exc


def ensure_strictly_outside_repo(
    path: Path,
    repo_root: Path,
    label: str,
    *,
    must_exist: bool = False,
) -> Path:
    """Expand once, resolve canonically, fail closed on OSError/walk error (CP08), and reject repo aliases."""
    try:
        repo_resolved = repo_root.resolve(strict=True)
        expanded = path.expanduser()
        resolved = expanded.resolve(strict=must_exist)
    except OSError as exc:
        raise RuntimeError(f"Failed to resolve {label}: {path.name}") from exc

    _require(
        resolved != repo_resolved and repo_resolved not in resolved.parents,
        f"{label} must lie strictly outside repository root",
    )
    for anc in (expanded, *expanded.parents, resolved, *resolved.parents):
        if _path_exists_fail_closed(anc, label):
            _require(
                not _safe_samefile(anc, repo_resolved, label),
                f"{label} aliases repository root via filesystem link",
            )
    if must_exist or _path_exists_fail_closed(resolved, label):
        for rf in _iter_repo_files(repo_resolved):
            rel = rf.relative_to(repo_resolved).as_posix()
            _require(
                not _safe_samefile(resolved, rf, label),
                f"{label} shares os.path.samefile identity with repository file {rel}",
            )
    return resolved


def load_denylist_file(path: Path, repo_root: Path = ROOT) -> tuple[str, ...]:
    """Validate canonical external denylist file and consume that exact returned Path (F14)."""
    canonical = ensure_strictly_outside_repo(
        path, repo_root, "--denylist-file", must_exist=True
    )
    _require(canonical.is_file(), "--denylist-file does not refer to a regular file")
    raw = canonical.read_bytes()
    _require(not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM not permitted in --denylist-file")
    text = raw.decode("utf-8")
    tokens: list[str] = []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        tokens.append(stripped.lower())
    return tuple(tokens)


def _check_no_timing_keys(obj: Any, path_prefix: str = "") -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            kl = str(k).lower()
            full = f"{path_prefix}.{k}" if path_prefix else str(k)
            _require(
                kl not in FORBIDDEN_TIMING_KEYS,
                f"Non-deterministic timing/host key {full!r} found in JSON",
            )
            _check_no_timing_keys(v, full)
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            _check_no_timing_keys(item, f"{path_prefix}[{idx}]")


def scan_text_for_forbidden_tokens(
    label: str,
    text: str,
    *,
    extra_denylist: Sequence[str] = (),
) -> None:
    """Scan text for generic vendor/model tokens, generic host paths, placeholders, and denylist."""
    low = text.lower()
    for tok in FORBIDDEN_VENDOR_SUBSTRS:
        if tok in low:
            raise RuntimeError(f"Disallowed vendor/model substring {tok!r} in {label}")
    m_word = FORBIDDEN_VENDOR_WORD_RE.search(text)
    if m_word is not None:
        raise RuntimeError(f"Disallowed vendor/model token {m_word.group(0)!r} in {label}")
    m_drv = FORBIDDEN_DRIVE_PATH_RE.search(text)
    if m_drv is not None:
        raise RuntimeError(f"Drive-letter host path {m_drv.group(0)!r} in {label}")
    low_bslash = low.replace("/", "\\")
    for tok in GENERIC_HOST_TOKENS_BSLASH:
        if tok in low_bslash:
            raise RuntimeError(f"Host-path token {tok!r} in {label}")
    low_posix = low.replace("\\", "/")
    for tok in GENERIC_HOST_TOKENS_POSIX:
        if tok in low_posix:
            raise RuntimeError(f"POSIX host-path token {tok!r} in {label}")
    m_pend = PENDING_PLACEHOLDER_RE.search(text)
    if m_pend is not None:
        raise RuntimeError(f"Unpublished DOI placeholder {m_pend.group(0)!r} in {label}")
    if SUPERSEDED_R21_V100_ID in text:
        raise RuntimeError(f"Superseded R-#21 v1.0.0 DOI found in {label}")
    for idx, tok in enumerate(extra_denylist, start=1):
        tl = tok.lower()
        if tl and (tl in low or tl in low_bslash or tl in low_posix):
            # F14: Never echo private denylist strings in failure diagnostics.
            raise RuntimeError(f"External denylist entry #{idx} matched in {label}")


def validate_markdown_tables(label: str, md_text: str) -> int:
    """Reject unescaped vertical bars inside GFM tables (handling escaped backslashes \\\\|)."""
    in_fence = False
    expected_pipes: int | None = None
    tables_checked = 0
    for lineno, line in enumerate(md_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("```"):
            in_fence = not in_fence
            expected_pipes = None
            continue
        if in_fence:
            continue
        if stripped.startswith("|") and stripped.endswith("|"):
            pipes = len(re.findall(r"(?<!\\)(?:\\\\)*\|", stripped))
            if expected_pipes is None:
                expected_pipes = pipes
                tables_checked += 1
            else:
                _require(
                    pipes == expected_pipes,
                    f"{label} line {lineno}: GFM table unescaped pipe count {pipes} != header {expected_pipes}",
                )
        else:
            expected_pipes = None
    return tables_checked


def check_python_ast_hygiene(
    py_path: Path,
    *,
    allowed_local: set[str] | None = None,
    forbid_verifier_import: bool = False,
    require_debug_guard: bool = True,
) -> None:
    """Verify pure-stdlib imports, optional verifier isolation, and mandatory -O guard."""
    src_txt = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src_txt, filename=py_path.name)
    stdlib_names = set(getattr(sys, "stdlib_module_names", set()))
    allowed = stdlib_names | (allowed_local or set())
    forbidden_local = {"src", "verify_guard_complexity"} if forbid_verifier_import else set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                _require(
                    top not in forbidden_local,
                    f"Forbidden verifier import {alias.name!r} in {py_path.name}",
                )
                _require(top in allowed, f"Non-stdlib import {alias.name!r} in {py_path.name}")
        elif isinstance(node, ast.ImportFrom):
            _require(node.level == 0, f"Relative import not permitted in {py_path.name}")
            if node.module:
                top = node.module.split(".")[0]
                _require(
                    top not in forbidden_local,
                    f"Forbidden verifier import {node.module!r} in {py_path.name}",
                )
                _require(top in allowed, f"Non-stdlib import {node.module!r} in {py_path.name}")

    if require_debug_guard:
        has_guard = any(
            isinstance(node, ast.If)
            and isinstance(node.test, ast.UnaryOp)
            and isinstance(node.test.op, ast.Not)
            and isinstance(node.test.operand, ast.Name)
            and node.test.operand.id == "__debug__"
            and any(isinstance(stmt, ast.Raise) for stmt in node.body)
            for node in tree.body
        )
        _require(has_guard, f"Missing top-level `if not __debug__: raise ...` guard in {py_path.name}")


# ---------------------------------------------------------------------------
# 1. Verification JSON Schema, Unconditional Pin (F11), Replay, & Math Checks
# ---------------------------------------------------------------------------


def verify_verification_json(
    root: Path = ROOT,
    *,
    enforce_pinned_sha: bool = True,
) -> dict[str, Any]:
    """Validate data/guard_complexity_verification.json with unconditional pin by default (F11)."""
    json_path = root / FROZEN_JSON_REL
    _require(json_path.is_file(), f"Missing frozen verification JSON: {FROZEN_JSON_REL.as_posix()}")
    raw = json_path.read_bytes()
    _require(not raw.startswith(b"\xef\xbb\xbf"), "UTF-8 BOM in guard_complexity_verification.json")
    _require(b"\r" not in raw, "CR byte(s) in guard_complexity_verification.json")
    digest = sha256_bytes(raw)

    if enforce_pinned_sha:
        _require(
            len(raw) == EXPECTED_VERIFICATION_JSON_BYTES,
            f"Frozen JSON size mismatch: {len(raw)} != {EXPECTED_VERIFICATION_JSON_BYTES}",
        )
        _require(
            digest == EXPECTED_VERIFICATION_JSON_SHA256,
            f"Frozen JSON SHA-256 mismatch: {digest} != {EXPECTED_VERIFICATION_JSON_SHA256}",
        )

    data = strict_json_loads(json_path)
    _check_no_timing_keys(data)
    scan_text_for_forbidden_tokens(FROZEN_JSON_REL.as_posix(), raw.decode("utf-8"))

    _require(data.get("schema_version") == "2.0", "Expected schema_version == '2.0'")
    _require(data.get("release") == "odd-flat-guard-complexity", "Unexpected release name")
    _require(data.get("companion_release") == 28, "Expected companion_release == 28")
    _require(data.get("version") == "1.0.0", "Expected version == '1.0.0'")
    _require(data.get("status") == "PASS", "Expected status == 'PASS'")
    ext = data.get("extends_release", {})
    _require(
        ext.get("number") == 24
        and ext.get("version") == "1.0.1"
        and ext.get("doi") == CONTINUES_R24_DOI,
        "extends_release metadata mismatch",
    )

    hc = data["headline_counts"]
    exp_hasse_sub = 2 * sum((2 * k + 3) ** 4 for k in range(1, 5))
    _require(hc["hasse_subadditivity_checks"] == exp_hasse_sub == 48456, "Hasse subadditivity count mismatch")
    _require(hc["b0_term_cases"] == 80 and hc["b0_total_scalar_evaluations"] == 160, "b=0 count mismatch")
    _require(hc["gamma_star_exhaustive_cases"] == 28 and hc["gamma_star_rn_evaluations"] == 57140, "Gamma_* count mismatch")

    exp_b1_triples = sum(
        1 for k in (1, 2, 3) for h in range(5) for c1 in range(1, 5) if (2 * k + 1) ** (h + c1) <= 50000
    )
    exp_b1_evals = sum(
        (2 * k + 1) ** (h + c1)
        for k in (1, 2, 3)
        for h in range(5)
        for c1 in range(1, 5)
        if (2 * k + 1) ** (h + c1) <= 50000
    )
    _require(hc["b1_exhaustive_triples"] == exp_b1_triples == 51, "b=1 triple count mismatch")
    _require(hc["b1_rn_evaluations"] == exp_b1_evals == 154791, "b=1 R^n eval count mismatch")
    _require(hc["guard_39_r3_5_evaluations"] == 7**5 == 16807, "39-leaf R_3^5 count mismatch")
    _require(hc["guard_39_r4_5_evaluations"] == 9**5 == 59049, "39-leaf R_4^5 count mismatch")
    _require(hc["guard_41_r3_6_evaluations"] == 7**6 == 117649, "41-leaf R_3^6 count mismatch")

    exp_subset_e = sum(
        (1 << b) * (1 + 3 * q + ((1 << q) - 1 - q))
        for b in range(3, 9)
        for q in range(3, b + 1)
    )
    _require(hc["gamma_emb_subset_x_e_checks"] == exp_subset_e == 197328, "subset x E count mismatch")
    _require(hc["gamma_emb_merged_pair_checks"] == 42000, "T4 merged-pair count mismatch")
    _require(hc["admissible_e_q4_h12_structured_and_seeded_inputs"] == 50005, "q=4, h=12 input count mismatch")

    by_size = [math.comb(6, s) for s in range(7)]
    exp_le7 = sum(
        by_size[s0] * by_size[s1] * by_size[s2]
        for s0 in range(1, 7)
        for s1 in range(1, 7)
        for s2 in range(1, 7)
        if s0 + s1 + s2 <= 7
    )
    exp_eq7 = sum(
        by_size[s0] * by_size[s1] * by_size[s2]
        for s0 in range(1, 7)
        for s1 in range(1, 7)
        for s2 in range(1, 7)
        if s0 + s1 + s2 == 7
    )
    _require(hc["h3_conjunction_triples_le_7"] == exp_le7 == 53289, "h=3 <=7 triple count mismatch")
    _require(hc["h3_conjunction_triples_eq_7"] == exp_eq7 == 29448, "h=3 ==7 triple count mismatch")

    # Round-2 Theorems B, D, E, F, G, H, and S02 independent checks
    tb = data["theorem_b_b2_large_h"]
    _require(hc["theorem_b_27_leaf_r2_8_words"] == 5**8 == 390625, "Theorem B 5^8 count mismatch")
    _require(tb["r2_6_distinct_e_states"] == 17, "Theorem B 17-state compression mismatch")
    _require(
        tb["r2_8_output_histogram"] == {"bot": 374992, "top": 8, "e": 15625},
        "Theorem B R_2^8 output histogram mismatch",
    )
    _require(
        hc["theorem_b_c22_k2_checks"] == 17 * (5**4) == 10625
        and hc["theorem_b_c22_k3_checks"] == 23 * (7**4) == 55223,
        "Theorem B c=(2,2) selector-pattern count mismatch",
    )

    td = data["theorem_d_universal_embedding"]
    exp_weak_sym = sum(
        (1 << b)
        * (1 + sum(math.comb(q, nb) * (3 ** (q - nb)) for nb in range(2, q + 1)))
        for b in range(3, 7)
        for q in range(3, b + 1)
    )
    _require(hc["theorem_d_symbolic_weak_w_checks"] == exp_weak_sym == 167368, "Theorem D symbolic count mismatch")
    _require(hc["theorem_d_merged_pair_checks"] == 21000, "Theorem D merged-pair count mismatch")
    kq_cor = td["kq_universal_embedding_corollary"]
    exp_kq_checks = sum(((1 << b) - 2) * math.comb(b, 2) * (2 * (b + 1)) for b in range(4, 9))
    _require(
        kq_cor["proved"] is True
        and kq_cor["failures"] == 0
        and kq_cor["total_two_atom_checks"] == exp_kq_checks == 187812,
        "Theorem D K_q corollary verification mismatch",
    )
    old_cmp = td["old_skeleton_comparison"]
    _require(
        old_cmp["passed_b"] == [6, 8]
        and old_cmp["failed_b"] == [4, 5, 7]
        and old_cmp["total_failures"] == 180,
        "Historical K_q comparison mismatch",
    )

    tefg = data["theorems_e_f_g"]
    _require(hc["theorem_e_k4_r4_6_words"] == 9**6 == 531441, "K_4 9^6 count mismatch")
    _require(
        tefg["k4_r4_6_nonfixed_row_distribution"] == [508545, 22464, 432, 0],
        "K_4 nonfixed-row distribution mismatch",
    )
    _require(hc["theorem_f_threshold_pairs"] == 10 * 150 == 1500, "Theorem F threshold sweep mismatch")
    _require(
        tefg["theorem_g_union_witness"]
        == {"r1_2_words_exact": 9, "r2_2_words_checked": 25, "r2_2_fresh_orbit_failures": 8},
        "Theorem G union-witness mismatch",
    )

    bth = data["benchmarks_t6_and_theorem_h"]
    rows = bth["executed_ast_benchmarks"]
    _require(len(rows) == hc["executed_ast_benchmark_count"] == 21, "Executed AST benchmark count mismatch")

    def _eta(b_v: int, h_v: int) -> int:
        if h_v == 0:
            return 0
        if h_v < b_v:
            return h_v - 1
        if h_v <= b_v + 1:
            return h_v - 2
        if b_v == 3 and h_v == 5:
            return 2
        return b_v

    seen_leaves: set[int] = set()
    for row in rows:
        b_v, h_v, m_v, n_v = row["b"], row["h"], row["m"], row["n"]
        _require(n_v == h_v + m_v and b_v >= 2, f"Invalid benchmark parameters in {row}")
        exp_r24 = 4 * b_v * b_v + 8 * (m_v - b_v) + ((4 * h_v + 2) if h_v >= 1 else 0)
        exp_gs = 4 * b_v * b_v + 2 * (n_v - b_v)
        exp_min = (2 * n_v + 12 if h_v <= 5 else 2 * n_v + 11) if b_v == 2 else (exp_gs - _eta(b_v, h_v))
        _require(row["r24_leaves"] == exp_r24, f"R24 formula mismatch in {row}")
        _require(row["gamma_star_leaves"] == exp_gs, f"Gamma_* formula mismatch in {row}")
        _require(
            row["exact_min_leaves"] == row["constructed_leaves"] == exp_min and row["exact"] is True,
            f"Exact Theorem A optimum mismatch in {row}",
        )
        seen_leaves.add(row["constructed_leaves"])

    for req_l in (20, 27, 39, 41, 42, 44, 45, 67, 68, 69, 70, 71, 72, 74, 82, 84, 105, 107, 108, 109):
        _require(req_l in seen_leaves, f"Missing required benchmark leaf count {req_l}")

    _require(hc["s02_depth_configs_verified"] == 29 * 101 * 4 + 101 * 30 == 14746, "S02 config count mismatch")
    _require(hc["t6_dag_input_words_per_variant"] == 10786, "T6 DAG input words count mismatch")
    _require(hc["theorem_h_b1_e_rn_evaluations"] == 154791, "Theorem H b=1 e-guard eval count mismatch")
    _require(
        hc["theorem_h_b_ge2_e_rn_evaluations"] == 25 + 49 + 125 + 125 + 343 + 2401 == 3068,
        "Theorem H b>=2 e-guard eval count mismatch",
    )

    return {
        "bytes": len(raw),
        "sha256": digest,
        "executed_ast_benchmarks_verified": len(rows),
    }


def verify_live_replay(root: Path = ROOT) -> dict[str, Any]:
    """Run src/verify_guard_complexity.py in an isolated temp dir and verify exact byte parity."""
    src_script = root / SRC_SCRIPT_REL
    frozen_json = root / FROZEN_JSON_REL
    _require(src_script.is_file(), f"Missing {SRC_SCRIPT_REL.as_posix()}")
    _require(frozen_json.is_file(), f"Missing {FROZEN_JSON_REL.as_posix()}")
    frozen_before = frozen_json.read_bytes()

    with tempfile.TemporaryDirectory(prefix="r28_gate_replay_") as tmp_str:
        tmp_dir = ensure_strictly_outside_repo(
            Path(tmp_str), root, "replay temp directory", must_exist=True
        )
        out_file = tmp_dir / "replay_guard_complexity.json"
        proc = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(src_script), "--out", str(out_file)],
            cwd=str(tmp_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=False,
        )
        _require(
            proc.returncode == 0,
            f"verify_guard_complexity.py replay failed (exit {proc.returncode}):\n{proc.stderr}",
        )
        _require(out_file.is_file(), "Replay did not produce output JSON")
        replay_bytes = out_file.read_bytes()
        _require(
            replay_bytes == frozen_before,
            "Replay JSON bytes differ from frozen data/guard_complexity_verification.json",
        )
        replay_obj = strict_json_loads(out_file)
        _check_no_timing_keys(replay_obj)
        out_file.unlink()
        temp_cleaned = not out_file.exists()

    _require(
        frozen_json.read_bytes() == frozen_before,
        "Frozen JSON was unexpectedly mutated during replay",
    )
    return {
        "replay_exit_code": 0,
        "byte_identical": True,
        "sha256": sha256_bytes(frozen_before),
        "temp_cleaned": temp_cleaned,
    }


# ---------------------------------------------------------------------------
# 2. Lean 4 Source & Upgraded Full-Package Axiom-Audit Gate (F10)
# ---------------------------------------------------------------------------


def strip_lean_comments(lean_src: str) -> str:
    """Strip Lean line comments (-- ...) and nested block comments (/- ... -/), preserving strings."""
    out: list[str] = []
    n = len(lean_src)
    i = 0
    block_depth = 0
    in_string = False

    while i < n:
        ch = lean_src[i]
        nxt = lean_src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                out.append(" ")
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(lean_src[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and lean_src[i] != "\n":
                i += 1
            continue

        out.append(ch)
        i += 1

    _require(block_depth == 0, "Unclosed Lean block comment /- ... -/")
    return "".join(out)


def scan_lean_file_for_forbidden_constructs(rel_label: str, lean_text: str) -> str:
    """Reject forbidden Lean tokens in comment-stripped source and return stripped code."""
    code_only = strip_lean_comments(lean_text)
    for token_label, pattern in LEAN_FORBIDDEN_PATTERNS:
        m = pattern.search(code_only)
        if m is not None:
            raise RuntimeError(
                f"Forbidden Lean token {token_label!r} ({m.group(0)!r}) found in {rel_label}"
            )
    return code_only


def _validate_axiom_profile_dict(profile: Any, expected_total: int, label: str) -> None:
    _require(isinstance(profile, dict) and len(profile) > 0, f"Missing/empty {label}")
    total = 0
    for k, v in profile.items():
        _require(
            k in ALLOWED_AXIOM_PROFILE_KEYS,
            f"Disallowed axiom combination {k!r} in {label}",
        )
        _require(
            isinstance(v, int) and not isinstance(v, bool) and v >= 0,
            f"Invalid count {v!r} for {k!r} in {label}",
        )
        total += v
    _require(
        total == expected_total,
        f"{label} sum {total} != expected total {expected_total}",
    )


def verify_lean_sources(root: Path = ROOT, *, require_lean: bool = False) -> dict[str, Any]:
    """Scan lean/OddFlatGuardComplexity* sources and enforce full F10 package/audit checks."""
    lean_dir = root / "lean"
    root_mod = lean_dir / "OddFlatGuardComplexity.lean"
    pkg_dir = lean_dir / "OddFlatGuardComplexity"

    target_files: list[Path] = []
    if lean_dir.is_dir():
        if root_mod.is_file():
            target_files.append(root_mod)
        if pkg_dir.is_dir():
            target_files.extend(sorted(pkg_dir.rglob("*.lean")))
        for extra in sorted(lean_dir.glob("OddFlatGuardComplexity*.lean")):
            if extra not in target_files:
                target_files.append(extra)

    stripped_by_rel: dict[str, str] = {}
    for lp in target_files:
        rel = lp.relative_to(root).as_posix()
        raw = lp.read_bytes()
        _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {rel}")
        _require(b"\r" not in raw, f"CR byte(s) in {rel}")
        stripped_by_rel[rel] = scan_lean_file_for_forbidden_constructs(rel, raw.decode("utf-8"))

    ax_json_path = lean_dir / "axioms_summary.json"
    ax_txt_path = lean_dir / "AXIOMS_REPORT.txt"
    axioms_summary_checked = False

    if require_lean:
        _require(lean_dir.is_dir(), "Missing lean/ directory (--require-lean)")
        tc = lean_dir / "lean-toolchain"
        lf = lean_dir / "lakefile.toml"
        lm = lean_dir / "lake-manifest.json"
        _require(tc.is_file(), "Missing lean/lean-toolchain (--require-lean)")
        _require(
            tc.read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.35.0",
            "lean/lean-toolchain must equal 'leanprover/lean4:v4.35.0'",
        )
        _require(lf.is_file(), "Missing lean/lakefile.toml (--require-lean)")
        lf_txt = lf.read_text(encoding="utf-8")
        _require("mathlib" not in lf_txt.lower(), "mathlib is forbidden in lean/lakefile.toml")
        _require("[[require]]" not in lf_txt, "External [[require]] dependencies forbidden in lakefile.toml")
        _require(
            "oddflatguardcomplexity" in lf_txt and "OddFlatGuardComplexity" in lf_txt,
            "Package/library identity missing from lean/lakefile.toml",
        )

        # Empty lake-manifest.json dependency check (F10)
        _require(lm.is_file(), "Missing lean/lake-manifest.json (--require-lean)")
        lm_obj = strict_json_loads(lm)
        _require(
            lm_obj.get("packages") == [],
            f"lean/lake-manifest.json must declare zero external packages, got {lm_obj.get('packages')!r}",
        )

        # Root module + exact 12 expected submodules (F10)
        _require(root_mod.is_file(), "Missing root module lean/OddFlatGuardComplexity.lean (--require-lean)")
        _require(pkg_dir.is_dir(), "Missing directory lean/OddFlatGuardComplexity/ (--require-lean)")
        actual_submods = tuple(
            sorted(p.relative_to(pkg_dir).as_posix() for p in pkg_dir.rglob("*.lean"))
        )
        expected_submod_files = tuple(sorted(f"{m}.lean" for m in EXPECTED_LEAN_SUBMODULES))
        _require(
            actual_submods == expected_submod_files,
            f"Submodule set mismatch in lean/OddFlatGuardComplexity/: {actual_submods} != {expected_submod_files}",
        )
        root_code = stripped_by_rel["lean/OddFlatGuardComplexity.lean"]
        for m_name in EXPECTED_LEAN_SUBMODULES:
            _require(
                re.search(rf"\bimport\s+OddFlatGuardComplexity\.{re.escape(m_name)}\b", root_code)
                is not None,
                f"Root OddFlatGuardComplexity.lean does not import OddFlatGuardComplexity.{m_name}",
            )

        _require(ax_txt_path.is_file(), "Missing lean/AXIOMS_REPORT.txt (--require-lean)")
        _require(ax_json_path.is_file(), "Missing lean/axioms_summary.json (--require-lean)")

        summary = strict_json_loads(ax_json_path)
        _require(summary.get("schema_version") == "2.0", "axioms_summary schema_version must be '2.0'")
        _require(summary.get("package") == "oddflatguardcomplexity", "axioms_summary package mismatch")
        _require(summary.get("library") == "OddFlatGuardComplexity", "axioms_summary library mismatch")
        lean_ver = summary.get("lean_version")
        _require(
            lean_ver == EXPECTED_LEAN_VERSION,
            f"Unexpected lean_version in axioms_summary.json: {lean_ver!r} != {EXPECTED_LEAN_VERSION!r}",
        )
        lean_commit = summary.get("lean_commit")
        _require(
            lean_commit == EXPECTED_LEAN_COMMIT,
            f"Unexpected lean_commit in axioms_summary.json: {lean_commit!r} != {EXPECTED_LEAN_COMMIT!r}",
        )
        allowed_ax_raw = summary.get("allowed_axioms")
        _require(isinstance(allowed_ax_raw, list), "axioms_summary allowed_axioms must be a list")
        allowed_ax = set(allowed_ax_raw)
        _require(
            len(allowed_ax) > 0 and allowed_ax <= {"propext", "Quot.sound"},
            f"Unexpected allowed_axioms in axioms_summary.json: {allowed_ax!r}",
        )

        expected_mod_list = [f"OddFlatGuardComplexity.{m}" for m in EXPECTED_LEAN_SUBMODULES]
        expected_mod_names = set(expected_mod_list)
        reported_mods = summary.get("modules")
        _require(isinstance(reported_mods, list), "axioms_summary modules must be a list")
        reported_mod_set = set(reported_mods)
        _require(
            reported_mod_set == expected_mod_names,
            f"axioms_summary modules mismatch: {sorted(reported_mod_set)}",
        )
        _require(
            summary.get("module_count") == len(EXPECTED_LEAN_SUBMODULES) == len(reported_mods),
            "axioms_summary module_count != 12",
        )

        def _req_pos_int(key: str, *, allow_zero: bool = False) -> int:
            val = summary.get(key)
            ok = isinstance(val, int) and not isinstance(val, bool) and (val >= 0 if allow_zero else val > 0)
            _require(ok, f"Missing/invalid integer {key} in axioms_summary.json: {val!r}")
            assert isinstance(val, int)
            return val

        tot_pkg = _req_pos_int("total_package_decls")
        tot_thms = _req_pos_int("total_package_theorems")
        non_int = _req_pos_int("non_internal_decls")
        non_int_thms = _req_pos_int("non_internal_theorems")
        cur_pub = _req_pos_int("curated_public_decls")
        cur_thms = _req_pos_int("curated_public_theorems")
        partial_tot = _req_pos_int("partial_decl_count", allow_zero=True)
        reach_pkg = _req_pos_int("reachable_package_decls_count")

        _require(
            tot_pkg >= non_int >= cur_pub and tot_thms >= non_int_thms >= cur_thms,
            f"Invalid declaration population hierarchy: ({tot_pkg}/{tot_thms}, {non_int}/{non_int_thms}, {cur_pub}/{cur_thms})",
        )
        _require(
            tot_pkg >= tot_thms and non_int >= non_int_thms and cur_pub >= cur_thms,
            "Population theorem count exceeds declaration count in axioms_summary.json",
        )
        _require(
            1 <= reach_pkg <= tot_pkg,
            f"Invalid reachable_package_decls_count {reach_pkg} (total={tot_pkg})",
        )

        for zero_field in (
            "forbidden_axioms_found",
            "unsafe_count",
            "opaque_count",
            "custom_axiom_count",
            "extern_count",
            "implemented_by_count",
            "reachable_partial_count",
        ):
            _require(
                summary.get(zero_field) == 0,
                f"axioms_summary {zero_field} must equal 0, got {summary.get(zero_field)!r}",
            )
        _require(
            summary.get("all_mapped_are_theorems") is True,
            "axioms_summary must certify all_mapped_are_theorems == true",
        )
        _require(
            summary.get("theorem_map_count") == len(EXPECTED_LEAN_THEOREM_MAP),
            f"axioms_summary theorem_map_count must equal {len(EXPECTED_LEAN_THEOREM_MAP)}",
        )

        # CP05: Require all four population axiom profiles and exact sums (never optional).
        _require("total_package_axiom_profile" in summary, "Missing total_package_axiom_profile")
        _require("non_internal_axiom_profile" in summary, "Missing non_internal_axiom_profile")
        _require("curated_axiom_profile" in summary, "Missing curated_axiom_profile")
        _require("theorem_axiom_profile" in summary, "Missing theorem_axiom_profile")
        _validate_axiom_profile_dict(
            summary["total_package_axiom_profile"], tot_pkg, "total_package_axiom_profile"
        )
        _validate_axiom_profile_dict(
            summary["non_internal_axiom_profile"], non_int, "non_internal_axiom_profile"
        )
        _validate_axiom_profile_dict(
            summary["curated_axiom_profile"], cur_pub, "curated_axiom_profile"
        )
        _validate_axiom_profile_dict(
            summary["theorem_axiom_profile"], cur_thms, "theorem_axiom_profile"
        )
        if "curated_theorem_axiom_profile" in summary:
            _require(
                summary["curated_theorem_axiom_profile"] == summary["theorem_axiom_profile"],
                "curated_theorem_axiom_profile != theorem_axiom_profile",
            )

        # CP05: Exact 95-target theorem_map and exact 17-entry supporting_invariants inventory.
        tmap = summary.get("theorem_map")
        _require(
            isinstance(tmap, dict) and tmap == EXPECTED_LEAN_THEOREM_MAP,
            "axioms_summary theorem_map does not match exact 95-theorem inventory",
        )
        sinv = summary.get("supporting_invariants")
        _require(
            isinstance(sinv, dict) and sinv == EXPECTED_LEAN_SUPPORTING_INVARIANTS,
            "axioms_summary supporting_invariants does not match exact 17-invariant inventory",
        )

        all_lean_code = "\n".join(stripped_by_rel.values())
        for key_id, full_decl in EXPECTED_LEAN_THEOREM_MAP.items():
            short_name = full_decl.split(".")[-1]
            _require(
                re.search(rf"\b(?:theorem|lemma)\s+{re.escape(short_name)}\b", all_lean_code)
                is not None,
                f"Mapped theorem {full_decl} ({key_id}) is missing or not declared as theorem/lemma in Lean sources",
            )
        for inv_id, full_inv in EXPECTED_LEAN_SUPPORTING_INVARIANTS.items():
            inv_short = full_inv.split(".")[-1]
            _require(
                re.search(
                    rf"\b(?:def|abbrev|inductive|structure|theorem|lemma)\s+{re.escape(inv_short)}\b",
                    all_lean_code,
                )
                is not None,
                f"Supporting invariant {full_inv} ({inv_id}) not found in Lean sources",
            )

        # CP05: Parse AXIOMS_REPORT.txt header, counts, violations, invariants, and theorem kinds.
        report_raw = ax_txt_path.read_bytes()
        _require(
            not report_raw.startswith(b"\xef\xbb\xbf") and b"\r" not in report_raw,
            "BOM/CR in AXIOMS_REPORT.txt",
        )
        report_txt = report_raw.decode("utf-8")

        def _match_line(pattern: str, label: str) -> re.Match[str]:
            m = re.search(pattern, report_txt, re.M)
            _require(m is not None, f"AXIOMS_REPORT.txt missing/malformed {label}")
            assert m is not None
            return m

        m_ver = _match_line(r"^Lean version:\s*(\S+)\s*$", "Lean version header")
        _require(m_ver.group(1) == EXPECTED_LEAN_VERSION, "AXIOMS_REPORT.txt Lean version mismatch")
        m_com = _match_line(r"^Lean commit:\s*([0-9a-f]{40})\s*$", "Lean commit header")
        _require(m_com.group(1) == EXPECTED_LEAN_COMMIT, "AXIOMS_REPORT.txt Lean commit mismatch")
        m_sub = _match_line(
            r"^Submodules checked:\s*(\d+)\s*\(plus root OddFlatGuardComplexity\)\s*$",
            "Submodules checked line",
        )
        _require(
            int(m_sub.group(1)) == len(EXPECTED_LEAN_SUBMODULES),
            "AXIOMS_REPORT.txt submodule count mismatch",
        )

        m_tot = _match_line(
            r"^Total package declarations audited:\s*(\d+)\s*\((\d+)\s+theorems\)\s*$",
            "Total package declarations line",
        )
        _require(
            (int(m_tot.group(1)), int(m_tot.group(2))) == (tot_pkg, tot_thms),
            "AXIOMS_REPORT.txt total package declaration/theorem counts mismatch axioms_summary.json",
        )
        m_non = _match_line(
            r"^Non-internal public declarations \([^)]*\):\s*(\d+)\s*\((\d+)\s+theorems\)\s*$",
            "Non-internal declarations line",
        )
        _require(
            (int(m_non.group(1)), int(m_non.group(2))) == (non_int, non_int_thms),
            "AXIOMS_REPORT.txt non-internal declaration/theorem counts mismatch axioms_summary.json",
        )
        m_cur = _match_line(
            r"^Curated public declarations \([^)]*\):\s*(\d+)\s*\((\d+)\s+theorems\)\s*$",
            "Curated public declarations line",
        )
        _require(
            (int(m_cur.group(1)), int(m_cur.group(2))) == (cur_pub, cur_thms),
            "AXIOMS_REPORT.txt curated declaration/theorem counts mismatch axioms_summary.json",
        )

        m_viol = _match_line(
            r"^Forbidden/unexpected axiom or kernel violations:\s*(\d+)\s*$",
            "Forbidden/unexpected violations line",
        )
        _require(int(m_viol.group(1)) == 0, "AXIOMS_REPORT.txt reports non-zero violations")

        m_flags = _match_line(
            r"^unsafe=(\d+)\s+opaque=(\d+)\s+axiom=(\d+)\s+extern=(\d+)\s+"
            r"implemented_by=(\d+)\s+partial_total=(\d+)\s+reachable_pkg=(\d+)\s+"
            r"reachable_partial=(\d+)\s*$",
            "kernel violation flags line",
        )
        _require(
            tuple(int(m_flags.group(i)) for i in range(1, 9))
            == (0, 0, 0, 0, 0, partial_tot, reach_pkg, 0),
            "AXIOMS_REPORT.txt kernel flags mismatch axioms_summary.json",
        )

        n_map = len(EXPECTED_LEAN_THEOREM_MAP)
        m_all_thm = _match_line(
            r"^All mapped theorem_map targets have theorem kind:\s*(True|False)\s*\((\d+)/(\d+)\)\s*$",
            "all-mapped theorem kind line",
        )
        _require(
            m_all_thm.group(1) == "True"
            and int(m_all_thm.group(2)) == n_map
            and int(m_all_thm.group(3)) == n_map,
            "AXIOMS_REPORT.txt theorem_map theorem-kind summary mismatch",
        )

        # Parse Supporting invariant declarations and Headline theorem map blocks in AXIOMS_REPORT.txt
        rep_lines = report_txt.splitlines()
        try:
            inv_hdr_idx = rep_lines.index("Supporting invariant declarations:")
            thm_hdr_idx = rep_lines.index("Headline theorem map:")
        except ValueError as exc:
            raise RuntimeError(
                "AXIOMS_REPORT.txt missing 'Supporting invariant declarations:' or 'Headline theorem map:'"
            ) from exc
        _require(inv_hdr_idx < thm_hdr_idx, "AXIOMS_REPORT.txt section ordering invalid")

        entry_re = re.compile(r"^  (\S+):\s+(\S+)\s+\(([a-zA-Z_]+)\)\s+->\s+\[.*\]\s*$")
        parsed_invs: dict[str, tuple[str, str]] = {}
        for ln in rep_lines[inv_hdr_idx + 1 : thm_hdr_idx]:
            if not ln.strip():
                break
            me = entry_re.match(ln)
            _require(me is not None, f"Malformed supporting-invariant line in AXIOMS_REPORT.txt: {ln!r}")
            assert me is not None
            k_id, d_name, d_kind = me.group(1), me.group(2), me.group(3)
            _require(k_id not in parsed_invs, f"Duplicate invariant key {k_id!r} in AXIOMS_REPORT.txt")
            parsed_invs[k_id] = (d_name, d_kind)

        _require(
            {k: v[0] for k, v in parsed_invs.items()} == EXPECTED_LEAN_SUPPORTING_INVARIANTS,
            "AXIOMS_REPORT.txt supporting invariants mismatch exact 17-entry inventory",
        )

        parsed_thms: dict[str, tuple[str, str]] = {}
        for ln in rep_lines[thm_hdr_idx + 1 :]:
            if not ln.strip():
                break
            me = entry_re.match(ln)
            _require(me is not None, f"Malformed theorem-map line in AXIOMS_REPORT.txt: {ln!r}")
            assert me is not None
            k_id, d_name, d_kind = me.group(1), me.group(2), me.group(3)
            _require(k_id not in parsed_thms, f"Duplicate theorem-map key {k_id!r} in AXIOMS_REPORT.txt")
            _require(
                d_kind == "theorem",
                f"AXIOMS_REPORT.txt mapped target {k_id} -> {d_name} has non-theorem kind {d_kind!r}",
            )
            parsed_thms[k_id] = (d_name, d_kind)

        _require(
            {k: v[0] for k, v in parsed_thms.items()} == EXPECTED_LEAN_THEOREM_MAP,
            "AXIOMS_REPORT.txt headline theorem map mismatch exact 95-entry inventory",
        )
        axioms_summary_checked = True
    elif ax_json_path.is_file():
        summary = strict_json_loads(ax_json_path)
        _require(
            summary.get("forbidden_axioms_found") == 0,
            f"Forbidden axioms reported in lean/axioms_summary.json: {summary.get('forbidden_axioms_found')}",
        )
        axioms_summary_checked = True

    return {
        "lean_files_scanned": len(target_files),
        "axioms_summary_checked": axioms_summary_checked,
    }


# ---------------------------------------------------------------------------
# 3. Root Metadata, 4-Way Full DOI Parity, & Anchored Scalar CFF License (F09)
# ---------------------------------------------------------------------------


def extract_all_dois(text: str) -> set[str]:
    """Extract all 10.NNNN/... DOIs from text, trimming trailing punctuation/delimiters."""
    cleaned: set[str] = set()
    for raw_m in GENERAL_DOI_RE.findall(text):
        d = raw_m.rstrip(".,;)]}>\"'`}")
        if d:
            cleaned.add(d)
    return cleaned


def validate_cff_scalar_license(cff_text: str) -> None:
    """Enforce anchored top-level scalar `license: Apache-2.0` in CITATION.cff (F09)."""
    lines = cff_text.splitlines()
    license_lines: list[tuple[int, str]] = []
    for idx, line in enumerate(lines):
        if line.startswith("license:"):
            license_lines.append((idx, line))
    _require(
        len(license_lines) == 1,
        f"CITATION.cff must contain exactly one top-level 'license:' key, found {len(license_lines)}",
    )
    idx0, lic_line = license_lines[0]
    val = lic_line[len("license:") :].strip()
    if "#" in val and not (val.startswith('"') or val.startswith("'")):
        val = val.split("#", 1)[0].strip()
    _require(
        "[" not in val and "]" not in val and val in ("Apache-2.0", '"Apache-2.0"', "'Apache-2.0'"),
        f"CITATION.cff top-level license must be scalar 'Apache-2.0', got {lic_line!r}",
    )
    if idx0 + 1 < len(lines):
        nxt = lines[idx0 + 1]
        _require(
            not re.match(r"^\s+-\s+", nxt),
            "CITATION.cff top-level license must be a scalar string, not a YAML block list",
        )


def verify_metadata(root: Path = ROOT, *, require_metadata: bool = False) -> dict[str, Any]:
    """Verify static root files, 4-way full DOI set equality (F09), and scalar CFF license (F09)."""
    for fn in STATIC_ROOT_FILES:
        fp = root / fn
        _require(fp.is_file(), f"Missing required root file: {fn}")
        raw = fp.read_bytes()
        _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {fn}")
        _require(b"\r" not in raw, f"CR byte(s) in {fn}")

    lic_apache = (root / "LICENSE").read_text(encoding="utf-8")
    lic_cc = (root / "LICENSE-text").read_text(encoding="utf-8")
    _require("Apache License" in lic_apache and "Version 2.0" in lic_apache, "Invalid LICENSE")
    _require(
        "Creative Commons" in lic_cc and "Attribution 4.0 International" in lic_cc,
        "Invalid LICENSE-text",
    )

    gitattr = (root / ".gitattributes").read_text(encoding="utf-8")
    _require("eol=lf" in gitattr and "*.pdf binary" in gitattr, "Incomplete .gitattributes")

    bib_path = root / PAPER_BIB_REL
    _require(bib_path.is_file(), "Missing required paper/refs.bib")
    bib_txt = bib_path.read_text(encoding="utf-8")
    _require(SUPERSEDED_R21_V100_ID not in bib_txt, "Superseded R-#21 v1.0.0 DOI in paper/refs.bib")
    _require(PENDING_PLACEHOLDER_RE.search(bib_txt) is None, "Pending DOI placeholder in paper/refs.bib")
    bib_dois = extract_all_dois(bib_txt)
    _require(CONTINUES_R24_DOI in bib_dois, "paper/refs.bib must include Release #24 DOI 10.5281/zenodo.25265560")

    missing_staging: list[str] = []
    present_staging: list[str] = []
    for fn in STAGING_METADATA_FILES:
        fp = root / fn
        if not fp.is_file():
            missing_staging.append(fn)
        else:
            present_staging.append(fn)
            raw = fp.read_bytes()
            _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM in {fn}")
            _require(b"\r" not in raw, f"CR byte(s) in {fn}")

    if require_metadata and missing_staging:
        raise RuntimeError(
            f"Missing required release metadata file(s) (--require-metadata): {missing_staging}"
        )

    doi_sets: dict[str, set[str]] = {"paper/refs.bib": bib_dois}

    if ".zenodo.json" in present_staging:
        zen_path = root / ".zenodo.json"
        zen_raw = zen_path.read_text(encoding="utf-8")
        zen = strict_json_loads(zen_path)
        _require(zen.get("upload_type") == "software", "Expected upload_type 'software' in .zenodo.json")
        _require(zen.get("version") == "1.0.0", "Expected version '1.0.0' in .zenodo.json")
        _require(zen.get("license") == "apache-2.0", "Expected license 'apache-2.0' in .zenodo.json")
        _require("Companion Release 28" in zen.get("title", ""), "Missing 'Companion Release 28' in .zenodo.json title")
        creators = zen.get("creators", [])
        _require(len(creators) == 1, "Expected 1 creator in .zenodo.json")
        _require(creators[0].get("name") == "Yang, Won Chul", "Creator name mismatch in .zenodo.json")
        _require(creators[0].get("orcid") == "0009-0004-6447-2688", "Creator ORCID mismatch in .zenodo.json")
        _require(creators[0].get("affiliation") == "Independent Researcher", "Creator affiliation mismatch")
        rels = zen.get("related_identifiers", [])
        _require(isinstance(rels, list) and len(rels) > 0, "Empty related_identifiers in .zenodo.json")
        rel_ids = [str(r.get("identifier", "")) for r in rels]
        _require(len(rel_ids) == len(set(rel_ids)), "Duplicate DOI in .zenodo.json related_identifiers")
        _require(
            any(
                r.get("identifier") == CONTINUES_R24_DOI and r.get("relation") == "continues"
                for r in rels
            ),
            ".zenodo.json related_identifiers must declare 'continues' on 10.5281/zenodo.25265560",
        )
        zen_all_dois = extract_all_dois(zen_raw)
        _require(
            zen_all_dois == set(rel_ids),
            f".zenodo.json inline DOIs differ from related_identifiers: {sorted(zen_all_dois ^ set(rel_ids))}",
        )
        _require(PENDING_PLACEHOLDER_RE.search(zen_raw) is None, "Pending DOI placeholder in .zenodo.json")
        _require(SUPERSEDED_R21_V100_ID not in zen_raw, "Superseded R-#21 v1.0.0 DOI in .zenodo.json")
        doi_sets[".zenodo.json"] = set(rel_ids)

    if "CITATION.cff" in present_staging:
        cff_txt = (root / "CITATION.cff").read_text(encoding="utf-8")
        validate_cff_scalar_license(cff_txt)
        for req_tok in (
            "cff-version: 1.2.0",
            "family-names: Yang",
            "given-names: Won Chul",
            "0009-0004-6447-2688",
            "https://github.com/ycmath/odd-flat-guard-complexity",
            CONTINUES_R24_DOI,
        ):
            _require(req_tok in cff_txt, f"Missing {req_tok!r} in CITATION.cff")
        _require(PENDING_PLACEHOLDER_RE.search(cff_txt) is None, "Pending DOI placeholder in CITATION.cff")
        _require(SUPERSEDED_R21_V100_ID not in cff_txt, "Superseded R-#21 v1.0.0 DOI in CITATION.cff")
        doi_sets["CITATION.cff"] = extract_all_dois(cff_txt)

    if "README.md" in present_staging:
        rm_txt = (root / "README.md").read_text(encoding="utf-8")
        validate_markdown_tables("README.md", rm_txt)
        for req_tok in (
            "Companion Release 28",
            "Apache-2.0",
            "CC BY 4.0",
            CONTINUES_R24_DOI,
        ):
            _require(req_tok in rm_txt, f"Missing {req_tok!r} in README.md")
        _require(PENDING_PLACEHOLDER_RE.search(rm_txt) is None, "Pending DOI placeholder in README.md")
        _require(SUPERSEDED_R21_V100_ID not in rm_txt, "Superseded R-#21 v1.0.0 DOI in README.md")
        doi_sets["README.md"] = extract_all_dois(rm_txt)

    # F09: Enforce complete DOI set equality across all present metadata files and paper/refs.bib
    for src_name, dset in doi_sets.items():
        if src_name == "paper/refs.bib":
            continue
        _require(
            dset == bib_dois,
            f"Cross-file DOI set mismatch between {src_name} ({sorted(dset)}) "
            f"and paper/refs.bib ({sorted(bib_dois)})",
        )
    if len(doi_sets) > 1 and "10.5281/zenodo.25179277" in bib_dois:
        _require(
            R20_CONCEPT_DOI in bib_dois,
            "Release 20 concept DOI 10.5281/zenodo.25179276 must accompany 10.5281/zenodo.25179277",
        )

    return {
        "static_root_files_verified": len(STATIC_ROOT_FILES),
        "staging_metadata_verified": present_staging,
        "staging_metadata_missing": missing_staging,
        "cross_file_dois_verified": len(bib_dois),
    }


# ---------------------------------------------------------------------------
# 4. Zero-Exemption Hygiene, Tracked-Cache Audit, & Fail-Closed PDF Scan (F15)
# ---------------------------------------------------------------------------


def check_pdf_fonts(pdf_path: Path, *, require_embedded_fonts: bool = True) -> int:
    pdffonts_bin = shutil.which("pdffonts")
    _require(pdffonts_bin is not None, "pdffonts is required to inspect PDF fonts")
    assert pdffonts_bin is not None
    proc = subprocess.run(
        [pdffonts_bin, str(pdf_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc.returncode == 0, f"pdffonts failed on {pdf_path.name}: {proc.stderr}")
    lines = [ln for ln in proc.stdout.splitlines()[2:] if ln.strip()]
    if require_embedded_fonts:
        _require(len(lines) > 0, f"pdffonts reported zero font entries for {pdf_path.name}")
    for ln in lines:
        _require("Type 3" not in ln, f"Type 3 bitmap font detected in {pdf_path.name}: {ln}")
        cols = ln.split()
        _require(
            len(cols) >= 6 and cols[-5] in ("yes", "no"),
            f"Unparseable pdffonts row: {ln}",
        )
        if require_embedded_fonts:
            _require(cols[-5] == "yes", f"Non-embedded font in {pdf_path.name}: {ln}")
    return len(lines)


def scan_pdf_file(
    pdf_path: Path,
    *,
    expected_sha256: str | None = None,
    extra_denylist: Sequence[str] = (),
    require_embedded_fonts: bool = True,
    forbid_timestamps: bool = True,
) -> dict[str, Any]:
    """Scan a PDF's raw bytes (incl. F15 /ID\\s*\\[), text layer, metadata, fonts, and SHA-256."""
    _require(pdf_path.is_file(), f"Missing PDF file: {pdf_path.name}")
    pdf_raw = pdf_path.read_bytes()
    pdf_bytes = len(pdf_raw)
    _require(pdf_bytes > 0, f"Empty PDF file: {pdf_path.name}")
    pdf_sha256 = sha256_bytes(pdf_raw)

    if expected_sha256 is not None:
        _require(
            expected_sha256 != "PENDING_PDF_BUILD"
            and len(expected_sha256) == 64
            and all(c in "0123456789abcdef" for c in expected_sha256),
            f"EXPECTED_PAPER_PDF_SHA256 is unpinned or malformed: {expected_sha256!r}",
        )
        _require(
            pdf_sha256 == expected_sha256,
            f"PDF SHA-256 mismatch for {pdf_path.name}: {pdf_sha256} != {expected_sha256}",
        )

    if forbid_timestamps:
        for tok in (b"/CreationDate", b"/ModDate"):
            _require(tok not in pdf_raw, f"Non-deterministic PDF token {tok!r} in {pdf_path.name}")
        _require(
            RE_PDF_TRAILER_ID.search(pdf_raw) is None,
            f"Non-deterministic PDF trailer /ID [...] token in {pdf_path.name}",
        )

    pdftotext_bin = shutil.which("pdftotext")
    _require(pdftotext_bin is not None, "pdftotext is required to scan PDF text layer")
    assert pdftotext_bin is not None
    proc_txt = subprocess.run(
        [pdftotext_bin, str(pdf_path), "-"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc_txt.returncode == 0, f"pdftotext failed on {pdf_path.name}")
    pdf_txt = proc_txt.stdout
    _require(len(pdf_txt.strip()) > 0, f"Empty text layer extracted from {pdf_path.name}")
    scan_text_for_forbidden_tokens(
        f"{pdf_path.name} (pdftotext)", pdf_txt, extra_denylist=extra_denylist
    )

    pdfinfo_bin = shutil.which("pdfinfo")
    _require(pdfinfo_bin is not None, "pdfinfo is required to scan PDF metadata")
    assert pdfinfo_bin is not None
    proc_info = subprocess.run(
        [pdfinfo_bin, str(pdf_path)],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc_info.returncode == 0, f"pdfinfo failed on {pdf_path.name}")
    info_txt = proc_info.stdout
    _require(len(info_txt.strip()) > 0, f"Empty pdfinfo output for {pdf_path.name}")
    scan_text_for_forbidden_tokens(
        f"{pdf_path.name} (pdfinfo)", info_txt, extra_denylist=extra_denylist
    )

    fonts_checked = check_pdf_fonts(pdf_path, require_embedded_fonts=require_embedded_fonts)
    return {
        "bytes": pdf_bytes,
        "sha256": pdf_sha256,
        "text_chars": len(pdf_txt.strip()),
        "fonts_checked": fonts_checked,
        "pdfinfo_scanned": True,
        "sha256_matched": expected_sha256 is not None,
    }


def _git_tracked_files(root: Path) -> set[str]:
    git_dir = root / ".git"
    git_bin = shutil.which("git")
    if not git_dir.exists() or git_bin is None:
        return set()
    proc = subprocess.run(
        [git_bin, "-C", str(root), "ls-files"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    _require(proc.returncode == 0, f"git ls-files failed: {proc.stderr}")
    return {ln.strip() for ln in proc.stdout.splitlines() if ln.strip()}


def verify_hygiene(
    root: Path = ROOT,
    *,
    require_pdf: bool = False,
    extra_denylist: Sequence[str] = (),
    expected_pdf_sha256: str = EXPECTED_PAPER_PDF_SHA256,
) -> dict[str, Any]:
    """Run zero-exemption LF/BOM/vendor/path/GFM/AST scan and fail-closed PDF scan."""
    tracked = _git_tracked_files(root)
    for rel_trk in sorted(tracked):
        parts = Path(rel_trk).parts
        _require(".lake" not in parts, f"Forbidden .lake path tracked in git ls-files: {rel_trk}")
        for comp in parts[:-1]:
            _require(
                comp not in FORBIDDEN_CACHE_DIRS,
                f"Forbidden cache directory tracked in git ls-files: {rel_trk}",
            )

    text_files_scanned = 0
    md_files_scanned = 0
    py_files_audited = 0
    lean_dir_resolved = (root / "lean").resolve()

    for dirpath, dirnames, filenames in os.walk(root, onerror=_raise_walk_error):
        dp = Path(dirpath)
        kept_dirs: list[str] = []
        for d in sorted(dirnames):
            if d == ".git":
                continue
            if d == ".lake" and dp.resolve() == lean_dir_resolved:
                _require(
                    not any(t.startswith("lean/.lake/") for t in tracked),
                    "Forbidden lean/.lake entries tracked in git ls-files",
                )
                continue
            _require(
                d not in FORBIDDEN_CACHE_DIRS,
                f"Forbidden cache/build directory in repository tree: {(dp / d).relative_to(root).as_posix()}",
            )
            kept_dirs.append(d)
        dirnames[:] = kept_dirs

        for fn in sorted(filenames):
            fp = dp / fn
            rel = fp.relative_to(root).as_posix()
            fn_low = fn.lower()
            _require(
                fp.suffix.lower() not in FORBIDDEN_ARTIFACT_EXTS
                and not any(fn_low.endswith(suf) for suf in FORBIDDEN_ARTIFACT_SUFFIXES),
                f"Forbidden binary/bytecode/TeX/Lean build artifact: {rel}",
            )
            if fp.suffix.lower() in BINARY_SKIP_EXTS:
                continue

            raw = fp.read_bytes()
            _require(not raw.startswith(b"\xef\xbb\xbf"), f"UTF-8 BOM detected in {rel}")
            _require(b"\r" not in raw, f"CR byte(s) detected in {rel}")
            try:
                txt = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise RuntimeError(f"Non-UTF-8 file in repository: {rel}") from exc

            scan_text_for_forbidden_tokens(rel, txt, extra_denylist=extra_denylist)
            if fp.suffix.lower() == ".md":
                validate_markdown_tables(rel, txt)
                md_files_scanned += 1
            if fp.suffix.lower() == ".py":
                allowed_loc: set[str] | None = None
                forbid_verif = False
                if fp.name == "verify_release28_gate.py":
                    forbid_verif = True
                elif fp.name == "test_release28_gate.py":
                    allowed_loc = {"verify_release28_gate"}
                    forbid_verif = True
                elif fp.name == "test_guard_complexity.py":
                    allowed_loc = {"verify_guard_complexity", "build_paper"}
                elif fp.parent.name in ("paper", "lean"):
                    forbid_verif = True
                check_python_ast_hygiene(
                    fp,
                    allowed_local=allowed_loc,
                    forbid_verifier_import=forbid_verif,
                    require_debug_guard=True,
                )
                py_files_audited += 1
            text_files_scanned += 1

    pdf_path = root / PAPER_PDF_REL
    pdf_present = pdf_path.is_file()
    if require_pdf:
        _require(pdf_present, f"Missing required {PAPER_PDF_REL.as_posix()} (--require-pdf)")

    pdf_report: dict[str, Any] | None = None
    if pdf_present:
        pdf_report = scan_pdf_file(
            pdf_path,
            expected_sha256=expected_pdf_sha256 if require_pdf else None,
            extra_denylist=extra_denylist,
            require_embedded_fonts=True,
            forbid_timestamps=True,
        )

    return {
        "text_files_scanned": text_files_scanned,
        "md_files_scanned": md_files_scanned,
        "py_files_audited": py_files_audited,
        "exempted_files": 0,
        "extra_denylist_tokens": len(extra_denylist),
        "cr_bytes": 0,
        "utf8_bom_files": 0,
        "cache_dirs": 0,
        "vendor_clean": True,
        "host_paths_clean": True,
        "paper_pdf_present": pdf_present,
        "paper_pdf_report": pdf_report,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Independent release gate for Companion Release 28 (odd-flat-guard-complexity)."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        help="Repository root directory to audit (pinned ledger SHA-256 remains enforced).",
    )
    parser.add_argument(
        "--require-pdf",
        action="store_true",
        help="Fail closed if paper/odd_flat_guard_complexity_v1_0.pdf is missing or EXPECTED_PAPER_PDF_SHA256 is unpinned/mismatched.",
    )
    parser.add_argument(
        "--require-metadata",
        action="store_true",
        help="Fail closed if .zenodo.json, CITATION.cff, or README.md is missing.",
    )
    parser.add_argument(
        "--allow-missing-metadata",
        action="store_true",
        help="Explicit pre-staging flag allowing missing .zenodo.json/CITATION.cff/README.md.",
    )
    parser.add_argument(
        "--require-lean",
        action="store_true",
        help="Fail closed unless root, all 12 submodules, empty lake-manifest, and full axiom audit pass.",
    )
    parser.add_argument(
        "--skip-replay",
        action="store_true",
        help="Skip live subprocess replay of src/verify_guard_complexity.py.",
    )
    parser.add_argument(
        "--denylist-file",
        type=Path,
        default=None,
        help="Optional external file (strictly outside repo root) of newline-separated substrings to reject.",
    )
    args = parser.parse_args(argv)

    if args.require_metadata and args.allow_missing_metadata:
        raise ValueError("--require-metadata cannot be combined with --allow-missing-metadata")

    target_root = args.root.expanduser().resolve(strict=True)
    extra_denylist: tuple[str, ...] = ()
    if args.denylist_file is not None:
        extra_denylist = load_denylist_file(args.denylist_file, repo_root=target_root)

    t0 = time.perf_counter()
    # F11: enforce_pinned_sha=True unconditionally on all public CLI invocations.
    json_res = verify_verification_json(target_root, enforce_pinned_sha=True)
    replay_res = {"skipped": True} if args.skip_replay else verify_live_replay(target_root)
    lean_res = verify_lean_sources(target_root, require_lean=args.require_lean)
    meta_res = verify_metadata(target_root, require_metadata=args.require_metadata)
    hyg_res = verify_hygiene(
        target_root,
        require_pdf=args.require_pdf,
        extra_denylist=extra_denylist,
    )

    summary = {
        "release": "odd-flat-guard-complexity",
        "companion_release": 28,
        "version": "1.0.0",
        "status": "PASS",
        "verification_json": json_res,
        "replay": replay_res,
        "lean": lean_res,
        "metadata": meta_res,
        "hygiene": hyg_res,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
