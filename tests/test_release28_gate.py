#!/usr/bin/env python3
"""Pytest positive and negative-control suite for src/verify_release28_gate.py (incl. F09-F15).

Pure Python stdlib imports only (zero imports from verify_guard_complexity).
"""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for test_release28_gate.py"
    )

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import verify_release28_gate as vrg  # noqa: E402


def _assert_raises_runtime(fn, label: str) -> RuntimeError:
    try:
        fn()
    except RuntimeError as exc:
        return exc
    raise AssertionError(f"Expected RuntimeError for {label}, but call succeeded")


def _make_minimal_pdf(
    body_text: str,
    *,
    author: str = "Independent Researcher",
    include_creation_date: bool = False,
    trailer_id_snippet: bytes = b"",
) -> bytes:
    """Construct a valid minimal 1-page PDF 1.4 in pure stdlib."""
    esc_body = body_text.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    esc_author = author.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    stream = f"BT /F1 12 Tf 72 720 Td ({esc_body}) Tj ET\n".encode("ascii")
    date_entry = " /CreationDate (D:20261217000000Z)" if include_creation_date else ""
    objs = [
        b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n",
        b"2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n",
        (
            b"3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
            b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>\nendobj\n"
        ),
        b"4 0 obj\n<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>\nendobj\n",
        f"5 0 obj\n<< /Length {len(stream)} >>\nstream\n".encode("ascii")
        + stream
        + b"endstream\nendobj\n",
        f"6 0 obj\n<< /Author ({esc_author}){date_entry} >>\nendobj\n".encode("ascii"),
    ]
    out = bytearray(b"%PDF-1.4\n")
    offsets = [0]
    for obj in objs:
        offsets.append(len(out))
        out.extend(obj)
    xref_pos = len(out)
    out.extend(f"xref\n0 {len(objs) + 1}\n".encode("ascii"))
    out.extend(b"0000000000 65535 f \n")
    for off in offsets[1:]:
        out.extend(f"{off:010d} 00000 n \n".encode("ascii"))
    out.extend(f"trailer\n<< /Size {len(objs) + 1} /Root 1 0 R /Info 6 0 R ".encode("ascii"))
    if trailer_id_snippet:
        out.extend(trailer_id_snippet + b" ")
    out.extend(f">>\nstartxref\n{xref_pos}\n%%EOF\n".encode("ascii"))
    return bytes(out)


def _create_synthetic_repo(base: Path, *, with_full_lean_and_meta: bool = False) -> Path:
    """Create a self-contained LF-only repository fixture."""
    repo = base / "repo"
    (repo / "src").mkdir(parents=True)
    (repo / "data").mkdir(parents=True)
    (repo / "tests").mkdir(parents=True)
    (repo / "paper").mkdir(parents=True)
    (repo / "lean" / "OddFlatGuardComplexity").mkdir(parents=True)

    for fn in (".gitattributes", ".gitignore", "LICENSE", "LICENSE-text"):
        shutil.copy2(REPO_ROOT / fn, repo / fn)
    shutil.copy2(
        REPO_ROOT / "data" / "guard_complexity_verification.json",
        repo / "data" / "guard_complexity_verification.json",
    )
    shutil.copy2(REPO_ROOT / "src" / "verify_guard_complexity.py", repo / "src" / "verify_guard_complexity.py")
    shutil.copy2(REPO_ROOT / "src" / "verify_release28_gate.py", repo / "src" / "verify_release28_gate.py")

    (repo / "paper" / "refs.bib").write_bytes(
        (
            "@article{BakerPixley1975,\n"
            "  author = {Kirby A. Baker and Alden F. Pixley},\n"
            "  title  = {Polynomial Interpolation},\n"
            "  year   = {1975},\n"
            "  doi    = {10.1007/BF01187059}\n"
            "}\n"
            "@misc{Yang2026R20,\n"
            "  author = {Won Chul Yang},\n"
            "  title  = {Direct All-Strata Normal Form, Exact Counting, and the Odd Flat Carrier Assembly Theorem},\n"
            "  year   = {2026},\n"
            "  doi    = {10.5281/zenodo.25179277},\n"
            "  note   = {Concept DOI 10.5281/zenodo.25179276}\n"
            "}\n"
            "@misc{Yang2026R24,\n"
            "  author = {Won Chul Yang},\n"
            "  title  = {Exact Clone Counting on Odd Flat Carriers and the Covering {One-Hot} Law},\n"
            "  year   = {2026},\n"
            "  doi    = {10.5281/zenodo.25265560},\n"
            "  note   = {Companion Release 24, version 1.0.1}\n"
            "}\n"
        ).encode("utf-8")
    )

    (repo / "lean" / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
    (repo / "lean" / "lakefile.toml").write_bytes(
        b'name = "oddflatguardcomplexity"\ndefaultTargets = ["OddFlatGuardComplexity"]\n\n'
        b'[[lean_lib]]\nname = "OddFlatGuardComplexity"\n'
    )
    (repo / "lean" / "lake-manifest.json").write_bytes(
        b'{"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [], "name": "oddflatguardcomplexity"}\n'
    )

    imports: list[str] = ["/-! Clean root module (comments mentioning zero sorry are benign). -/"]
    all_thm_shorts = sorted({v.split(".")[-1] for v in vrg.EXPECTED_LEAN_THEOREM_MAP.values()})
    thm_short_set = set(all_thm_shorts)
    non_thm_inv_shorts = sorted(
        {
            v.split(".")[-1]
            for v in vrg.EXPECTED_LEAN_SUPPORTING_INVARIANTS.values()
            if v.split(".")[-1] not in thm_short_set
        }
    )

    n_mods = len(vrg.EXPECTED_LEAN_SUBMODULES)
    for idx_m, mod in enumerate(vrg.EXPECTED_LEAN_SUBMODULES):
        imports.append(f"import OddFlatGuardComplexity.{mod}")
        decls = [f"-- Module {mod} (no sorry)"]
        for idx_t, tshort in enumerate(all_thm_shorts):
            if idx_t % n_mods == idx_m:
                decls.append(f"theorem {tshort} : True := True.intro")
        for idx_i, ishort in enumerate(non_thm_inv_shorts):
            if idx_i % n_mods == idx_m:
                decls.append(f"def {ishort} : Nat := 0")
        (repo / "lean" / "OddFlatGuardComplexity" / f"{mod}.lean").write_bytes(
            ("\n".join(decls) + "\n").encode("utf-8")
        )
    (repo / "lean" / "OddFlatGuardComplexity.lean").write_bytes(
        ("\n".join(imports) + "\n").encode("utf-8")
    )

    if with_full_lean_and_meta:
        n_map = len(vrg.EXPECTED_LEAN_THEOREM_MAP)
        summary = {
            "schema_version": "2.0",
            "package": "oddflatguardcomplexity",
            "library": "OddFlatGuardComplexity",
            "lean_version": vrg.EXPECTED_LEAN_VERSION,
            "lean_commit": vrg.EXPECTED_LEAN_COMMIT,
            "allowed_axioms": ["propext", "Quot.sound"],
            "module_count": 12,
            "modules": [f"OddFlatGuardComplexity.{m}" for m in vrg.EXPECTED_LEAN_SUBMODULES],
            "total_package_decls": 240,
            "total_package_theorems": 180,
            "non_internal_decls": 160,
            "non_internal_theorems": 120,
            "curated_public_decls": 110,
            "curated_public_theorems": 95,
            "public_decls_checked": 110,
            "public_theorems": 95,
            "total_package_axiom_profile": {"[]": 120, "[propext]": 60, "[propext, Quot.sound]": 60},
            "non_internal_axiom_profile": {"[]": 80, "[propext]": 40, "[propext, Quot.sound]": 40},
            "curated_axiom_profile": {"[]": 50, "[propext]": 30, "[propext, Quot.sound]": 30},
            "theorem_axiom_profile": {"[]": 35, "[propext]": 30, "[propext, Quot.sound]": 30},
            "forbidden_axioms_found": 0,
            "unsafe_count": 0,
            "opaque_count": 0,
            "custom_axiom_count": 0,
            "extern_count": 0,
            "implemented_by_count": 0,
            "partial_decl_count": 0,
            "reachable_package_decls_count": 190,
            "reachable_partial_count": 0,
            "all_mapped_are_theorems": True,
            "theorem_map_count": n_map,
            "supporting_invariants": dict(vrg.EXPECTED_LEAN_SUPPORTING_INVARIANTS),
            "theorem_map": dict(vrg.EXPECTED_LEAN_THEOREM_MAP),
        }
        (repo / "lean" / "axioms_summary.json").write_bytes(
            (json.dumps(summary, indent=2) + "\n").encode("utf-8")
        )
        rep_lines = [
            "OddFlatGuardComplexity -- Exhaustive Kernel Axiom Audit Report",
            f"Lean version: {vrg.EXPECTED_LEAN_VERSION}",
            f"Lean commit: {vrg.EXPECTED_LEAN_COMMIT}",
            "Lean platform: x86_64-unknown-linux-gnu",
            "Lean release mode: Release",
            "Submodules checked: 12 (plus root OddFlatGuardComplexity)",
            "Total package declarations audited: 240 (180 theorems)",
            "Non-internal public declarations (!isPrivate && !isInternal): 160 (120 theorems)",
            "Curated public declarations (presentation subset): 110 (95 theorems)",
            "Forbidden/unexpected axiom or kernel violations: 0",
            "unsafe=0 opaque=0 axiom=0 extern=0 implemented_by=0 partial_total=0 reachable_pkg=190 reachable_partial=0",
            f"All mapped theorem_map targets have theorem kind: True ({n_map}/{n_map})",
            "",
            "Supporting invariant declarations:",
        ]
        for inv_k, inv_v in vrg.EXPECTED_LEAN_SUPPORTING_INVARIANTS.items():
            kind = "theorem" if inv_v.split(".")[-1] in thm_short_set else "def"
            rep_lines.append(f"  {inv_k}: {inv_v} ({kind}) -> ['propext']")
        rep_lines.append("")
        rep_lines.append("Headline theorem map:")
        for thm_k, thm_v in vrg.EXPECTED_LEAN_THEOREM_MAP.items():
            rep_lines.append(f"  {thm_k}: {thm_v} (theorem) -> ['propext']")
        (repo / "lean" / "AXIOMS_REPORT.txt").write_bytes(
            ("\n".join(rep_lines) + "\n").encode("utf-8")
        )

        zen = {
            "upload_type": "software",
            "title": "Raw-Leaf Formula Complexity of Exact Guards on Odd Flat Carriers (Companion Release 28)",
            "version": "1.0.0",
            "publication_date": "2026-12-17",
            "creators": [
                {
                    "name": "Yang, Won Chul",
                    "affiliation": "Independent Researcher",
                    "orcid": "0009-0004-6447-2688",
                }
            ],
            "description": "Companion Release 28 extending 10.5281/zenodo.25265560.",
            "license": "apache-2.0",
            "notes": "Cites 10.5281/zenodo.25179277 (concept 10.5281/zenodo.25179276) and 10.1007/BF01187059.",
            "related_identifiers": [
                {"identifier": "10.5281/zenodo.25265560", "relation": "continues", "resource_type": "software", "scheme": "doi"},
                {"identifier": "10.5281/zenodo.25179277", "relation": "references", "resource_type": "software", "scheme": "doi"},
                {"identifier": "10.5281/zenodo.25179276", "relation": "references", "resource_type": "software", "scheme": "doi"},
                {"identifier": "10.1007/BF01187059", "relation": "references", "resource_type": "publication-article", "scheme": "doi"},
            ],
        }
        (repo / ".zenodo.json").write_bytes((json.dumps(zen, indent=2) + "\n").encode("utf-8"))
        (repo / "CITATION.cff").write_bytes(
            (
                "cff-version: 1.2.0\n"
                "type: software\n"
                'title: "Raw-Leaf Formula Complexity of Exact Guards on Odd Flat Carriers"\n'
                "authors:\n"
                "  - family-names: Yang\n"
                "    given-names: Won Chul\n"
                '    orcid: "https://orcid.org/0009-0004-6447-2688"\n'
                'version: "1.0.0"\n'
                'date-released: "2026-12-17"\n'
                'repository-code: "https://github.com/ycmath/odd-flat-guard-complexity"\n'
                "license: Apache-2.0\n"
                "references:\n"
                "  - type: software\n"
                '    title: "R24"\n'
                "    doi: 10.5281/zenodo.25265560\n"
                "  - type: software\n"
                '    title: "R20"\n'
                "    doi: 10.5281/zenodo.25179277\n"
                "    identifiers:\n"
                "      - type: doi\n"
                "        value: 10.5281/zenodo.25179276\n"
                "  - type: article\n"
                '    title: "BP"\n'
                "    doi: 10.1007/BF01187059\n"
            ).encode("utf-8")
        )
        (repo / "README.md").write_bytes(
            (
                "# Companion Release 28\n\n"
                "Dual-licensed under Apache-2.0 and CC BY 4.0.\n"
                "Refs: 10.5281/zenodo.25265560, 10.5281/zenodo.25179277, "
                "10.5281/zenodo.25179276, 10.1007/BF01187059.\n"
            ).encode("utf-8")
        )
    return repo


def test_python_ast_hygiene_and_opt_flag_rejection() -> None:
    """Verify pure-stdlib AST isolation and python -O rejection across owned scripts."""
    scripts = (
        (REPO_ROOT / "src" / "verify_guard_complexity.py", None, False),
        (REPO_ROOT / "src" / "verify_release28_gate.py", None, True),
        (REPO_ROOT / "tests" / "test_guard_complexity.py", {"verify_guard_complexity", "build_paper"}, False),
        (REPO_ROOT / "tests" / "test_release28_gate.py", {"verify_release28_gate"}, True),
        (REPO_ROOT / "paper" / "build_paper.py", None, True),
    )
    for py_path, allowed_local, forbid_verif in scripts:
        assert py_path.is_file()
        raw = py_path.read_bytes()
        assert not raw.startswith(b"\xef\xbb\xbf") and b"\r" not in raw
        vrg.check_python_ast_hygiene(
            py_path,
            allowed_local=allowed_local,
            forbid_verifier_import=forbid_verif,
            require_debug_guard=True,
        )
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-X", "utf8", str(py_path), "--help"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        assert proc.returncode != 0


def test_verification_json_f11_unconditional_root_pin_and_mutations(tmp_path: Path) -> None:
    """Verify F11 unconditional SHA pin under --root and internal content mutation rejections."""
    res = vrg.verify_verification_json(REPO_ROOT)
    assert res["bytes"] == vrg.EXPECTED_VERIFICATION_JSON_BYTES
    assert res["sha256"] == vrg.EXPECTED_VERIFICATION_JSON_SHA256

    repo = _create_synthetic_repo(tmp_path)
    jf = repo / "data" / "guard_complexity_verification.json"
    orig = jf.read_text(encoding="utf-8")

    # F11: Mutating 3068 -> 1250 in an external --root copy MUST fail CLI --skip-replay via pin!
    jf.write_bytes(orig.replace("3068", "1250").encode("utf-8"))
    proc_cli = subprocess.run(
        [
            sys.executable,
            "-B",
            "-X",
            "utf8",
            str(REPO_ROOT / "src" / "verify_release28_gate.py"),
            "--root",
            str(repo),
            "--skip-replay",
            "--allow-missing-metadata",
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc_cli.returncode != 0, "F11 regression: CLI --root allowed unpinned ledger!"
    # Even with enforce_pinned_sha=False, independent 3068 sum check also catches 1250!
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "3068 -> 1250 count mutation",
    )

    jf.write_bytes(orig.replace("48456", "NaN", 1).encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "NaN JSON constant",
    )

    jf.write_bytes(orig.replace('"status": "PASS",', '"status": "PASS", "elapsed_sec": 1.2,', 1).encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_verification_json(repo, enforce_pinned_sha=False),
        "timing key in JSON",
    )


def test_f09_four_way_doi_parity_and_scalar_cff_license(tmp_path: Path) -> None:
    """Verify F09 4-way full DOI set parity and anchored top-level scalar CFF license."""
    repo = _create_synthetic_repo(tmp_path, with_full_lean_and_meta=True)
    res_ok = vrg.verify_metadata(repo, require_metadata=True)
    assert res_ok["cross_file_dois_verified"] == 4

    # 1. Tampering classical DOI in refs.bib breaks 4-way parity
    bib_p = repo / "paper" / "refs.bib"
    bib_orig = bib_p.read_text("utf-8")
    bib_p.write_bytes(bib_orig.replace("BF01187059", "BF01187060").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "refs.bib Baker-Pixley DOI mismatch",
    )
    bib_p.write_bytes(bib_orig.encode("utf-8"))

    # 2. Tampering companion DOI in CITATION.cff breaks 4-way parity
    cff_p = repo / "CITATION.cff"
    cff_orig = cff_p.read_text("utf-8")
    cff_p.write_bytes(cff_orig.replace("25179276", "25179275").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "CITATION.cff concept DOI mismatch",
    )

    # 3. Changing scalar `license: Apache-2.0` to flow list `license: [Apache-2.0]` or block list MUST fail
    cff_p.write_bytes(cff_orig.replace("license: Apache-2.0", "license: [Apache-2.0]").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "CFF flow-list license [Apache-2.0]",
    )
    cff_p.write_bytes(
        cff_orig.replace("license: Apache-2.0", "license:\n  - Apache-2.0\n  - CC-BY-4.0").encode("utf-8")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_metadata(repo, require_metadata=True),
        "CFF block-list license",
    )


def test_f10_require_lean_package_and_audit_completeness(tmp_path: Path) -> None:
    """Verify F10 --require-lean rejects missing root/submodule, non-empty manifest, or minimal summary."""
    repo = _create_synthetic_repo(tmp_path, with_full_lean_and_meta=True)
    res_ok = vrg.verify_lean_sources(repo, require_lean=True)
    assert res_ok["lean_files_scanned"] == 13
    assert res_ok["axioms_summary_checked"] is True

    # 1. Removing root OddFlatGuardComplexity.lean MUST fail --require-lean
    root_mod = repo / "lean" / "OddFlatGuardComplexity.lean"
    root_orig = root_mod.read_bytes()
    root_mod.unlink()
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "missing root OddFlatGuardComplexity.lean",
    )
    root_mod.write_bytes(root_orig)

    # 2. Removing one of the 12 submodules MUST fail --require-lean
    sub_mod = repo / "lean" / "OddFlatGuardComplexity" / "NeutralExact.lean"
    sub_orig = sub_mod.read_bytes()
    sub_mod.unlink()
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "missing NeutralExact.lean submodule",
    )
    sub_mod.write_bytes(sub_orig)

    # 3. Non-empty packages in lake-manifest.json MUST fail --require-lean
    lm = repo / "lean" / "lake-manifest.json"
    lm_orig = lm.read_bytes()
    lm.write_bytes(b'{"version": "1.1.0", "packages": [{"name": "ext"}]}\n')
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "non-empty lake-manifest packages",
    )
    lm.write_bytes(lm_orig)

    # 4. Minimal `{"forbidden_axioms_found": 0}` summary MUST fail --require-lean
    ax_p = repo / "lean" / "axioms_summary.json"
    rep_p = repo / "lean" / "AXIOMS_REPORT.txt"
    ax_orig = ax_p.read_bytes()
    rep_orig = rep_p.read_bytes()
    base_summary = json.loads(ax_orig.decode("utf-8"))
    rep_orig_txt = rep_orig.decode("utf-8")

    ax_p.write_bytes(b'{"forbidden_axioms_found": 0}\n')
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "minimal axioms_summary.json",
    )
    ax_p.write_bytes(ax_orig)

    # 5. CP05 negative control A: truncating theorem_map to 52 entries MUST fail
    s_52 = json.loads(ax_orig.decode("utf-8"))
    s_52["theorem_map"] = dict(list(base_summary["theorem_map"].items())[:52])
    s_52["theorem_map_count"] = 52
    ax_p.write_bytes((json.dumps(s_52, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 truncated 52-entry theorem_map",
    )

    # 6. CP05 negative control B: removing single target ThmH_e_exact_b1 MUST fail
    s_no_h1 = json.loads(ax_orig.decode("utf-8"))
    s_no_h1["theorem_map"].pop("ThmH_e_exact_b1")
    s_no_h1["theorem_map_count"] = len(s_no_h1["theorem_map"])
    ax_p.write_bytes((json.dumps(s_no_h1, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 missing ThmH_e_exact_b1",
    )

    # 7. CP05 negative control C: replacing a mapped theorem with def ClassInv MUST fail
    s_def_sub = json.loads(ax_orig.decode("utf-8"))
    s_def_sub["theorem_map"]["L1"] = "OddFlatGuardComplexity.ClassInv"
    ax_p.write_bytes((json.dumps(s_def_sub, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 mapped theorem replaced by ClassInv definition",
    )

    # 8. CP05 negative control D: omitting total/non-internal profiles or supporting_invariants MUST fail
    for omit_key in (
        "total_package_axiom_profile",
        "non_internal_axiom_profile",
        "supporting_invariants",
    ):
        s_omit = json.loads(ax_orig.decode("utf-8"))
        s_omit.pop(omit_key)
        ax_p.write_bytes((json.dumps(s_omit, indent=2) + "\n").encode("utf-8"))
        _assert_raises_runtime(
            lambda k=omit_key: vrg.verify_lean_sources(repo, require_lean=True),
            f"CP05 omitted {omit_key}",
        )

    # 9. CP05 negative control E: altered compiler commit MUST fail
    s_bad_commit = json.loads(ax_orig.decode("utf-8"))
    s_bad_commit["lean_commit"] = "0" * 40
    ax_p.write_bytes((json.dumps(s_bad_commit, indent=2) + "\n").encode("utf-8"))
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 altered lean_commit",
    )
    ax_p.write_bytes(ax_orig)

    # 10. CP05 negative control F: AXIOMS_REPORT.txt violation count 0 -> 1 MUST fail
    rep_p.write_bytes(
        rep_orig_txt.replace(
            "Forbidden/unexpected axiom or kernel violations: 0",
            "Forbidden/unexpected axiom or kernel violations: 1",
        ).encode("utf-8")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 AXIOMS_REPORT.txt violation count 0 -> 1",
    )

    # 11. CP05 negative control G: AXIOMS_REPORT.txt non-internal count off by 1 MUST fail
    rep_p.write_bytes(
        rep_orig_txt.replace(
            "Non-internal public declarations (!isPrivate && !isInternal): 160 (120 theorems)",
            "Non-internal public declarations (!isPrivate && !isInternal): 161 (120 theorems)",
        ).encode("utf-8")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 AXIOMS_REPORT.txt non-internal count off by 1",
    )

    # 12. CP05 negative control H: AXIOMS_REPORT.txt mapped target marked (def) instead of (theorem) MUST fail
    rep_p.write_bytes(
        rep_orig_txt.replace(
            "  L1: OddFlatGuardComplexity.class_budget_Bi (theorem) -> ['propext']",
            "  L1: OddFlatGuardComplexity.class_budget_Bi (def) -> ['propext']",
        ).encode("utf-8")
    )
    _assert_raises_runtime(
        lambda: vrg.verify_lean_sources(repo, require_lean=True),
        "CP05 AXIOMS_REPORT.txt mapped target marked (def)",
    )
    rep_p.write_bytes(rep_orig)
    assert vrg.verify_lean_sources(repo, require_lean=True)["axioms_summary_checked"] is True


def test_cr_byte_bom_cache_dir_gfm_and_lean_token_scanners(tmp_path: Path) -> None:
    """Verify CR/BOM/cache/tracked-.lake, GFM unescaped pipes, and all 8 forbidden Lean tokens."""
    repo = _create_synthetic_repo(tmp_path)
    assert vrg.verify_hygiene(repo, require_pdf=False)["cr_bytes"] == 0

    cr_file = repo / "notes.md"
    cr_file.write_bytes(b"# Title\r\nClean line\n")
    _assert_raises_runtime(lambda: vrg.verify_hygiene(repo), "CR byte injection")
    cr_file.unlink()

    bom_file = repo / "bom.txt"
    bom_file.write_bytes(b"\xef\xbb\xbfclean text\n")
    _assert_raises_runtime(lambda: vrg.verify_hygiene(repo), "UTF-8 BOM injection")
    bom_file.unlink()

    lake_cache = repo / "lean" / ".lake" / "build"
    lake_cache.mkdir(parents=True)
    (lake_cache / "Mod.olean").write_bytes(b"\x00\x01")
    assert vrg.verify_hygiene(repo)["cache_dirs"] == 0

    git_bin = shutil.which("git")
    if git_bin is not None:
        subprocess.run([git_bin, "-C", str(repo), "init", "-b", "main"], check=True, capture_output=True)
        subprocess.run(
            [git_bin, "-C", str(repo), "add", "-f", "lean/.lake/build/Mod.olean"],
            check=True,
            capture_output=True,
        )
        _assert_raises_runtime(lambda: vrg.verify_hygiene(repo), "tracked lean/.lake in git ls-files")

    # GFM unescaped pipes
    assert vrg.validate_markdown_tables("ok.md", "| A | B |\n|---|---|\n| `\\|R\\|` | `1` |\n") == 1
    _assert_raises_runtime(
        lambda: vrg.validate_markdown_tables("bad.md", "| A | B |\n|---|---|\n| `|R|` | `1` |\n"),
        "unescaped pipe",
    )

    # All 8 forbidden Lean tokens
    target = repo / "lean" / "OddFlatGuardComplexity" / "Carrier.lean"
    for snippet in (
        "theorem t : True := by " + "so" + "rry\n",
        "theorem t : True := by " + "ad" + "mit\n",
        "ax" + "iom magic : False\n",
        "un" + "safe def fastEval : Nat := 0\n",
        "theorem t : 1 = 1 := by " + "native_" + "decide\n",
        "#check " + "Classical." + "choice\n",
        "#check Lean." + "ofReduceBool\n",
        "#check Lean." + "trustCompiler\n",
    ):
        target.write_bytes(snippet.encode("utf-8"))
        _assert_raises_runtime(
            lambda: vrg.verify_lean_sources(repo, require_lean=False),
            f"Lean forbidden snippet {snippet.strip()!r}",
        )


def test_f14_denylist_canonicalization_redaction_and_samefile(tmp_path: Path) -> None:
    """Verify F14 canonical --denylist-file consumption, OSError fail-close, and token redaction."""
    repo = _create_synthetic_repo(tmp_path)
    ext_dir = tmp_path / "external_cfg"
    ext_dir.mkdir()

    dummy_tok = "__TEST_FORBIDDEN_TOKEN__"
    deny_file = ext_dir / "denylist.txt"
    deny_file.write_bytes(f"# test comment\n\n{dummy_tok}\n".encode("utf-8"))

    # Tilde-prefixed path resolving into ext_dir (via HOME/USERPROFILE override) while repo also
    # contains a literal `~` subdirectory with decoy contents: load_denylist_file MUST consume the
    # expanded external canonical file, never a repo-relative literal `~/...` file!
    decoy_tilde_dir = repo / "~"
    decoy_tilde_dir.mkdir()
    (decoy_tilde_dir / "denylist.txt").write_bytes(b"__WRONG_REPO_TILDE_DECOY__\n")
    old_cwd = Path.cwd()
    orig_env = {k: os.environ.get(k) for k in ("HOME", "USERPROFILE")}
    try:
        os.environ["HOME"] = str(ext_dir)
        os.environ["USERPROFILE"] = str(ext_dir)
        os.chdir(repo)
        loaded = vrg.load_denylist_file(Path("~/denylist.txt"), repo_root=repo)
        assert loaded == (dummy_tok.lower(),)
    finally:
        os.chdir(old_cwd)
        for k, v in orig_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
        shutil.rmtree(decoy_tilde_dir)

    # Clean repo passes; injected dummy token fails closed WITHOUT echoing dummy_tok in message!
    vrg.verify_hygiene(repo, extra_denylist=loaded)
    injected = repo / "injected.txt"
    injected.write_bytes(f"payload {dummy_tok} trailer\n".encode("utf-8"))
    exc = _assert_raises_runtime(
        lambda: vrg.verify_hygiene(repo, extra_denylist=loaded),
        "injected __TEST_FORBIDDEN_TOKEN__",
    )
    assert dummy_tok.lower() not in str(exc).lower(), "F14 regression: denylist token echoed!"
    injected.unlink()

    # Inside-repo and hard-linked denylist files must be rejected
    inside_deny = repo / "inside_denylist.txt"
    inside_deny.write_bytes(b"__SOME_TOKEN__\n")
    _assert_raises_runtime(
        lambda: vrg.load_denylist_file(inside_deny, repo_root=repo),
        "denylist inside repo root",
    )
    inside_deny.unlink()

    ext_hardlink = ext_dir / "hl_denylist.txt"
    os.link(repo / "LICENSE", ext_hardlink)
    _assert_raises_runtime(
        lambda: vrg.load_denylist_file(ext_hardlink, repo_root=repo),
        "external denylist hard-linked to repo file",
    )

    # Simulated OSError during os.path.samefile must fail closed (F14)
    orig_samefile = os.path.samefile
    try:
        def _boom(a, b):
            raise OSError("stat blocked")

        os.path.samefile = _boom
        _assert_raises_runtime(
            lambda: vrg.load_denylist_file(deny_file, repo_root=repo),
            "OSError during samefile check",
        )
    finally:
        os.path.samefile = orig_samefile


def test_generic_vendor_host_and_f15_pdf_trailer_id_scanners(tmp_path: Path) -> None:
    """Verify vendor/host rejection and F15 compact & multiline PDF /ID[...] detection."""
    for sample in (
        "My" + "Clau" + "de" + "Run",
        "draft " + "g" + "pt-5",
        "draft " + "op" + "us",
        "note " + "as" + "tra",
        "model " + "gem" + "ini",
        "win " + "D:" + "\\etc\\work",
        "posix " + "/us" + "ers/alice/doc",
        "doi " + "<PENDING_" + "ZENODO_TEST>",
        "old " + "2522" + "1840",
    ):
        _assert_raises_runtime(
            lambda s=sample: vrg.scan_text_for_forbidden_tokens("sample", s),
            f"forbidden sample {sample!r}",
        )

    clean_pdf = tmp_path / "clean.pdf"
    clean_pdf.write_bytes(_make_minimal_pdf("Clean theorem text."))
    assert vrg.scan_pdf_file(clean_pdf, require_embedded_fonts=False)["pdfinfo_scanned"] is True

    # F15: both compact `/ID[<...><...>]` and multiline `/ID\n[<...><...>]` MUST fail closed
    for idx, snippet in enumerate((b"/ID[<0123><0123>]", b"/ID\n  [<abcd><abcd>]")):
        id_pdf = tmp_path / f"trailer_id_{idx}.pdf"
        id_pdf.write_bytes(_make_minimal_pdf("Clean body.", trailer_id_snippet=snippet))
        _assert_raises_runtime(
            lambda p=id_pdf: vrg.scan_pdf_file(p, require_embedded_fonts=False, forbid_timestamps=True),
            f"PDF trailer ID variant #{idx}",
        )


def _load_script_module(mod_name: str, script_path: Path):
    spec = importlib.util.spec_from_file_location(mod_name, script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def test_cp06_render_atomicity_cp07_canonical_redirect_and_cp08_walk_onerror(
    tmp_path: Path,
) -> None:
    """Regression suite for CP06 (render publication), CP07 (canonical redirect), and CP08 (walk onerror)."""
    # --- CP06: paper/build_paper.py _render_pages atomic publication & page-count validation ---
    bp_mod = _load_script_module("_bp_cp06_test", REPO_ROOT / "paper" / "build_paper.py")
    render_dir = tmp_path / "ext_renders"
    render_dir.mkdir()
    (render_dir / "page-01.png").write_bytes(b"EXISTING_P1")
    (render_dir / "page-02.png").write_bytes(b"EXISTING_P2")
    (render_dir / "page-notes.png").write_bytes(b"EXISTING_NOTES")
    dummy_pdf = tmp_path / "two_page.pdf"
    dummy_pdf.write_bytes(b"%PDF-1.4\n%%EOF\n")

    orig_bp_run = bp_mod.subprocess.run
    orig_bp_which = bp_mod.shutil.which
    orig_bp_copy2 = bp_mod.shutil.copy2
    try:
        bp_mod.shutil.which = lambda cmd: (
            f"/usr/bin/{cmd}" if cmd in ("pdftoppm", "pdfinfo") else orig_bp_which(cmd)
        )

        # Control 1: 2 pages expected (via pdfinfo), only 1 page staged -> existing pages stay intact
        def _short_stage(cmd, **kwargs):
            if Path(cmd[0]).name.startswith("pdfinfo"):
                return subprocess.CompletedProcess(cmd, 0, stdout="Pages:          2\n", stderr="")
            prefix = Path(cmd[-1])
            (prefix.parent / "page-01.png").write_bytes(b"PARTIAL_NEW_P1")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        bp_mod.subprocess.run = _short_stage
        _assert_raises_runtime(
            lambda: bp_mod._render_pages(dummy_pdf, render_dir),
            "CP06 short staged page count (1 vs 2)",
        )
        assert (render_dir / "page-01.png").read_bytes() == b"EXISTING_P1"
        assert (render_dir / "page-02.png").read_bytes() == b"EXISTING_P2"
        assert (render_dir / "page-notes.png").read_bytes() == b"EXISTING_NOTES"
        assert not [p.name for p in render_dir.iterdir() if p.name.startswith(".tmp-")]

        # Control 2: 2 pages staged, first publication copy fails -> existing pages stay intact & .tmp cleaned
        def _full_stage(cmd, **kwargs):
            if Path(cmd[0]).name.startswith("pdfinfo"):
                return subprocess.CompletedProcess(cmd, 0, stdout="Pages:          2\n", stderr="")
            prefix = Path(cmd[-1])
            (prefix.parent / "page-01.png").write_bytes(b"NEW_P1")
            (prefix.parent / "page-02.png").write_bytes(b"NEW_P2")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

        def _failing_copy2(src, dst, *args, **kwargs):
            raise OSError("simulated publication copy failure")

        bp_mod.subprocess.run = _full_stage
        bp_mod.shutil.copy2 = _failing_copy2
        try:
            bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2)
            raise AssertionError("Expected OSError on simulated publication copy failure")
        except OSError:
            pass
        assert (render_dir / "page-01.png").read_bytes() == b"EXISTING_P1"
        assert (render_dir / "page-02.png").read_bytes() == b"EXISTING_P2"
        assert (render_dir / "page-notes.png").read_bytes() == b"EXISTING_NOTES"
        assert not [p.name for p in render_dir.iterdir() if p.name.startswith(".tmp-")]

        # Control 3: Successful 3->2 page shrink replaces 01..02 and removes obsolete page-03.png last
        (render_dir / "page-03.png").write_bytes(b"OBSOLETE_P3")
        bp_mod.shutil.copy2 = orig_bp_copy2
        assert bp_mod._render_pages(dummy_pdf, render_dir, expected_pages=2) == 2
        assert (render_dir / "page-01.png").read_bytes() == b"NEW_P1"
        assert (render_dir / "page-02.png").read_bytes() == b"NEW_P2"
        assert not (render_dir / "page-03.png").exists()
        assert (render_dir / "page-notes.png").read_bytes() == b"EXISTING_NOTES"
        assert not [p.name for p in render_dir.iterdir() if p.name.startswith(".tmp-")]
    finally:
        bp_mod.subprocess.run = orig_bp_run
        bp_mod.shutil.which = orig_bp_which
        bp_mod.shutil.copy2 = orig_bp_copy2

    # --- CP07: src/verify_guard_complexity.py redirected canonical ledger rejected ---
    vgc_mod = _load_script_module(
        "_vgc_cp07_test", REPO_ROOT / "src" / "verify_guard_complexity.py"
    )
    repo = _create_synthetic_repo(tmp_path)
    canon_path = repo / "data" / "guard_complexity_verification.json"
    readme_path = repo / "README.md"
    readme_path.write_bytes(b"# Companion Release 28 synthetic README\n")

    # Control 1: Normal unredirected canonical ledger is accepted
    assert (
        vgc_mod.validate_out_destination(canon_path, repo_root=repo)
        == repo.resolve(strict=True) / "data" / "guard_complexity_verification.json"
    )

    # Control 2: In-memory simulation where canonical ledger resolves to README.md rejects BOTH
    # default canonical path AND explicit README.md destination!
    orig_resolve = Path.resolve
    readme_resolved = readme_path.resolve(strict=True)
    canon_norm = os.path.normcase(str(canon_path))
    try:
        def _redirected_resolve(self: Path, strict: bool = False) -> Path:
            if os.path.normcase(str(self)) == canon_norm:
                return readme_resolved
            return orig_resolve(self, strict=strict)

        Path.resolve = _redirected_resolve  # type: ignore[method-assign]
        for bad_dest in (canon_path, readme_path):
            try:
                vgc_mod.validate_out_destination(bad_dest, repo_root=repo)
                raise AssertionError(
                    f"CP07 regression: redirected destination {bad_dest.name} was accepted"
                )
            except ValueError:
                pass
    finally:
        Path.resolve = orig_resolve  # type: ignore[method-assign]

    # Control 3: Mocked symlink on canonical ledger or data/ directory is rejected
    orig_is_symlink = Path.is_symlink
    try:
        for sym_target in (canon_path, repo / "data"):
            sym_norm = os.path.normcase(str(sym_target))
            Path.is_symlink = lambda self, t=sym_norm: (  # type: ignore[method-assign]
                True if os.path.normcase(str(self)) == t else orig_is_symlink(self)
            )
            try:
                vgc_mod.validate_out_destination(canon_path, repo_root=repo)
                raise AssertionError(f"CP07 regression: symlinked {sym_target.name} was accepted")
            except ValueError:
                pass
    finally:
        Path.is_symlink = orig_is_symlink  # type: ignore[method-assign]

    # --- CP08: src/verify_release28_gate.py os.walk onerror fails closed on PermissionError ---
    ext_cfg = tmp_path / "cp08_ext"
    ext_cfg.mkdir()
    deny_path = ext_cfg / "deny.txt"
    deny_path.write_bytes(b"__CP08_TEST_TOKEN__\n")

    orig_walk = os.walk
    try:
        def _perm_error_walk(top, topdown=True, onerror=None, followlinks=False):
            for dirpath, dirnames, filenames in orig_walk(
                top, topdown=topdown, onerror=onerror, followlinks=followlinks
            ):
                if Path(dirpath).name == "data":
                    err = PermissionError(13, "Permission denied", dirpath)
                    if onerror is not None:
                        onerror(err)
                    continue
                yield dirpath, dirnames, filenames

        os.walk = _perm_error_walk
        _assert_raises_runtime(
            lambda: vrg.load_denylist_file(deny_path, repo_root=repo),
            "CP08 PermissionError during os.walk in load_denylist_file",
        )
        _assert_raises_runtime(
            lambda: vrg.verify_hygiene(repo),
            "CP08 PermissionError during os.walk in verify_hygiene",
        )
    finally:
        os.walk = orig_walk

