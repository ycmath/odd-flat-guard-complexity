#!/usr/bin/env python3
"""Positional numerical, formula, and table verification gate for Companion Release 28.

Uses only the Python standard library and binds printed tables, headers, critical
inequalities, example leaf counts, Lean 4 declaration rows, and finite verification
cells positionally to independently recomputed exact integer formulas (and to
``data/guard_complexity_verification.json`` and ``lean/axioms_summary.json`` when
present). The ``--mutation-test`` option monkeypatches the in-memory file reader
(never writing any mutated file) to confirm that cell swaps, row swaps, header swaps,
module swaps, inequality flips, and parameter perturbations all fail closed.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verify_paper_numbers.py"
    )

PAPER_DIR = Path(__file__).resolve().parent
REPO_ROOT = PAPER_DIR.parent
DATA_JSON = REPO_ROOT / "data" / "guard_complexity_verification.json"
LEAN_JSON = REPO_ROOT / "lean" / "axioms_summary.json"
LEAN_REPORT = REPO_ROOT / "lean" / "AXIOMS_REPORT.txt"
LEAN_SRC_DIR = REPO_ROOT / "lean" / "OddFlatGuardComplexity"

SUPERSEDED_R21_V100 = "2522" + "1840"
PENDING_TOKEN = "<PENDING_" + "ZENODO_"

MANUSCRIPT_FILES: tuple[str, ...] = (
    "paper.tex",
    "refs.bib",
    "sections/01_introduction.tex",
    "sections/02_preliminaries.tex",
    "sections/03_lower_bounds.tex",
    "sections/04_constructions_and_exact.tex",
    "sections/04b_complete_classification.tex",
    "sections/05_secondary_and_constants.tex",
    "sections/06_open_problems.tex",
    "sections/07_appendix_artifacts.tex",
)


def _read_text(rel_path: str) -> str:
    """Default file reader (monkeypatched in memory during --mutation-test)."""
    return (PAPER_DIR / rel_path).read_text(encoding="utf-8")


def _eta(b: int, h: int) -> int:
    if h == 0:
        return 0
    if 1 <= h < b:
        return h - 1
    if b <= h <= b + 1:
        return h - 2
    if (b, h) == (3, 5):
        return 2
    return b


def _compute_exact(
    b: int, h: int, m: int, c1: int | None
) -> tuple[int, int, int | None, int, int | None]:
    """Return (n, L_R24, G_star, exact_L_min, saving_vs_G_star)."""
    n = h + m
    l_r24 = 4 * b * b + 8 * m - 8 * b + (4 * h + 2 if h >= 1 else 0)
    if b == 1:
        if c1 is None:
            raise ValueError("c1 is required when b == 1")
        if h == 0:
            lmin = 2 * n
        elif c1 == 1:
            lmin = 2 * n + 2
        else:
            lmin = 2 * n + 4
        return n, l_r24, None, lmin, None
    gs = 4 * b * b + 2 * (n - b)
    if b == 2:
        lmin = 2 * n + (12 if h <= 5 else 11)
    else:
        lmin = gs - _eta(b, h)
    return n, l_r24, gs, lmin, gs - lmin


def _norm_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s.strip())


def _skip_brace_group(text: str, pos: int, label: str) -> int:
    if pos >= len(text) or text[pos] != "{":
        raise AssertionError(f"Missing column spec brace in {label}")
    depth = 0
    while pos < len(text):
        ch = text[pos]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return pos + 1
        pos += 1
    raise AssertionError(f"Unclosed column spec brace in {label}")


def _extract_table_by_label(tex: str, label: str) -> tuple[list[str], list[list[str]]]:
    """Extract (header_cells, body_rows) for a table or longtable carrying \\label{label}."""
    needle = f"\\label{{{label}}}"
    for m_env in re.finditer(
        r"\\begin\{(table|longtable)\}.*?\\end\{\1\}", tex, re.S
    ):
        kind = m_env.group(1)
        block = m_env.group(0)
        if needle not in block:
            continue
        if kind == "table":
            m_tab = re.search(r"\\begin\{tabular\}", block)
            if m_tab is None:
                raise AssertionError(f"Missing tabular inside table {label}")
            pos = _skip_brace_group(block, m_tab.end(), label)
            end_idx = block.find(r"\end{tabular}", pos)
            if end_idx < 0:
                raise AssertionError(f"Missing \\end{{tabular}} inside table {label}")
            body = block[pos:end_idx]
            m_top = re.search(r"\\toprule(.*?)\\midrule", body, re.S)
            m_mid = re.search(r"\\midrule(.*?)\\bottomrule", body, re.S)
            if m_top is None or m_mid is None:
                raise AssertionError(f"Missing booktabs rules inside table {label}")
            header_raw = m_top.group(1).strip()
            body_raw = m_mid.group(1)
        else:
            start_tag = r"\begin{longtable}"
            pos = block.find(start_tag) + len(start_tag)
            pos = _skip_brace_group(block, pos, label)
            end_idx = block.find(r"\end{longtable}", pos)
            if end_idx < 0:
                raise AssertionError(f"Missing \\end{{longtable}} inside {label}")
            body = block[pos:end_idx]
            fh_idx = body.find(r"\endfirsthead")
            lf_idx = body.find(r"\endlastfoot")
            if fh_idx < 0 or lf_idx < 0:
                raise AssertionError(
                    f"Missing \\endfirsthead or \\endlastfoot in longtable {label}"
                )
            head_part = body[:fh_idx]
            m_top = re.search(r"\\toprule(.*?)\\midrule", head_part, re.S)
            if m_top is None:
                raise AssertionError(f"Missing \\toprule/\\midrule in longtable {label}")
            header_raw = m_top.group(1).strip()
            eh_idx = body.find(r"\endhead", fh_idx + len(r"\endfirsthead"))
            if eh_idx < 0:
                raise AssertionError(f"Missing \\endhead in longtable {label}")
            cont_part = body[fh_idx + len(r"\endfirsthead") : eh_idx]
            if f"Table~\\ref{{{label}}} (continued)" not in cont_part:
                raise AssertionError(
                    f"Missing continuation caption in longtable {label}"
                )
            m_ctop = re.search(r"\\toprule(.*?)\\midrule", cont_part, re.S)
            if m_ctop is None:
                raise AssertionError(
                    f"Missing continuation \\toprule/\\midrule in longtable {label}"
                )
            cont_raw = m_ctop.group(1).strip()
            if cont_raw.endswith(r"\\"):
                cont_raw = cont_raw[:-2].strip()
            cont_headers = [_norm_ws(c) for c in _split_cells(cont_raw)]
            body_raw = body[lf_idx + len(r"\endlastfoot") :]

        if header_raw.endswith(r"\\"):
            header_raw = header_raw[:-2].strip()
        headers = [_norm_ws(c) for c in _split_cells(header_raw)]
        if kind == "longtable" and cont_headers != headers:
            raise AssertionError(
                f"longtable {label} continuation header mismatch: "
                f"{cont_headers!r} != {headers!r}"
            )
        rows: list[list[str]] = []
        for line in _split_rows(body_raw):
            cleaned = re.sub(r"\\addlinespace(?:\[[^\]]*\])?", "", line)
            cleaned = cleaned.replace(r"\midrule", "").strip()
            if not cleaned:
                continue
            rows.append([_norm_ws(c) for c in _split_cells(cleaned)])
        return headers, rows
    raise AssertionError(f"Table with {needle} not found")


def _split_rows(segment: str) -> list[str]:
    """Split LaTeX tabular rows on top-level '\\\\' (ignoring nested braces)."""
    rows: list[str] = []
    buf: list[str] = []
    depth = 0
    i = 0
    n = len(segment)
    while i < n:
        ch = segment[i]
        if ch == "{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch == "}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "\\" and i + 1 < n and segment[i + 1] == "\\":
            rows.append("".join(buf))
            buf.clear()
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        rows.append(tail)
    return rows


def _split_cells(row: str) -> list[str]:
    """Split a LaTeX tabular row on top-level '&'."""
    cells: list[str] = []
    buf: list[str] = []
    depth = 0
    for i, ch in enumerate(row):
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        if depth == 0 and ch == "&" and (i == 0 or row[i - 1] != "\\"):
            cells.append("".join(buf))
            buf.clear()
        else:
            buf.append(ch)
    cells.append("".join(buf))
    return cells


def _assert_ordered_tokens(text: str, label: str, tokens: list[str]) -> None:
    """Assert every token appears strictly in sequence inside text with numeric boundaries."""
    pos = 0
    for idx, tok in enumerate(tokens):
        pat = re.escape(tok)
        if tok and tok[0].isdigit():
            pat = r"(?<!\d)" + pat
        if tok and tok[-1].isdigit():
            pat = pat + r"(?!\d)"
        m = re.search(pat, text[pos:])
        if m is None:
            raise AssertionError(
                f"[{label}] Missing or out-of-order token #{idx}: {tok!r}"
            )
        pos += m.end()


def _extract_env_by_label(tex: str, env: str, label: str) -> str:
    """Extract normalized text of the \\begin{env}...\\label{label}...\\end{env} block."""
    needle = f"\\label{{{label}}}"
    pat = re.compile(rf"\\begin\{{{re.escape(env)}\}}.*?\\end\{{{re.escape(env)}\}}", re.S)
    for m in pat.finditer(tex):
        if needle in m.group(0):
            return _norm_ws(m.group(0))
    raise AssertionError(f"Environment {env!r} with {needle} not found")


def _fmt_tex_int(val: int) -> str:
    return f"{val:,}".replace(",", "{,}")


def _clean_tex_ident_list(cell: str) -> tuple[str, ...]:
    """Extract ordered literal Lean identifiers from a \\texttt{...} cell."""
    out: list[str] = []
    for m in re.finditer(r"\\texttt\{([^}]*)\}", cell):
        ident = re.sub(r"\\allowbreak\s*", "", m.group(1)).replace(r"\_", "_").strip()
        if ident:
            out.append(ident)
    return tuple(out)


def _check_overview_table(intro_tex: str) -> None:
    headers, rows = _extract_table_by_label(intro_tex, "tab:overview")
    expected_headers = [
        "Regime",
        r"$L_{\LR}(g)$~\cite{Yang2026R24}",
        r"$\Gstar$",
        r"Exact $\Lmin(k, g)$",
        "Reference",
    ]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:overview header mismatch: {headers!r} != {expected_headers!r}"
        )
    expected_rows: list[list[str]] = [
        [r"$b = 1,\; h = 0$", r"$8n - 4$", "---", r"$2n$", r"Thm.~\ref{thm:T1}"],
        [
            r"$b = 1,\; h \ge 1,\; c_1 = 1$",
            r"$4n + 2$",
            "---",
            r"$2n + 2$",
            r"Thm.~\ref{thm:T1}",
        ],
        [
            r"$b = 1,\; h \ge 1,\; c_1 \ge 2$",
            r"$8c_1 + 4h - 2$",
            "---",
            r"$2n + 4$",
            r"Thm.~\ref{thm:T1}",
        ],
        [r"$b = 2,\; h = 0$", r"$8m$", r"$2n + 12$", r"$2n + 12$", r"Thm.~\ref{thm:T2}"],
        [
            r"$b = 2,\; 1 \le h \le 5$",
            r"$8m + 4h + 2$",
            r"$2n + 12$",
            r"$2n + 12$",
            r"Thm.~\ref{thm:T3}",
        ],
        [
            r"$b = 2,\; h \ge 6$",
            r"$8m + 4h + 2$",
            r"$2n + 12$",
            r"$2n + 11$",
            r"Thm.~\ref{thm:B}",
        ],
        [
            r"$b \ge 3,\; h = 0$",
            r"$4b^2 + 8(m - b)$",
            r"$\Lstar$",
            r"$\Lstar$",
            r"Thm.~\ref{thm:T2}",
        ],
        [
            r"$b \ge 3,\; h = 1$",
            r"$4b^2 + 8(m - b) + 6$",
            r"$\Lstar$",
            r"$\Lstar$",
            r"Thm.~\ref{thm:T2}",
        ],
        [
            r"$b \ge 3,\; 2 \le h < b$",
            r"$4b^2 + 8(m - b) + 4h + 2$",
            r"$\Lstar$",
            r"$\Lstar - (h - 1)$",
            r"Thm.~\ref{thm:A}",
        ],
        [
            r"$b \ge 3,\; b \le h \le b + 1$",
            r"$4b^2 + 8(m - b) + 4h + 2$",
            r"$\Lstar$",
            r"$\Lstar - (h - 2)$",
            r"Thm.~\ref{thm:A}",
        ],
        [r"$b = 3,\; h = 5$", r"$8m + 34$", r"$2n + 30$", r"$2n + 28$", r"Thm.~\ref{thm:T5}"],
        [
            r"$b = 3,\; h \ge 6$",
            r"$8m + 4h + 14$",
            r"$2n + 30$",
            r"$2n + 27$",
            r"Thm.~\ref{thm:A}",
        ],
        [
            r"$b \ge 4,\; h \ge b + 2$",
            r"$4b^2 + 8(m - b) + 4h + 2$",
            r"$\Lstar$",
            r"$4b^2 + 2n - 3b$",
            r"Thm.~\ref{thm:A}",
        ],
    ]
    if rows != expected_rows:
        raise AssertionError(
            f"tab:overview mismatch (got {len(rows)} rows, expected {len(expected_rows)}): "
            f"{rows!r}"
        )


BENCHMARK_SPECS: tuple[tuple[str, int, int, int, int | None], ...] = (
    ("$(1)$", 1, 0, 1, 1),
    ("$(1, 1, 1)$", 1, 0, 3, 3),
    ("$(0, 1)$", 1, 1, 1, 1),
    ("$(0, 0, 1)$", 1, 2, 1, 1),
    ("$(0, 1, 1)$", 1, 1, 2, 2),
    ("$(1, 2)$", 2, 0, 2, None),
    ("$(1, 1, 2)$", 2, 0, 3, None),
    ("$(0, 0, 1, 2)$", 2, 2, 2, None),
    ("$(0^6, 1, 2)$", 2, 6, 2, None),
    ("$(0, 0, 1, 2, 3)$", 3, 2, 3, None),
    ("$(0, 0, 1, -1, 2, 3)$", 3, 2, 4, None),
    ("$(0^3, 1, 2, 3)$", 3, 3, 3, None),
    ("$(0^4, 1, 2, 3)$", 3, 4, 3, None),
    ("$(0^5, 1, 2, 3)$", 3, 5, 3, None),
    ("$(0^6, 1, 2, 3)$", 3, 6, 3, None),
    ("$(0^2, 1, 2, 3, 4)$", 4, 2, 4, None),
    ("$(0^2, 1, -1, 2, 3, 4)$", 4, 2, 5, None),
    ("$(0^3, 1, 2, 3, 4)$", 4, 3, 4, None),
    ("$(0^4, 1, 2, 3, 4)$", 4, 4, 4, None),
    ("$(0^5, 1, 2, 3, 4)$", 4, 5, 4, None),
    ("$(0^6, 1, 2, 3, 4)$", 4, 6, 4, None),
    ("$(0^7, 1, 2, 3, 4)$", 4, 7, 4, None),
    ("$(0^{11}, 1, 2, 3, 4)$", 4, 11, 4, None),
    ("$(0^{12}, 1, 2, 3, 4)$", 4, 12, 4, None),
    ("$(0^4, 1, 2, 3, 4, 5)$", 5, 4, 5, None),
    ("$(0^5, 1, 2, 3, 4, 5)$", 5, 5, 5, None),
    ("$(0^6, 1, 2, 3, 4, 5)$", 5, 6, 5, None),
    ("$(0^7, 1, 2, 3, 4, 5)$", 5, 7, 5, None),
)


def _check_benchmark_table(complete_tex: str) -> None:
    headers, rows = _extract_table_by_label(complete_tex, "tab:benchmarks")
    expected_headers = [
        "Signature",
        "$b$",
        "$h$",
        "$m$",
        "$n$",
        r"$L_{\LR}$",
        r"$\Gstar$",
        r"Exact $\Lmin$",
        r"Saving vs.\ $\Gstar$",
    ]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:benchmarks header mismatch: {headers!r} != {expected_headers!r}"
        )
    if len(rows) != len(BENCHMARK_SPECS):
        raise AssertionError(
            f"tab:benchmarks row count {len(rows)} != {len(BENCHMARK_SPECS)}"
        )
    for idx, (got, (sig, b, h, m, c1)) in enumerate(
        zip(rows, BENCHMARK_SPECS, strict=True)
    ):
        n, l_r24, gs, lmin, sav = _compute_exact(b, h, m, c1)
        exp = [
            sig,
            f"${b}$",
            f"${h}$",
            f"${m}$",
            f"${n}$",
            f"${l_r24}$",
            "---" if gs is None else f"${gs}$",
            f"${lmin}$",
            "---" if sav is None else f"${sav}$",
        ]
        if got != exp:
            raise AssertionError(
                f"tab:benchmarks row {idx} ({sig}) mismatch: {got!r} != {exp!r}"
            )


def _check_e_exact_table(sec_tex: str) -> None:
    headers, rows = _extract_table_by_label(sec_tex, "tab:e-exact")
    expected_headers = [
        "Regime",
        r"Exact $\Levar(k, g)$",
        r"Exact $\Letot(k, g)$",
        r"$T_0$-safe witness",
    ]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:e-exact header mismatch: {headers!r} != {expected_headers!r}"
        )
    expected_rows = [
        [r"$b \ge 2,\; h \ge 0$", r"$4b^2 + 2n - 3b$", r"$\Lmin(k, g)$", "Yes (separate)"],
        [
            r"$b = 1,\; h = 0,\; c_1 = 1$",
            r"$1$ ($2$ if $T_0$-safe)",
            r"$2$",
            r"$y_0 \vee Py_0$ for $T_0$-safe",
        ],
        [
            r"$b = 1,\; h = 0,\; c_1 \ge 2$",
            r"$2n$",
            r"$2n$",
            r"Yes ($Z \vee PZ$)",
        ],
        [
            r"$b = 1,\; h \ge 1,\; c_1 = 1$",
            r"$2n$",
            r"$2n + 2$",
            r"Yes (Thm.~\ref{thm:T6}(iii)(b))",
        ],
        [
            r"$b = 1,\; h \ge 1,\; c_1 \ge 2$",
            r"$2n + 2$",
            r"$2n + 4$",
            r"Yes (Thm.~\ref{thm:T6}(iii)(b))",
        ],
    ]
    if rows != expected_rows:
        raise AssertionError(f"tab:e-exact mismatch: {rows!r} != {expected_rows!r}")


EXPECTED_LEAN_MAP: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    (r"Def.~\ref{def:carrier}", "Carrier", ("Mk", "Mk.swapBounds", "CloneTerm", "eval_all_top")),
    (
        r"Lemma~\ref{lem:hasse}",
        "Carrier",
        ("hasseDist", "hasseDist_subadd_meet", "hasseDist_subadd_join", "hasseDist_swap_bounds"),
    ),
    (r"Eq.~\eqref{eq:DX-def}", "Detectors", ("dxTerm",)),
    (r"Def.~\ref{def:cells}", "Cells", ("Cell",)),
    (r"Eq.~\eqref{eq:exact-guard}", "Guards", ("IsExactGuardFor",)),
    (r"Prop.~\ref{prop:r24} (formula)", "Guards", ("r24LeafCount_formula",)),
    (
        r"Prop.~\ref{prop:r24} (baseline)",
        "MainTheorems",
        ("padLeaves", "r24_baseline_proposition"),
    ),
    (r"Rem.~\ref{rem:bridge} ($b = 0$)", "Guards", ("no_exact_guard_all_neut",)),
    (
        r"Sec.~\ref{subsec:norm-accounting}",
        "NNF",
        ("NNFTerm", "toNNF", "invP_push", "bCls_eq"),
    ),
    (r"Prop.~\ref{prop:leaf-accounting}", "NNF", ("leafCount_accounting",)),
    (
        r"Prop.~\ref{prop:cross-class}",
        "NNF",
        ("dCrossPos_ge_two", "dCrossNeg_ge_two", "dCross_ge_two_pruned"),
    ),
    (
        r"Lemma~\ref{lem:L1}",
        "ClassBudget",
        ("ClassInv", "class_budget_inv", "class_budget_Bi"),
    ),
    (
        r"Cor.~\ref{cor:L1p}",
        "ClassBudget",
        (
            "b1_bInt_ge_two_c",
            "bCls_ge_bounds",
            "leafCount_ge_reduced",
            "leafCount_ge_reduced_pruned",
        ),
    ),
    (
        r"Lemma~\ref{lem:L0}",
        "NeutralBudget",
        ("pureData", "countNe_le_pureW", "pure_e_term"),
    ),
    (
        r"Lemma~\ref{lem:L2}",
        "NeutralBudget",
        ("B1Inv", "b1_inv_all", "b1_neutral_budget"),
    ),
    (
        r"Lemma~\ref{lem:L3}",
        "NeutralBudget",
        ("qCost", "LinInv", "lin_inv_all", "aB_add_eB_ge_two_h"),
    ),
    (r"Lemma~\ref{lem:L4}", "NeutralBudget", ("outer_eB_clash_bound",)),
    (
        r"Lemma~\ref{lem:L5}",
        "NeutralBudget",
        ("signed_multigraph_component_bound",),
    ),
    (
        r"Lemmas~\ref{lem:C1}--\ref{lem:C3}",
        "CompleteClassification",
        ("IsPruned", "prune_spec", "neutRows_accounting", "defective_row_inequality"),
    ),
    (
        r"Lemmas~\ref{lem:C4}--\ref{lem:C5}",
        "CompleteClassification",
        (
            "PinUFInv",
            "pinUF_build_spec",
            "row_deletion_and_budget",
            "improved_neutral_budget",
            "b3_h3_lower_bound",
        ),
    ),
    (
        r"Lemma~\ref{lem:C5} ($e$-terms)",
        "NeutralExact",
        ("improved_neutral_budget_eterm",),
    ),
    (
        r"Thm.~\ref{thm:T1}",
        "MainTheorems",
        ("theorem_T1_even", "theorem_T1_mixed_single", "theorem_T1_mixed_multi"),
    ),
    (
        r"Prop.~\ref{prop:gamma-star}",
        "UpperBounds",
        (
            "gammaStar_exact",
            "gammaStar_leafCount",
            "gammaStar_savings_pos",
            "gammaStar_savings_zero",
        ),
    ),
    (r"Thm.~\ref{thm:T2}", "MainTheorems", ("theorem_T2_h0", "theorem_T2_h1")),
    (
        r"Thm.~\ref{thm:T3}",
        "MainTheorems",
        (
            "theorem_T3_lower_b2",
            "theorem_T3_lower_b3",
            "theorem_T3_lower_b_ge4",
            "theorem_T5_exact_b2_h_le5",
        ),
    ),
    (
        r"Def.~\ref{def:admissible-E}, Thm.~\ref{thm:T4}",
        "UpperBounds",
        (
            "SelectorBehaviour",
            "BConj",
            "AdmissibleE",
            "gammaEmb_exact",
            "gammaEmb_exact_semantic",
            "gammaEmb_leafCount",
            "exists_admissibleE_h2",
            "exists_admissibleE_h3",
            "exists_admissibleE_h4",
            "exists_admissibleE_h5",
            "exists_admissibleE_general",
        ),
    ),
    (
        r"Thm.~\ref{thm:T5}",
        "MainTheorems",
        (
            "theorem_T5_exact_b2_h_le5",
            "theorem_T5_exact_b_ge3_h2",
            "theorem_T5_exact_b3_h4_h5",
            "theorem_T5_exact_b_ge3_large_h",
            "theorem_T5_upper_b2",
            "theorem_T5_upper_h3",
            "theorem_T5_upper_h4_h5",
            "theorem_T5_upper_q",
        ),
    ),
    (
        r"Def.~\ref{def:weak-E}",
        "CompleteClassification",
        ("WeakSelectorBehaviour", "WeakAdmissibleE"),
    ),
    (
        r"Thm.~\ref{thm:B}",
        "CompleteClassification",
        (
            "gammaTwoBlockLargeH_exact",
            "gammaTwoBlockLargeH_leafCount",
            "theorem_B_b2_h_ge6_exact",
        ),
    ),
    (
        r"Thm.~\ref{thm:D}, Cor.~\ref{cor:kq}",
        "CompleteClassification",
        (
            "gammaUnivEmb",
            "gammaUnivEmb_leafCount",
            "gammaUnivEmb_exact",
            "gammaUnivEmb_exact_semantic",
            "kqFamily",
            "kqFamily_weak_admissible",
            "kqFamily_leafCount",
            "kq_weak_admissible",
        ),
    ),
    (
        r"Thm.~\ref{thm:E}",
        "CompleteClassification",
        (
            "eta",
            "sWeak",
            "exists_weakAdmissibleE_opt",
            "weakAdmissibleE_lower",
            "theorem_E_sWeak_exact",
        ),
    ),
    (
        r"Thm.~\ref{thm:A}",
        "CompleteClassification",
        (
            "exactMinLeaves",
            "theorem_A_complete_classification",
            "theorem_A_full_saving_threshold",
        ),
    ),
    (
        r"Thm.~\ref{thm:F}",
        "CompleteClassification",
        (
            "sStrictFormula",
            "sStrict_lower",
            "theorem_F_sStrict_exact",
            "theorem_F_strict_threshold",
        ),
    ),
    (
        r"Thm.~\ref{thm:G}",
        "CompleteClassification",
        (
            "theorem_G_rank_independence",
            "theorem_G_individual_guard_not_automatic",
            "theorem_G_no_lattice_retraction",
        ),
    ),
    (
        r"Thm.~\ref{thm:T6}(i)",
        "Secondary",
        (
            "depth_ge_ceilLog2_leafCount",
            "theorem_T6_depth_b1",
            "theorem_T6_depth_b_ge2",
            "kraft_weighted_meet",
            "theorem_T6_depth_uniform_additive",
        ),
    ),
    (
        r"Thm.~\ref{thm:T6}(ii)",
        "Secondary",
        (
            "theorem_T6_dag_lower",
            "theorem_T6_dag_upper_b1",
            "theorem_T6_dag_upper_b_ge2",
        ),
    ),
    (
        r"Thm.~\ref{thm:T6}(iii), Rem.~\ref{rem:e-safety}",
        "Secondary",
        (
            "ExactExt",
            "theorem_T6_const_bot_top_elim",
            "theorem_T6_const_bot_top_threshold_iff",
            "theorem_T6_e_guard_b_ge2",
            "theorem_T6_e_guard_b1_single_even",
            "theorem_T6_e_guard_b1_t0_safe",
            "theorem_T6_e_guard_b1_t0_safe_min",
        ),
    ),
    (
        r"Thm.~\ref{thm:H}",
        "NeutralExact",
        ("theorem_H_e_exact_b_ge2", "theorem_H_e_exact_b1"),
    ),
)

EXPECTED_MODULE_COUNTS: tuple[tuple[str, int, int, int, int], ...] = (
    ("Carrier", 270, 186, 151, 84),
    ("Detectors", 242, 135, 66, 56),
    ("Cells", 216, 98, 72, 34),
    ("Guards", 31, 25, 17, 14),
    ("NNF", 244, 149, 83, 31),
    ("ClassBudget", 178, 18, 12, 8),
    ("NeutralBudget", 789, 60, 23, 9),
    ("UpperBounds", 456, 93, 55, 29),
    ("MainTheorems", 145, 29, 19, 17),
    ("Secondary", 951, 315, 204, 72),
    ("CompleteClassification", 1184, 220, 111, 62),
    ("NeutralExact", 135, 18, 8, 3),
)


def _check_lean_tables(app_tex: str) -> None:
    headers, rows = _extract_table_by_label(app_tex, "tab:lean-map")
    expected_headers = ["Manuscript result", "Submodule", "Lean~4 declarations"]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:lean-map header mismatch: {headers!r} != {expected_headers!r}"
        )
    if len(rows) != len(EXPECTED_LEAN_MAP):
        raise AssertionError(
            f"tab:lean-map row count {len(rows)} != {len(EXPECTED_LEAN_MAP)}"
        )

    printed_decls: list[str] = []
    for idx, (got, (exp_res, exp_mod, exp_decls)) in enumerate(
        zip(rows, EXPECTED_LEAN_MAP, strict=True)
    ):
        if len(got) != 3:
            raise AssertionError(f"tab:lean-map row {idx} expected 3 cells, got {got!r}")
        got_res = got[0]
        got_mods = _clean_tex_ident_list(got[1])
        got_decls = _clean_tex_ident_list(got[2])
        if got_res != exp_res or got_mods != (exp_mod,) or got_decls != exp_decls:
            raise AssertionError(
                f"tab:lean-map row {idx} mismatch: "
                f"got ({got_res!r}, {got_mods!r}, {got_decls!r}) != "
                f"expected ({exp_res!r}, {(exp_mod,)!r}, {exp_decls!r})"
            )
        # Ensure no stray prose tokens outside \texttt{...} in module/decl cells
        if re.sub(r"\\texttt\{[^}]*\}", "", got[1]).strip() != "":
            raise AssertionError(f"tab:lean-map row {idx} stray text in module cell: {got[1]!r}")
        if re.sub(r"\\texttt\{[^}]*\}[,\s]*", "", got[2]).strip() != "":
            raise AssertionError(f"tab:lean-map row {idx} stray text in decl cell: {got[2]!r}")
        printed_decls.extend(got_decls)

    allowed_xref_dups = {"theorem_T5_exact_b2_h_le5"}
    dups = {d for d in set(printed_decls) if printed_decls.count(d) > 1}
    if dups != allowed_xref_dups:
        raise AssertionError(
            f"tab:lean-map unexpected duplicate declarations: {sorted(dups)!r} "
            f"(expected only {sorted(allowed_xref_dups)!r})"
        )
    printed_decl_set = set(printed_decls)

    m_headers, m_rows = _extract_table_by_label(app_tex, "tab:lean-modules")
    exp_m_headers = [
        "Submodule",
        "Total decls",
        "Non-internal",
        "Curated public",
        "Curated theorems",
    ]
    if m_headers != exp_m_headers:
        raise AssertionError(
            f"tab:lean-modules header mismatch: {m_headers!r} != {exp_m_headers!r}"
        )
    if len(m_rows) != len(EXPECTED_MODULE_COUNTS) + 1:
        raise AssertionError(
            f"tab:lean-modules row count {len(m_rows)} != {len(EXPECTED_MODULE_COUNTS) + 1}"
        )

    exp_totals = (
        sum(x[1] for x in EXPECTED_MODULE_COUNTS),
        sum(x[2] for x in EXPECTED_MODULE_COUNTS),
        sum(x[3] for x in EXPECTED_MODULE_COUNTS),
        sum(x[4] for x in EXPECTED_MODULE_COUNTS),
    )

    if LEAN_JSON.is_file():
        ax = json.loads(LEAN_JSON.read_text(encoding="utf-8"))
        if ax.get("schema_version") != "2.0":
            raise AssertionError(f"Unexpected axioms_summary schema: {ax.get('schema_version')!r}")
        if ax.get("forbidden_axioms_found") != 0 or not ax.get("all_mapped_are_theorems"):
            raise AssertionError("axioms_summary.json reports forbidden axioms or non-theorem map")
        for key in (
            "unsafe_count",
            "opaque_count",
            "custom_axiom_count",
            "extern_count",
            "implemented_by_count",
            "reachable_partial_count",
        ):
            if ax.get(key) != 0:
                raise AssertionError(f"axioms_summary.json {key} != 0")
        tmap: dict[str, str] = ax["theorem_map"]
        if len(tmap) != 95:
            raise AssertionError(f"Expected 95 theorem_map entries, got {len(tmap)}")
        expected_tmap_short = {fq.split("OddFlatGuardComplexity.", 1)[1] for fq in tmap.values()}
        missing_tm = sorted(expected_tmap_short - printed_decl_set)
        if missing_tm:
            raise AssertionError(f"tab:lean-map missing theorem_map decls: {missing_tm!r}")
        sup: dict[str, str] = ax["supporting_invariants"]
        if len(sup) != 17:
            raise AssertionError(f"Expected 17 supporting_invariants entries, got {len(sup)}")
        expected_sup_short = {fq.split("OddFlatGuardComplexity.", 1)[1] for fq in sup.values()}
        missing_sup = sorted(expected_sup_short - printed_decl_set)
        if missing_sup:
            raise AssertionError(f"tab:lean-map missing supporting_invariants: {missing_sup!r}")
        json_mod_rows = tuple(
            (
                entry["module"].split(".")[-1],
                int(entry["total_decls"]),
                int(entry["non_internal_decls"]),
                int(entry["curated_public_decls"]),
                int(entry["curated_public_theorems"]),
            )
            for entry in ax["per_module_counts"]
        )
        if json_mod_rows != EXPECTED_MODULE_COUNTS:
            raise AssertionError("Per-module counts in JSON differ from EXPECTED_MODULE_COUNTS")
        if (
            int(ax["total_package_decls"]),
            int(ax["non_internal_decls"]),
            int(ax["curated_public_decls"]),
            int(ax["curated_public_theorems"]),
        ) != exp_totals:
            raise AssertionError("Population totals in JSON differ from per-module sums")
        tot_p = ax["total_package_axiom_profile"]
        ni_p = ax["non_internal_axiom_profile"]
        cur_p = ax["curated_axiom_profile"]
        ct_p = ax["curated_theorem_axiom_profile"]
        tot_thm = int(ax["total_package_theorems"])
        ni_thm = int(ax["non_internal_theorems"])
        partial_cnt = int(ax["partial_decl_count"])
        reach_cnt = int(ax["reachable_package_decls_count"])
        json_bytes = LEAN_JSON.stat().st_size
        rep_bytes = LEAN_REPORT.stat().st_size if LEAN_REPORT.is_file() else 39935
        rep_lines = (
            len(LEAN_REPORT.read_text(encoding="utf-8").splitlines())
            if LEAN_REPORT.is_file()
            else 588
        )
    else:
        tot_p = {"[]": 1600, "[propext]": 611, "[Quot.sound]": 2, "[propext, Quot.sound]": 2628}
        ni_p = {"[]": 812, "[propext]": 256, "[Quot.sound]": 1, "[propext, Quot.sound]": 277}
        cur_p = {"[]": 410, "[propext]": 160, "[Quot.sound]": 1, "[propext, Quot.sound]": 250}
        ct_p = {"[]": 86, "[propext]": 121, "[Quot.sound]": 1, "[propext, Quot.sound]": 211}
        tot_thm, ni_thm, partial_cnt, reach_cnt = 3583, 730, 67, 3859
        json_bytes, rep_bytes, rep_lines = 12899, 39935, 588

    # Verify every mapped declaration is actually declared in its claimed .lean submodule
    if LEAN_SRC_DIR.is_dir():
        mod_decls: dict[str, set[str]] = {}
        for _, mod, _ in EXPECTED_LEAN_MAP:
            if mod not in mod_decls:
                src = (LEAN_SRC_DIR / f"{mod}.lean").read_text(encoding="utf-8")
                mod_decls[mod] = set(
                    re.findall(
                        r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|inductive|structure|class)\s+([A-Za-z0-9_.']+)",
                        src,
                        re.M,
                    )
                )
        for _, mod, decls in EXPECTED_LEAN_MAP:
            for d in decls:
                if d not in mod_decls[mod]:
                    raise AssertionError(
                        f"Lean declaration {d!r} not found in {mod}.lean"
                    )

    for idx, (got, (mod, td, ni, cp, ct)) in enumerate(
        zip(m_rows[:-1], EXPECTED_MODULE_COUNTS, strict=True)
    ):
        exp = [
            f"\\texttt{{{mod}}}",
            f"${_fmt_tex_int(td)}$",
            f"${_fmt_tex_int(ni)}$",
            f"${_fmt_tex_int(cp)}$",
            f"${_fmt_tex_int(ct)}$",
        ]
        if got != exp:
            raise AssertionError(
                f"tab:lean-modules row {idx} mismatch: {got!r} != {exp!r}"
            )
    exp_total_row = ["Total"] + [f"${_fmt_tex_int(v)}$" for v in exp_totals]
    if m_rows[-1] != exp_total_row:
        raise AssertionError(
            f"tab:lean-modules total row mismatch: {m_rows[-1]!r} != {exp_total_row!r}"
        )

    tally_tokens = [
        "$12$ submodules ($13$",
        "$18{,}968$ lines total",
        "$15$ \\texttt{lake build} jobs",
        "$95$ entries of \\texttt{theorem\\_\\allowbreak map}",
        "$17$ entries of \\texttt{supporting\\_\\allowbreak invariants}",
        f"${_fmt_tex_int(exp_totals[0])}$ total package declarations (${_fmt_tex_int(tot_thm)}$ theorems)",
        f"${_fmt_tex_int(tot_p['[]'])}$ in \\texttt{{[]}}",
        f"${_fmt_tex_int(tot_p['[propext]'])}$ in \\texttt{{[propext]}}",
        f"${_fmt_tex_int(tot_p['[Quot.sound]'])}$ in \\texttt{{[Quot.sound]}}",
        f"${_fmt_tex_int(tot_p['[propext, Quot.sound]'])}$ in \\texttt{{[propext, Quot.sound]}}",
        f"${_fmt_tex_int(exp_totals[1])}$ non-internal declarations (${_fmt_tex_int(ni_thm)}$ theorems)",
        f"${_fmt_tex_int(ni_p['[]'])}$ in \\texttt{{[]}}",
        f"${_fmt_tex_int(ni_p['[propext]'])}$ in \\texttt{{[propext]}}",
        f"${_fmt_tex_int(ni_p['[Quot.sound]'])}$ in \\texttt{{[Quot.sound]}}",
        f"${_fmt_tex_int(ni_p['[propext, Quot.sound]'])}$ in \\texttt{{[propext, Quot.sound]}}",
        f"${_fmt_tex_int(exp_totals[2])}$ curated public declarations (${_fmt_tex_int(exp_totals[3])}$ theorems)",
        f"${_fmt_tex_int(cur_p['[]'])}$ in \\texttt{{[]}}",
        f"${_fmt_tex_int(cur_p['[propext]'])}$ in \\texttt{{[propext]}}",
        f"${_fmt_tex_int(cur_p['[Quot.sound]'])}$ in \\texttt{{[Quot.sound]}}",
        f"${_fmt_tex_int(cur_p['[propext, Quot.sound]'])}$ in \\texttt{{[propext, Quot.sound]}}",
        f"${ct_p['[]']}$, ${ct_p['[propext]']}$, ${ct_p['[Quot.sound]']}$, ${ct_p['[propext, Quot.sound]']}$",
        "$0$ forbidden axioms",
        "$95$ mapped entries have kernel kind \\texttt{theorem}",
        "$0$ \\texttt{unsafe}, $0$ \\texttt{opaque}, $0$ custom \\texttt{axiom}, $0$ \\texttt{extern}, $0$ \\texttt{implemented\\_\\allowbreak by}, and $0$ logically reachable \\texttt{partial}",
        f"${_fmt_tex_int(reach_cnt)}$ package declarations reachable",
        "getUsedConstantsAsSet",
        f"${partial_cnt}$ compiler-generated",
        "$0$ source-level \\texttt{partial}",
        "maxHeartbeats 400000",
        "rows\\_\\allowbreak small\\_\\allowbreak q\\_\\allowbreak obstruction",
        f"${_fmt_tex_int(json_bytes)}$ bytes",
        f"${_fmt_tex_int(rep_bytes)}$ bytes, ${rep_lines}$ lines",
    ]
    _assert_ordered_tokens(app_tex, "07_appendix_artifacts:lean-tally", tally_tokens)


EXPECTED_PY_ROWS: tuple[tuple[str, str, str], ...] = (
    (
        r"Hasse metric symmetry, triangle inequality, and subadditivity ($k = 1, \dots, 4$)",
        r"$276$ pairs, $2{,}528$ triples, $48{,}456$ subadditivity checks",
        r"$0$ failures",
    ),
    (
        r"Degenerate $b = 0$ identities ($k = 1, \dots, 4$, $n = 1, \dots, 4$)",
        r"$80$ term cases ($160$ evals)",
        r"$t(e^n) = e$ and $t(\bot^n) = \bot$ on all terms",
    ),
    (
        r"$\Gstar$ vs.\ $L_{\LR}$ savings and exactness ($28$ exhaustive cases, $h = 0$ and $h \ge 1$, $k \ge b$)",
        r"$120$ formula-grid cases, $57{,}140$ $R_k^n$ evals (plus $\bot^n$)",
        r"$0$ failures, disjoint support $(a_1, e, e)$ verified",
    ),
    (
        r"$b = 1$ exact guards and DP ($k \in \{1, 2, 3\}$, $0 \le h \le 4$, $1 \le c_1 \le 4$, $|R_k|^n \le 50{,}000$)",
        r"$51$ parameter triples, $154{,}791$ $R_k^n$ evals (plus $\bot^n$)",
        r"$0$ failures, DP confirms $(1) \mapsto 2$, $(1, 1) \mapsto 4$, $(1, 1, 1) \mapsto 6$, $(0, 1) \mapsto 6$, $(0, 0, 1) \mapsto 8$",
    ),
    (
        r"$39$-leaf $(0, 0, 1, 2, 3)$ and $41$-leaf $(0, 0, 1, -1, 2, 3)$ guards",
        r"$16{,}807$ ($R_3^5$), $59{,}049$ ($R_4^5$), $117{,}649$ ($R_3^6$) evals",
        r"$0$ failures (plus $\bot^n$)",
    ),
    (
        r"$\Gemb(b, q)$ symbolic firing and merged-pair checks ($3 \le q \le b \le 8$)",
        r"$197{,}328$ subset-by-$E$ checks, $42{,}000$ merged-pair checks",
        r"$0$ failures",
    ),
    (
        r"Strict $E$-families ($q = 3$, $h = 2, \dots, 6$ on $R_2^h$, and $q = 4$, $h = 12$)",
        r"$5^h$ each ($25$ to $15{,}625$), $50{,}005$ structured/seeded inputs ($5 + 50{,}000$)",
        r"$0$ failures ($s_E = 6, 8, 9, 11, 12, 24$)",
    ),
    (
        r"Exhaustive $h = 3$ conjunction-triple search on $R_2^3 \setminus \{e^3\}$",
        r"$63$ conjunctions, $53{,}289$ triples ($s_E \le 7$), $29{,}448$ ($s_E = 7$)",
        r"$0$ weak, $0$ strict (confirms Thm.~\ref{thm:E} at $q = h = 3$)",
    ),
    (
        r"Theorem~\ref{thm:B} $27$-leaf $(0^6, 1, 2)$ guard and $c = (2, 2)$ ($h = 6$) selector-pattern checks",
        r"$390{,}625$ $R_2^8$ words ($17$ states, $425$ AST evals), $10{,}625$ ($k = 2$) and $55{,}223$ ($k = 3$) checks",
        r"$0$ failures, histogram $374{,}992$ $\bot$, $8$ $\top$, $15{,}625$ $e$ (at $m = 2$, $h = 7, 8$ give $29, 31$ leaves)",
    ),
    (
        r"Theorem~\ref{thm:D} universal embedding $\Guniv(b, q)$",
        r"$21$ AST $(b, q)$ pairs, $167{,}368$ weak-(W) checks ($3 \le b \le 6$), $21{,}000$ merged-pair checks ($3 \le b \le 8$)",
        r"$0$ failures",
    ),
    (
        r"Corollary~\ref{cor:kq} all-negative $K_b$ ($h = \binom{b}{2}$, $b = 4, \dots, 8$) vs.\ historical $\Gemb$",
        r"$187{,}812$ two-atom checks (each skeleton)",
        r"$0$ failures on $\Guniv$. Historical $\Gemb$ has $180$ failures ($20, 55, 105$ at $b = 4, 5, 7$ and $0$ at $b = 6, 8$)",
    ),
    (
        r"Theorem~\ref{thm:E} weak families and all-negative $K_4$ on $R_4^6$",
        r"$45$ grid pairs, $34{,}105$ exhaustive $R_k^h$ evals (plus $10{,}095$ structured/seeded $R_3^h$ evals for $h \in \{8, 9\}$), $531{,}441$ ($9^6$) $R_4^6$ inputs",
        r"$0$ failures, $K_4$ non-fixed counts $[508{,}545, 22{,}464, 432, 0]$",
    ),
    (
        r"Theorems~\ref{thm:F} and~\ref{thm:G} (strict cost and rank-lifting witness)",
        r"$59{,}122$ enumerated families, $1{,}500$ threshold pairs, $9$ ($R_1^2$) and $25$ ($R_2^2$) words",
        r"$0$ failures, $8$ fresh-orbit failures on $R_2^2$",
    ),
    (
        r"Executed AST benchmark guards ($21$ rows of Table~\ref{tab:benchmarks}, $b \in \{2, \dots, 5\}$, $h \ge 2$)",
        r"$42{,}000$ spot evals ($21$ constructed ASTs)",
        r"$0$ failures, all leaf counts match Thm.~\ref{thm:A}",
    ),
    (
        r"Theorem~\ref{thm:T6}(i)--(ii) depth and DAG bounds",
        r"$14{,}746$ depth configs ($11{,}716$ for $b \ge 2$, $3{,}030$ for $b = 1$, $6$ Kraft ASTs), $10$ DAG signatures, $10{,}786$ input words per DAG variant ($21{,}572$ total)",
        r"$0$ failures, additive depth gap $\le 4$ on all configs",
    ),
    (
        r"Theorem~\ref{thm:T6}(iii) and Theorem~\ref{thm:H} constant extensions",
        r"$300$ $\bot/\top$ checks, $51$ $b = 1$ triples ($154{,}791$ safe-guard $R_k^n$ evals plus $15$ additional unsafe-unary evals), $3{,}068$ $b \ge 2$ $R_k^n$ evals",
        r"$0$ failures, $(1, 2)$ uses $14$ var / $16$ total leaves ($T_0$-safe), $3$ unsafe single-even $b = 1$ cases",
    ),
)


def _check_appendix_checks_table(app_tex: str) -> None:
    headers, rows = _extract_table_by_label(app_tex, "tab:py-checks")
    expected_headers = ["Check", "Executed count", "Outcome"]
    if headers != expected_headers:
        raise AssertionError(
            f"tab:py-checks header mismatch: {headers!r} != {expected_headers!r}"
        )
    if len(rows) != len(EXPECTED_PY_ROWS):
        raise AssertionError(
            f"tab:py-checks row count {len(rows)} != {len(EXPECTED_PY_ROWS)}"
        )
    for idx, (got, exp) in enumerate(zip(rows, EXPECTED_PY_ROWS, strict=True)):
        if tuple(got) != exp:
            raise AssertionError(
                f"tab:py-checks row {idx} mismatch: {tuple(got)!r} != {exp!r}"
            )

    if DATA_JSON.is_file():
        payload = json.loads(DATA_JSON.read_text(encoding="utf-8"))
        if payload.get("schema_version") != "2.0" or payload.get("status") != "PASS":
            raise AssertionError(f"{DATA_JSON.name} invalid schema or status")
        hm = payload["hasse_metric"]
        b0 = payload["b0_impossibility"]
        gs = payload["gamma_star_vs_r24"]
        b1 = payload["b1_exact_guards_and_dp"]
        ge = payload["gamma_emb_and_admissible_e"]
        tb = payload["theorem_b_b2_large_h"]
        td = payload["theorem_d_universal_embedding"]
        tefg = payload["theorems_e_f_g"]
        bt = payload["benchmarks_t6_and_theorem_h"]
        # Per-cell exact numeric assertions against JSON (no concatenated substring scans)
        cell_checks: list[tuple[int, int, str]] = [
            (0, 1, _fmt_tex_int(hm["pair_checks"])),
            (0, 1, _fmt_tex_int(hm["triple_checks"])),
            (0, 1, _fmt_tex_int(hm["subadditivity_checks"])),
            (0, 2, f"${hm['failures']}$ failures"),
            (1, 1, f"${b0['term_cases']}$ term cases (${b0['total_scalar_evaluations']}$ evals)"),
            (2, 0, f"${gs['exhaustive_cases']}$ exhaustive cases"),
            (2, 1, f"${gs['formula_grid_cases']}$ formula-grid cases"),
            (2, 1, _fmt_tex_int(gs["exhaustive_rn_evaluations"])),
            (2, 2, f"${gs['failures']}$ failures"),
            (3, 1, f"${b1['exhaustive_parameter_triples']}$ parameter triples"),
            (3, 1, _fmt_tex_int(b1["exhaustive_rn_evaluations"])),
            (4, 1, _fmt_tex_int(ge["guard_39_00123_r3_5_evals"])),
            (4, 1, _fmt_tex_int(ge["guard_39_00123_r4_5_evals"])),
            (4, 1, _fmt_tex_int(ge["guard_41_001m123_r3_6_evals"])),
            (5, 1, _fmt_tex_int(ge["symbolic_subset_x_e_checks"])),
            (5, 1, _fmt_tex_int(ge["merged_pair_checks"])),
            (5, 2, f"${ge['failures']}$ failures"),
            (6, 1, _fmt_tex_int(ge["admissible_e_q4_h12_checks"])),
            (7, 1, str(ge["h3_conjunction_triple_search"]["distinct_nonempty_conjunctions"])),
            (7, 1, _fmt_tex_int(ge["h3_conjunction_triple_search"]["triples_leaf_sum_le_7"])),
            (7, 1, _fmt_tex_int(ge["h3_conjunction_triple_search"]["triples_leaf_sum_eq_7"])),
            (8, 1, _fmt_tex_int(tb["r2_8_total_words"])),
            (8, 1, f"${tb['r2_6_distinct_e_states']}$ states"),
            (8, 1, f"${tb['r2_8_compressed_ast_evaluations']}$ AST evals"),
            (8, 1, _fmt_tex_int(tb["c22_selector_pattern_checks"]["k=2"])),
            (8, 1, _fmt_tex_int(tb["c22_selector_pattern_checks"]["k=3"])),
            (8, 2, _fmt_tex_int(tb["r2_8_output_histogram"]["bot"])),
            (8, 2, _fmt_tex_int(tb["r2_8_output_histogram"]["top"])),
            (8, 2, _fmt_tex_int(tb["r2_8_output_histogram"]["e"])),
            (9, 1, f"${td['ast_bq_pairs_verified']}$ AST"),
            (9, 1, _fmt_tex_int(td["symbolic_weak_w_checks_b3_to_6"])),
            (9, 1, _fmt_tex_int(td["merged_pair_checks_b3_to_8"])),
            (10, 1, _fmt_tex_int(td["kq_universal_embedding_corollary"]["total_two_atom_checks"])),
            (10, 2, f"${td['old_skeleton_comparison']['total_failures']}$ failures"),
            (11, 1, f"${tefg['theorem_e_grid_pairs']}$ grid pairs"),
            (11, 1, _fmt_tex_int(tefg["theorem_e_exhaustive_rk_evaluations"])),
            (11, 1, _fmt_tex_int(tefg["k4_r4_6_total_inputs"])),
            (12, 1, _fmt_tex_int(tefg["theorem_f_enumerated_families"])),
            (12, 1, _fmt_tex_int(tefg["theorem_f_threshold_pairs_checked"])),
            (12, 2, f"${tefg['theorem_g_union_witness']['r2_2_fresh_orbit_failures']}$ fresh-orbit"),
            (13, 0, f"${bt['executed_ast_benchmark_count']}$ rows"),
            (13, 1, _fmt_tex_int(bt["benchmark_spot_evaluations"])),
            (14, 1, _fmt_tex_int(payload["headline_counts"]["s02_depth_configs_verified"])),
            (14, 1, _fmt_tex_int(bt["s02_uniform_depth_plus_4"]["b_ge2_configs_verified"])),
            (14, 1, _fmt_tex_int(bt["s02_uniform_depth_plus_4"]["b1_configs_verified"])),
            (14, 1, _fmt_tex_int(bt["t6_dag_input_words_per_variant"])),
            (14, 1, _fmt_tex_int(bt["t6_dag_total_word_evaluations"])),
            (15, 1, f"${bt['t6_bot_top_absorption_checks']}$"),
            (15, 1, f"${bt['theorem_h_e_augmented']['b1_grid_triples_verified']}$"),
            (15, 1, _fmt_tex_int(bt["theorem_h_e_augmented"]["b1_safe_rn_evaluations"])),
            (15, 1, _fmt_tex_int(bt["theorem_h_e_augmented"]["b_ge2_rn_evaluations"])),
            (15, 2, f"${bt['theorem_h_e_augmented']['b_ge2_12_variable_leaves']}$ var"),
            (15, 2, f"${bt['theorem_h_e_augmented']['b_ge2_12_total_leaves']}$ total"),
            (15, 2, f"${bt['theorem_h_e_augmented']['b1_unsafe_single_even_cases']}$ unsafe"),
        ]
        for r_idx, c_idx, tok in cell_checks:
            if tok not in rows[r_idx][c_idx]:
                raise AssertionError(
                    f"tab:py-checks[{r_idx}][{c_idx}] missing JSON-derived token {tok!r}"
                )
        # Cross-check all 21 JSON executed_ast_benchmarks against _compute_exact & BENCHMARK_SPECS
        spec_keys = {(b, h, m, h + m) for _, b, h, m, _ in BENCHMARK_SPECS}
        exec_rows = bt["executed_ast_benchmarks"]
        if len(exec_rows) != 21:
            raise AssertionError(f"Expected 21 executed_ast_benchmarks, got {len(exec_rows)}")
        for br in exec_rows:
            n, l_r24, gs_v, lmin, _ = _compute_exact(br["b"], br["h"], br["m"], None)
            if (br["n"], br["r24_leaves"], br["gamma_star_leaves"], br["exact_min_leaves"], br["constructed_leaves"]) != (n, l_r24, gs_v, lmin, lmin):
                raise AssertionError(f"JSON executed benchmark mismatch: {br!r}")
            if (br["b"], br["h"], br["m"], br["n"]) not in spec_keys:
                raise AssertionError(f"JSON executed benchmark missing from Table benchmarks: {br!r}")


def _check_positional_claims(files: dict[str, str]) -> None:
    _assert_ordered_tokens(
        files["paper.tex"],
        "paper.tex",
        [
            r"\pdfinfoomitdate=1",
            r"\pdftrailerid{}",
            r"Won Chul Yang",
            r"\href{https://orcid.org/0009-0004-6447-2688}{0009-0004-6447-2688}",
            r"Companion Release 28 (v1.0.0)",
            r"December 17, 2026",
            r"2k + 3",
            r"2n + 12$ for $0 \le h \le 5$ and drops to $2n + 11$ for all $h \ge 6$",
            r"\Lstar(b, n) := 4b^2 + 2(n - b)",
            r"h_0(3) = 6$ and $h_0(b) = b + 2$ for $b \ge 4$",
            r"q(q - 1)",
            r"\lceil \log_2 \Lmin \rceil \le \Dmin \le \lceil \log_2 \Lmin \rceil + 4",
            r"\bibliographystyle{plainurl}",
            r"\bibliography{refs}",
        ],
    )
    _assert_ordered_tokens(
        files["sections/01_introduction.tex"],
        "01_introduction.tex",
        [
            r"L_{\LR}(g) = 4b^2 + 8m - 8b + \one_{h \ge 1}(4h + 2)",
            r"\Lmin(k, g) = 4n^2",
            r"6(m - b) + 2h + 2",
            r"6(m - b)",
            r"$(0^6, 1, 2)$ from $\Lstar = 28$ to $27$ leaves",
            r"h_0(3) = 6$ and $h_0(b) = b + 2$ for $b \ge 4$",
            r"h \ge q(q - 1)",
            r"2h + 3 + \one_{h \le 5}",
            r"2n + 29",
            r"\Dmin(k, g) \le \lceil \log_2 \Lmin(k, g) \rceil + 4",
        ],
    )
    _assert_ordered_tokens(
        files["sections/02_preliminaries.tex"],
        "02_preliminaries.tex",
        [
            r"2k + 3",
            r"2k + 1",
            r"$8$ raw variable leaves",
            r"d_H \colon M_k \times M_k \to \{0, 1, 2\}",
            r"4b^2 + 8m - 8b + \one_{h \ge 1}(4h + 2)",
            r"\lcnt(t) \ge 4b^2",
            r"\Lmin(k, g) = 4n^2",
        ],
    )
    _assert_ordered_tokens(
        files["sections/03_lower_bounds.tex"],
        "03_lower_bounds.tex",
        [
            r"d_{i,j}^+(t) \ge 2",
            r"d_{i,j}^-(t) \ge 2",
            r"(p \in \upE e \text{ or } q \in \upE e) \implies p \vee q \in \upE e",
            r"K_i(u \wedge v) = K_i(u) \cup K_i(v)",
            r"K_i(u \vee v) \subseteq K_i(u) \cap K_i(v)",
            r"if $s(x^{(-i)}) \notin \upE e$, then $2\kappa_i(s) + 2 \le B_i(s)$",
            r"4b^2 + 2(m - b) + B_B(t) - 2p(t)",
            r"B_B(t) \ge 2h + 4",
            r"\cA_B(t) + \cE_B(t) \ge 2h",
            r"B_B(t) = \cA_B(t) + 2\cE_B(t) \ge 2h + 3 + \one_{h \le 5}",
            r"B_B(t) = 15 = 2 \cdot 6 + 3",
            r"\lcnt(t) \ge 4b^2 + 2(m - b) + h + 1 = 4b^2 + 2(n - b) - (h - 1)",
            r"\lcnt_{\mathrm{tot}}(t) \ge 4b^2 + 2(m - b) + \begin{cases}",
            r"h + 1 & \text{if } h < b",
            r"h + 2 & \text{if } h \ge b",
            r"\Lmin(k, g) \ge 36 + 2(m - 3) + 5 = 2n + 29",
        ],
    )
    _assert_ordered_tokens(
        files["sections/04_constructions_and_exact.tex"],
        "04_constructions_and_exact.tex",
        [
            r"2h + 4 = 2n + 2",
            r"2h + 2c_1 + 4 = 2n + 4",
            r"\lcnt(\Gstar) = 4b^2 + 2(n - b)",
            r"\Lmin(k, g) = 2n + 12",
            r"\Lmin(k, g) \ge 2n + 11",
            r"\Lmin(k, g) \ge 2n + 27",
            r"\lcnt\bigl(\Gemb(b, q)\bigr) = 4b^2 + 2(m - b) + s_E - q",
            r"s_E = 6",
            r"s_E = 8",
            r"s_E = 9",
            r"s_E = 11",
            r"h \ge q(q - 1)",
            r"s_E = 2h",
            r"(5 + 5 + 5) + (4 + 4 + 4) + 12 = 39",
            r"L_{\LR} = 54",
            r"\lcnt(\Gstar) = 42",
            r"$41$ leaves",
            r"L_{\LR} = 62",
            r"\lcnt(\Gstar) = 48",
            r"36 + 0 + 12 - 3 = 45",
            r"L_{\LR} = 114",
            r"\lcnt(\Gstar) = 88",
            r"64 + 0 + 24 - 4 = 84",
            r"For $b \ge 3$ and $h = 2$, $\Lmin(k, g) = 4b^2 + 2(n - b) - 1$",
            r"For $b = 3$ and $h \in \{4, 5\}$, $\Lmin(k, g) = 4b^2 + 2(n - b) - 2 = 2n + 28$",
            r"For $b \ge 3$ and $h \ge b(b - 1)$, $\Lmin(k, g) = 4b^2 + 2n - 3b = 4b^2 + 2(n - b) - b$",
        ],
    )
    # Bind complete normalized environments & hypotheses in 04b (CP04)
    t4b = files["sections/04b_complete_classification.tex"]
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "definition", "def:weak-E"),
        "04b:def:weak-E",
        [
            r"Fix integers $q \ge 3$ and $h \ge 1$",
            r"for every $k \ge 1$ and every $z \in R_k^n$",
            r"if $z|_B \ne e^h$, then $\bigl|\{r \in \{0, \dots, q - 1\} : E_r(z) = \bot\}\bigr| \ge 2$.",
        ],
    )
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "theorem", "thm:B"),
        "04b:thm:B",
        [
            r"For every $k \ge 2$, every $h \ge 6$, and every cell $g \in \Cell(k, n)$ with $b = 2$",
            r"\Lmin(k, g) = 2n + 11.",
        ],
    )
    if (
        _extract_env_by_label(t4b, "equation", "eq:Cpr-def")
        != r"\begin{equation}\label{eq:Cpr-def} C_{p,r} := u_{p+1} \vee \bigl(Pu_{r+1} \wedge (u_p \vee u_r)\bigr), \end{equation}"
    ):
        raise AssertionError("04b:eq:Cpr-def mismatch")
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "theorem", "thm:D"),
        "04b:thm:D",
        [
            r"For every $k \ge b \ge 3$, every $q$ with $3 \le q \le b$",
            r"\lcnt\bigl(\Guniv(b, q)\bigr) = 4b^2 + 2(m - b) + s_E - q.",
        ],
    )
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "corollary", "cor:kq"),
        "04b:cor:kq",
        [
            r"For $q \ge 4$ and $h \ge \binom{q}{2}$",
            r"omitting the empty outer index group when $r = 0$ or $r = q - 1$",
            r"4b^2 + 2(n - b) - q$ leaves for every $b \ge q$.",
        ],
    )
    if (
        _extract_env_by_label(t4b, "equation", "eq:eta-def")
        != r"\begin{equation}\label{eq:eta-def} \eta(b, h) := \begin{cases} 0 & \text{if } h = 0, \\ h - 1 & \text{if } 1 \le h < b, \\ h - 2 & \text{if } b \le h \le b + 1, \\ 2 & \text{if } (b, h) = (3, 5), \\ b & \text{otherwise.} \end{cases} \end{equation}"
    ):
        raise AssertionError("04b:eq:eta-def mismatch")
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "theorem", "thm:E"),
        "04b:thm:E",
        [
            r"For all integers $q \ge 3$ and $h \ge 1$",
            r"s_{\mathrm{weak}}(q, h) = 2h + q - \eta(q, h).",
        ],
    )
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "theorem", "thm:A"),
        "04b:thm:A",
        [
            r"For every $k \ge b \ge 1$, every $h \ge 0$",
            r"For $b = 1$, $\Lmin(k, g) = 2n$ if $h = 0$, $\Lmin(k, g) = 2n + 2$ if $h \ge 1$ and $c_1 = 1$, and $\Lmin(k, g) = 2n + 4$ if $h \ge 1$ and $c_1 \ge 2$.",
            r"For $b = 2$, $\Lmin(k, g) = 2n + 12$ if $0 \le h \le 5$, and $\Lmin(k, g) = 2n + 11$ if $h \ge 6$.",
            r"For $b \ge 3$, $\Lmin(k, g) = \Lstar(b, n) - \eta(b, h)$, with $\Lstar(b, n) = 4b^2 + 2(n - b)$ and $\eta(b, h)$ given by~\eqref{eq:eta-def}.",
            r"h_0(3) = 6, \qquad h_0(b) = b + 2 \quad (b \ge 4).",
        ],
    )
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "theorem", "thm:F"),
        "04b:thm:F",
        [
            r"For all integers $q \ge 3$ and $h \ge 1$",
            r"2q - 1 & \text{if } h = 1, \\[4pt]",
            r"\max\!\Bigl(2q,\; 2h + \max\bigl(0,\, q - \lfloor h / (q - 1) \rfloor\bigr)\Bigr) & \text{if } h \ge 2.",
            r"s_{\mathrm{strict}}(q, h) = 2h$ if and only if $h \ge q(q - 1)$.",
        ],
    )
    _assert_ordered_tokens(
        _extract_env_by_label(t4b, "theorem", "thm:G"),
        "04b:thm:G",
        [
            r"For every $k \ge b \ge 1$ and every cell $g \in \Cell(b, n)$",
            r"\Lmin(k, g_k) = \Lmin(b, g)$.",
            r"whenever $n \ge b + 1$ and $g \in \Cell(b, n)$",
            r"For every $b \ge 1$, there is no lattice homomorphism $\rho \colon M_{b+1} \to M_b$ fixing $M_b$ pointwise.",
        ],
    )
    _assert_ordered_tokens(
        t4b,
        "04b_complete_classification.tex",
        [
            r"$27$-leaf exact guard",
            r"Writing $r$ ($1 \le r \le b$) for the number of occupied orbit blocks",
        ],
    )
    t05 = files["sections/05_secondary_and_constants.tex"]
    if (
        _extract_env_by_label(t05, "equation", "eq:depth-uniform")
        != r"\begin{equation}\label{eq:depth-uniform} \bigl\lceil \log_2 \Lmin(k, g) \bigr\rceil \le \Dmin(k, g) \le \bigl\lceil \log_2 \Lmin(k, g) \bigr\rceil + 4. \end{equation}"
    ):
        raise AssertionError("05:eq:depth-uniform mismatch")
    _assert_ordered_tokens(
        _extract_env_by_label(t05, "remark", "rem:e-separate"),
        "05:rem:e-separate",
        [
            r"g = (0^6, 1, 2)$ ($b = 2$, $h = 6$, $m = 2$, $n = 8$)",
            r"$(26, 28)$ leaves",
            r"$(27, 27)$ leaves",
            r"26 \ge 16 + s_{\mathrm{var}}(t') + q - 2p \ge 16 + 12 - 2 = 26",
            r"q = p = 2",
            r"\ell_1, \ell_2 \ge 7",
            r"16 + (\ell_1 - 1) + (\ell_2 - 1) \ge 28 > 27$.",
        ],
    )
    _assert_ordered_tokens(
        t05,
        "05_secondary_and_constants.tex",
        [
            r"For $b = 1$, $h \ge 1$, and $c_1 = 1$, $\Dmin(k, g) \le \lceil \log_2(h + 1) \rceil + 2$.",
            r"\SDAG(k, g) \ge \max(n - 1, b^2).",
            r"\SDAG(k, g) \le 3b^2 + n - 1,",
            r"\SDAGp(k, g) \le 4b^2 + n + m - 2b - 1.",
            r"4b^2 + 2n - 3b$ variable leaves and $4b^2 + 2(n - b)$ total leaves",
            r"4b(15b - 11) + 24m > 0$.",
            r"$14$ variable leaves and $16$ total leaves",
            r"$1$ variable leaf and $2$ total leaves",
            r"requires at least $2$ variable leaves.",
            r"\Levar(k, g) = 1$ at $b = 1$, $h = 0$, $c_1 = 1$, where requiring $T_0$-safety raises the variable-leaf minimum to $2$.",
            r"attained separately and in general by two distinct guards",
        ],
    )
    _assert_ordered_tokens(
        files["sections/06_open_problems.tex"],
        "06_open_problems.tex",
        [
            r"\max(n - 1, b^2) \le \SDAG(k, g) \le 3b^2 + n - 1",
            r"\SDAGp(k, g) \le 4b^2 + n + m - 2b - 1",
            r"\lceil \log_2 \Lmin(k, g) \rceil \le \Dmin(k, g) \le \lceil \log_2 \Lmin(k, g) \rceil + 4",
            r"C_{\mathrm{depth}} \in \{0, 1, 2, 3, 4\}",
        ],
    )
    _assert_ordered_tokens(
        files["sections/07_appendix_artifacts.tex"],
        "07_appendix_artifacts.tex",
        [
            r"Companion Release~28",
            r"10.5281/zenodo.25265560",
            r"f123239b70b16e7fe787a9c43700fc0878fa52d5",
            r"v4.35.0",
            r"eb6cafb7290e8bd5f2937522d8d804f58f02bafc",
            r"CyclicGuard.lean",
            r"Equivariance.lean",
            r"x86\_64-w64-windows-gnu",
            r"kraftIter",
            r"Of the $28$ formula-derived signatures in Table~\ref{tab:benchmarks}, the $21$ signatures with $b \ge 2$ and $h \ge 2$ correspond one-to-one with the executed AST benchmark entries",
            r"remaining $7$ signatures",
            r"SOURCE\_DATE\_EPOCH=1797465600",
        ],
    )
    if "data_manifest_sha256" in files["sections/07_appendix_artifacts.tex"] or r"data\_\allowbreak manifest" in files["sections/07_appendix_artifacts.tex"]:
        raise AssertionError("Obsolete data_manifest_sha256 reference found in Appendix A")

    # Check Release 20 archived v1.0.0 title (F04)
    if (
        "Direct {All-Strata} Normal Form, Exact Counting, and the Odd Flat Carrier Assembly Theorem"
        not in files["refs.bib"]
    ):
        raise AssertionError("refs.bib missing archived v1.0.0 title for Yang2026R20")

    # Algebraic cross-checks of example arithmetic
    assert (5 + 5 + 5) + (4 + 4 + 4) + 12 == 39
    assert 39 + 2 == 41
    assert 36 + 0 + 12 - 3 == 45
    assert 64 + 0 + 24 - 4 == 84
    assert 2 * 8 + 11 == 27
    assert 4 * 25 + 2 * 4 - 3 == 105
    assert 4 * 25 + 2 * 7 - 5 == 109
    assert 4 * 4 + 2 * 2 - 3 * 2 == 14

    # Reject superseded R-#21 v1.0.0 DOI and pending placeholder tokens across all files
    for rel, txt in files.items():
        if SUPERSEDED_R21_V100 in txt:
            raise AssertionError(f"Forbidden superseded R-#21 v1.0.0 DOI in {rel}")
        if PENDING_TOKEN in txt:
            raise AssertionError(f"Forbidden pending DOI placeholder in {rel}")


def verify_all() -> None:
    files = {rel: _read_text(rel) for rel in MANUSCRIPT_FILES}
    _check_overview_table(files["sections/01_introduction.tex"])
    _check_benchmark_table(files["sections/04b_complete_classification.tex"])
    _check_e_exact_table(files["sections/05_secondary_and_constants.tex"])
    _check_lean_tables(files["sections/07_appendix_artifacts.tex"])
    _check_appendix_checks_table(files["sections/07_appendix_artifacts.tex"])
    _check_positional_claims(files)


def run_mutation_tests() -> int:
    """Apply in-memory mutations via monkeypatched _read_text and confirm each fails."""
    global _read_text
    originals = {
        rel: (PAPER_DIR / rel).read_text(encoding="utf-8") for rel in MANUSCRIPT_FILES
    }

    mutations: list[tuple[str, str, str, str]] = [
        # --- Overview table ---
        (
            "overview_header_swap",
            "sections/01_introduction.tex",
            r"Exact $\Lmin(k, g)$ & Reference",
            r"Reference & Exact $\Lmin(k, g)$",
        ),
        (
            "overview_cell_perturb",
            "sections/01_introduction.tex",
            r"$b = 2,\; h \ge 6$ & $8m + 4h + 2$ & $2n + 12$ & $2n + 11$",
            r"$b = 2,\; h \ge 6$ & $8m + 4h + 2$ & $2n + 12$ & $2n + 12$",
        ),
        (
            "overview_row_swap",
            "sections/01_introduction.tex",
            (
                r"$b = 2,\; 1 \le h \le 5$ & $8m + 4h + 2$ & $2n + 12$ & $2n + 12$ & Thm.~\ref{thm:T3} \\"
                + "\n"
                + r"$b = 2,\; h \ge 6$ & $8m + 4h + 2$ & $2n + 12$ & $2n + 11$ & Thm.~\ref{thm:B} \\"
            ),
            (
                r"$b = 2,\; h \ge 6$ & $8m + 4h + 2$ & $2n + 12$ & $2n + 11$ & Thm.~\ref{thm:B} \\"
                + "\n"
                + r"$b = 2,\; 1 \le h \le 5$ & $8m + 4h + 2$ & $2n + 12$ & $2n + 12$ & Thm.~\ref{thm:T3} \\"
            ),
        ),
        # --- Benchmark table ---
        (
            "bench_header_swap",
            "sections/04b_complete_classification.tex",
            r"Exact $\Lmin$ & Saving vs.\ $\Gstar$",
            r"Saving vs.\ $\Gstar$ & Exact $\Lmin$",
        ),
        (
            "bench_b2_h6_perturb",
            "sections/04b_complete_classification.tex",
            r"$(0^6, 1, 2)$ & $2$ & $6$ & $2$ & $8$ & $42$ & $28$ & $27$ & $1$",
            r"$(0^6, 1, 2)$ & $2$ & $6$ & $2$ & $8$ & $42$ & $28$ & $28$ & $0$",
        ),
        (
            "bench_b5_105_to_85",
            "sections/04b_complete_classification.tex",
            r"$(0^4, 1, 2, 3, 4, 5)$ & $5$ & $4$ & $5$ & $9$ & $118$ & $108$ & $105$ & $3$",
            r"$(0^4, 1, 2, 3, 4, 5)$ & $5$ & $4$ & $5$ & $9$ & $118$ & $108$ & $85$ & $3$",
        ),
        (
            "bench_row_swap",
            "sections/04b_complete_classification.tex",
            (
                r"$(0^4, 1, 2, 3)$ & $3$ & $4$ & $3$ & $7$ & $54$ & $44$ & $42$ & $2$ \\"
                + "\n"
                + r"$(0^5, 1, 2, 3)$ & $3$ & $5$ & $3$ & $8$ & $58$ & $46$ & $44$ & $2$ \\"
            ),
            (
                r"$(0^5, 1, 2, 3)$ & $3$ & $5$ & $3$ & $8$ & $58$ & $46$ & $44$ & $2$ \\"
                + "\n"
                + r"$(0^4, 1, 2, 3)$ & $3$ & $4$ & $3$ & $7$ & $54$ & $44$ & $42$ & $2$ \\"
            ),
        ),
        # --- Theorem H table ---
        (
            "e_exact_cell_swap",
            "sections/05_secondary_and_constants.tex",
            r"$b = 1,\; h \ge 1,\; c_1 = 1$ & $2n$ & $2n + 2$",
            r"$b = 1,\; h \ge 1,\; c_1 = 1$ & $2n + 2$ & $2n$",
        ),
        # --- F08 regression suite (all 9 documented mutations) ---
        (
            "f08_hasse_module_carrier_to_guards",
            "sections/07_appendix_artifacts.tex",
            r"Lemma~\ref{lem:hasse} & \texttt{Carrier}",
            r"Lemma~\ref{lem:hasse} & \texttt{Guards}",
        ),
        (
            "f08_swap_l1_l0_rows",
            "sections/07_appendix_artifacts.tex",
            (
                r"Lemma~\ref{lem:L1} & \texttt{ClassBudget} & \texttt{ClassInv}, \texttt{class\_\allowbreak budget\_\allowbreak inv}, \texttt{class\_\allowbreak budget\_\allowbreak Bi} \\"
                + "\n"
                + r"Cor.~\ref{cor:L1p} & \texttt{ClassBudget} & \texttt{b1\_\allowbreak bInt\_\allowbreak ge\_\allowbreak two\_\allowbreak c}, \texttt{bCls\_\allowbreak ge\_\allowbreak bounds}, \texttt{leafCount\_\allowbreak ge\_\allowbreak reduced}, \texttt{leafCount\_\allowbreak ge\_\allowbreak reduced\_\allowbreak pruned} \\"
                + "\n"
                + r"Lemma~\ref{lem:L0} & \texttt{NeutralBudget} & \texttt{pureData}, \texttt{countNe\_\allowbreak le\_\allowbreak pureW}, \texttt{pure\_\allowbreak e\_\allowbreak term} \\"
            ),
            (
                r"Lemma~\ref{lem:L0} & \texttt{NeutralBudget} & \texttt{pureData}, \texttt{countNe\_\allowbreak le\_\allowbreak pureW}, \texttt{pure\_\allowbreak e\_\allowbreak term} \\"
                + "\n"
                + r"Cor.~\ref{cor:L1p} & \texttt{ClassBudget} & \texttt{b1\_\allowbreak bInt\_\allowbreak ge\_\allowbreak two\_\allowbreak c}, \texttt{bCls\_\allowbreak ge\_\allowbreak bounds}, \texttt{leafCount\_\allowbreak ge\_\allowbreak reduced}, \texttt{leafCount\_\allowbreak ge\_\allowbreak reduced\_\allowbreak pruned} \\"
                + "\n"
                + r"Lemma~\ref{lem:L1} & \texttt{ClassBudget} & \texttt{ClassInv}, \texttt{class\_\allowbreak budget\_\allowbreak inv}, \texttt{class\_\allowbreak budget\_\allowbreak Bi} \\"
            ),
        ),
        (
            "f08_symbolic_outcome_0_to_9",
            "sections/07_appendix_artifacts.tex",
            r"$197{,}328$ subset-by-$E$ checks, $42{,}000$ merged-pair checks & $0$ failures",
            r"$197{,}328$ subset-by-$E$ checks, $42{,}000$ merged-pair checks & $9$ failures",
        ),
        (
            "f08_e_aug_3068_to_1250",
            "sections/07_appendix_artifacts.tex",
            "3{,}068",
            "1{,}250",
        ),
        (
            "f08_hasse_pairs_276_to_275",
            "sections/07_appendix_artifacts.tex",
            "$276$ pairs",
            "$275$ pairs",
        ),
        (
            "f08_gamma_star_57140_to_157140",
            "sections/07_appendix_artifacts.tex",
            "57{,}140",
            "157{,}140",
        ),
        (
            "f08_t5_h2_saving_1_to_2",
            "sections/04_constructions_and_exact.tex",
            r"For $b \ge 3$ and $h = 2$, $\Lmin(k, g) = 4b^2 + 2(n - b) - 1$",
            r"For $b \ge 3$ and $h = 2$, $\Lmin(k, g) = 4b^2 + 2(n - b) - 2$",
        ),
        (
            "f08_reverse_l1_strengthened_ineq",
            "sections/03_lower_bounds.tex",
            r"$2\kappa_i(s) + 2 \le B_i(s)$",
            r"$2\kappa_i(s) + 2 \ge B_i(s)$",
        ),
        (
            "f08_reduce_mixed_singleton_depth",
            "sections/05_secondary_and_constants.tex",
            r"$\Dmin(k, g) \le \lceil \log_2(h + 1) \rceil + 2$",
            r"$\Dmin(k, g) \le \lceil \log_2(h + 1) \rceil + 1$",
        ),
        # --- Theorem displays & Round-2 formulas ---
        (
            "thm_b_2n11_to_2n12",
            "sections/04b_complete_classification.tex",
            r"\Lmin(k, g) = 2n + 11",
            r"\Lmin(k, g) = 2n + 12",
        ),
        (
            "thm_a_h0_b2_to_b3",
            "sections/04b_complete_classification.tex",
            r"h_0(b) = b + 2 \quad (b \ge 4)",
            r"h_0(b) = b + 3 \quad (b \ge 4)",
        ),
        (
            "thm_f_threshold_perturb",
            "sections/04b_complete_classification.tex",
            r"s_{\mathrm{strict}}(q, h) = 2h$ if and only if $h \ge q(q - 1)",
            r"s_{\mathrm{strict}}(q, h) = 2h$ if and only if $h \ge q(q - 2)",
        ),
        (
            "c5_b3_h3_perturb",
            "sections/03_lower_bounds.tex",
            r"\Lmin(k, g) \ge 36 + 2(m - 3) + 5 = 2n + 29",
            r"\Lmin(k, g) \ge 36 + 2(m - 3) + 4 = 2n + 28",
        ),
        (
            "s02_depth_plus4_to_plus3",
            "sections/05_secondary_and_constants.tex",
            r"\bigl\lceil \log_2 \Lmin(k, g) \bigr\rceil + 4",
            r"\bigl\lceil \log_2 \Lmin(k, g) \bigr\rceil + 3",
        ),
        (
            "ineq_flip_L4",
            "sections/03_lower_bounds.tex",
            r"B_B(t) = \cA_B(t) + 2\cE_B(t) \ge 2h + 3 + \one_{h \le 5}",
            r"B_B(t) = \cA_B(t) + 2\cE_B(t) \le 2h + 3 + \one_{h \le 5}",
        ),
        (
            "l1_join_iff_regression",
            "sections/03_lower_bounds.tex",
            r"K_i(u \vee v) \subseteq K_i(u) \cap K_i(v)",
            r"K_i(u \vee v) = K_i(u) \cap K_i(v)",
        ),
        (
            "bench_param_perturb",
            "sections/04_constructions_and_exact.tex",
            r"(5 + 5 + 5) + (4 + 4 + 4) + 12 = 39",
            r"(5 + 5 + 5) + (4 + 4 + 4) + 12 = 38",
        ),
        (
            "dag_formula_perturb",
            "sections/05_secondary_and_constants.tex",
            r"\SDAG(k, g) \le 3b^2 + n - 1",
            r"\SDAG(k, g) \le 3b^2 + n + 1",
        ),
        (
            "open_depth_set_perturb",
            "sections/06_open_problems.tex",
            r"C_{\mathrm{depth}} \in \{0, 1, 2, 3, 4\}",
            r"C_{\mathrm{depth}} \in \{0, 1, 2, 3\}",
        ),
        # --- Lean tables & tallies ---
        (
            "lean_map_header_swap",
            "sections/07_appendix_artifacts.tex",
            "Submodule & Lean~4 declarations",
            "Lean~4 declarations & Submodule",
        ),
        (
            "lean_decl_order_swap",
            "sections/07_appendix_artifacts.tex",
            r"\texttt{theorem\_\allowbreak H\_\allowbreak e\_\allowbreak exact\_\allowbreak b\_\allowbreak ge2}, \texttt{theorem\_\allowbreak H\_\allowbreak e\_\allowbreak exact\_\allowbreak b1}",
            r"\texttt{theorem\_\allowbreak H\_\allowbreak e\_\allowbreak exact\_\allowbreak b1}, \texttt{theorem\_\allowbreak H\_\allowbreak e\_\allowbreak exact\_\allowbreak b\_\allowbreak ge2}",
        ),
        (
            "lean_decl_perturb",
            "sections/07_appendix_artifacts.tex",
            r"signed\_\allowbreak multigraph\_\allowbreak component\_\allowbreak bound",
            r"signed\_\allowbreak multigraph\_\allowbreak component\_\allowbreak bounx",
        ),
        (
            "lean_mod_count_perturb",
            "sections/07_appendix_artifacts.tex",
            r"\texttt{CompleteClassification} & $1{,}184$ & $220$ & $111$ & $62$",
            r"\texttt{CompleteClassification} & $1{,}183$ & $220$ & $111$ & $62$",
        ),
        (
            "lean_mod_row_swap",
            "sections/07_appendix_artifacts.tex",
            (
                r"\texttt{ClassBudget} & $178$ & $18$ & $12$ & $8$ \\"
                + "\n"
                + r"\texttt{NeutralBudget} & $789$ & $60$ & $23$ & $9$ \\"
            ),
            (
                r"\texttt{NeutralBudget} & $789$ & $60$ & $23$ & $9$ \\"
                + "\n"
                + r"\texttt{ClassBudget} & $178$ & $18$ & $12$ & $8$ \\"
            ),
        ),
        (
            "lean_total_pop_perturb",
            "sections/07_appendix_artifacts.tex",
            "$4{,}841$ total package declarations",
            "$4{,}840$ total package declarations",
        ),
        (
            "lean_non_internal_pop_perturb",
            "sections/07_appendix_artifacts.tex",
            "$1{,}346$ non-internal declarations",
            "$1{,}345$ non-internal declarations",
        ),
        (
            "lean_curated_pop_perturb",
            "sections/07_appendix_artifacts.tex",
            "$821$ curated public declarations",
            "$820$ curated public declarations",
        ),
        (
            "cl01_reachable_count_perturb",
            "sections/07_appendix_artifacts.tex",
            "$3{,}859$ package declarations reachable",
            "$1{,}061$ package declarations reachable",
        ),
        (
            "cl02_kq_family_perturb",
            "sections/07_appendix_artifacts.tex",
            r"kqFamily\_\allowbreak weak\_\allowbreak admissible",
            r"kqFamily\_\allowbreak weak\_\allowbreak admissiblx",
        ),
        (
            "lean_maxheartbeats_perturb",
            "sections/07_appendix_artifacts.tex",
            "maxHeartbeats 400000",
            "maxHeartbeats 200000",
        ),
        # --- Appendix verification table ---
        (
            "appendix_header_swap",
            "sections/07_appendix_artifacts.tex",
            "Executed count & Outcome",
            "Outcome & Executed count",
        ),
        (
            "appendix_count_perturb",
            "sections/07_appendix_artifacts.tex",
            "197{,}328",
            "197{,}329",
        ),
        (
            "appendix_b0_evals_perturb",
            "sections/07_appendix_artifacts.tex",
            "$80$ term cases ($160$ evals)",
            "$80$ term cases ($80$ evals)",
        ),
        # --- CP04 regression suite (all 11 documented mutations + CP01/CP12) ---
        (
            "cp04_weak_w_1_bottom",
            "sections/04b_complete_classification.tex",
            r"E_r(z) = \bot\}\bigr| \ge 2$.",
            r"E_r(z) = \bot\}\bigr| \ge 1$.",
        ),
        (
            "cp04_thm_b_h_ge_5",
            "sections/04b_complete_classification.tex",
            r"For every $k \ge 2$, every $h \ge 6$,",
            r"For every $k \ge 2$, every $h \ge 5$,",
        ),
        (
            "cp04_thm_b_2n_110",
            "sections/04b_complete_classification.tex",
            r"\Lmin(k, g) = 2n + 11.",
            r"\Lmin(k, g) = 2n + 110.",
        ),
        (
            "cp04_cpr_index_r_plus_2",
            "sections/04b_complete_classification.tex",
            r"C_{p,r} := u_{p+1} \vee \bigl(Pu_{r+1} \wedge (u_p \vee u_r)\bigr),",
            r"C_{p,r} := u_{p+1} \vee \bigl(Pu_{r+2} \wedge (u_p \vee u_r)\bigr),",
        ),
        (
            "cp04_kq_q_ge_3",
            "sections/04b_complete_classification.tex",
            r"For $q \ge 4$ and $h \ge \binom{q}{2}$, assign",
            r"For $q \ge 3$ and $h \ge \binom{q}{2}$, assign",
        ),
        (
            "cp04_eta_branch_1",
            "sections/04b_complete_classification.tex",
            r"h - 1 & \text{if } 1 \le h < b,",
            r"h - 2 & \text{if } 1 \le h < b,",
        ),
        (
            "cp04_eta_branch_2",
            "sections/04b_complete_classification.tex",
            r"h - 2 & \text{if } b \le h \le b + 1,",
            r"h - 3 & \text{if } b \le h \le b + 1,",
        ),
        (
            "cp04_eta_exceptional_pair",
            "sections/04b_complete_classification.tex",
            r"2 & \text{if } (b, h) = (3, 5),",
            r"2 & \text{if } (b, h) = (3, 6),",
        ),
        (
            "cp04_thm_a_2n_11_to_12",
            "sections/04b_complete_classification.tex",
            r"and $\Lmin(k, g) = 2n + 11$ if $h \ge 6$.",
            r"and $\Lmin(k, g) = 2n + 12$ if $h \ge 6$.",
        ),
        (
            "cp04_thm_a_minus_to_plus_eta",
            "sections/04b_complete_classification.tex",
            r"\Lmin(k, g) = \Lstar(b, n) - \eta(b, h)$,",
            r"\Lmin(k, g) = \Lstar(b, n) + \eta(b, h)$,",
        ),
        (
            "cp04_thm_f_h_ge_3",
            "sections/04b_complete_classification.tex",
            r"& \text{if } h \ge 2.",
            r"& \text{if } h \ge 3.",
        ),
        (
            "cp04_depth_plus_40",
            "sections/05_secondary_and_constants.tex",
            r"\bigl\lceil \log_2 \Lmin(k, g) \bigr\rceil + 4.",
            r"\bigl\lceil \log_2 \Lmin(k, g) \bigr\rceil + 40.",
        ),
        (
            "cp04_table4_cont_header_swap",
            "sections/07_appendix_artifacts.tex",
            "\\multicolumn{3}{@{}l}{\\footnotesize\\emph{Table~\\ref{tab:lean-map} (continued)}} \\\\\n\\toprule\nManuscript result & Submodule & Lean~4 declarations \\\\",
            "\\multicolumn{3}{@{}l}{\\footnotesize\\emph{Table~\\ref{tab:lean-map} (continued)}} \\\\\n\\toprule\nSubmodule & Manuscript result & Lean~4 declarations \\\\",
        ),
        (
            "cp04_app_a2_exec_bench_21_to_20",
            "sections/07_appendix_artifacts.tex",
            r"the $21$ signatures with $b \ge 2$ and $h \ge 2$",
            r"the $20$ signatures with $b \ge 2$ and $h \ge 2$",
        ),
        (
            "cp01_e_exact_yes_both",
            "sections/05_secondary_and_constants.tex",
            "Yes (separate)",
            "Yes (both)",
        ),
        (
            "cp12_obsolete_manifest_inject",
            "sections/07_appendix_artifacts.tex",
            "during final release staging.",
            "during final release staging (omitted from data_manifest_sha256.json).",
        ),
        # --- Metadata, identifiers, bib ---
        (
            "r20_title_f04_regression",
            "refs.bib",
            "Direct {All-Strata} Normal Form",
            "Direct {All-Strata} Canonical Form",
        ),
        (
            "release_label_perturb",
            "paper.tex",
            "Companion Release 28 (v1.0.0)",
            "Companion Release " + "99 (v1.0.0)",
        ),
        (
            "orcid_perturb",
            "paper.tex",
            "0009-0004-6447-2688",
            "0009-0004-6447-2689",
        ),
        (
            "orcid_label_perturb",
            "paper.tex",
            "}{0009-0004-6447-2688}",
            "}{0009-0004-6447-2689}",
        ),
        (
            "doi_perturb",
            "sections/07_appendix_artifacts.tex",
            "10.5281/zenodo.25265560",
            "10.5281/zenodo.25265561",
        ),
        (
            "superseded_doi_inject",
            "refs.bib",
            "10.5281/zenodo.25265560",
            "10.5281/zenodo." + SUPERSEDED_R21_V100,
        ),
    ]

    orig_reader = _read_text
    try:
        for name, rel, old, new in mutations:
            src = originals[rel]
            if old not in src:
                raise RuntimeError(f"Mutation {name!r} target not found in {rel}")
            mutated = src.replace(old, new, 1)

            def _fake_reader(p: str, _rel: str = rel, _mut: str = mutated) -> str:
                return _mut if p == _rel else originals[p]

            _read_text = _fake_reader
            try:
                verify_all()
            except AssertionError:
                continue
            raise RuntimeError(f"Mutation {name!r} was NOT caught by verify_all()")
    finally:
        _read_text = orig_reader
    return len(mutations)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Verify positional numbers, tables, and formulas in the Wave H manuscript."
    )
    ap.add_argument(
        "--mutation-test",
        action="store_true",
        help="Run in-memory mutation suite confirming every check fails closed.",
    )
    args = ap.parse_args(argv)
    verify_all()
    if args.mutation_test:
        n_mut = run_mutation_tests()
        print(
            f"verify_paper_numbers: PASS ({len(BENCHMARK_SPECS)} benchmark rows, "
            f"13 overview rows, 5 e-exact rows, {len(EXPECTED_LEAN_MAP)} Lean map rows "
            f"(95 theorem_map + 17 supporting_invariants), {len(EXPECTED_MODULE_COUNTS)} "
            f"module rows, {len(EXPECTED_PY_ROWS)} verification rows; "
            f"{n_mut}/{n_mut} mutations caught)."
        )
    else:
        print(
            f"verify_paper_numbers: PASS ({len(BENCHMARK_SPECS)} benchmark rows, "
            f"13 overview rows, 5 e-exact rows, {len(EXPECTED_LEAN_MAP)} Lean map rows, "
            f"{len(EXPECTED_MODULE_COUNTS)} module rows, {len(EXPECTED_PY_ROWS)} verification rows)."
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
