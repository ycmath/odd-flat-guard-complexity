#!/usr/bin/env python3
"""Exact pure-stdlib verification suite for Companion Release 28 (odd-flat-guard-complexity).

Independently constructs and verifies:
1. Hasse metric axioms and meet/join subadditivity on M_k for k = 1..4 (exhaustive).
2. All-neutral (b = 0) impossibility t(e^n) = e and T_0-safety t(bot^n) = bot
   (80 term cases = 160 scalar evaluations).
3. Gamma_* exact guards vs Release #24 Prop. 3.3 leaf counts, savings identities
   (6(m - b) + 2h + 2 for h >= 1; 6(m - b) for h = 0), and exhaustive R_k^n + bot^n
   evaluations across 28 representative cells.
4. Theorem T1 (b = 1) exact guards across all 51 parameter triples on the explicit grid
   (k in {1,2,3}, 0 <= h <= 4, 1 <= c_1 <= 4, |R_k|^n <= 50,000; 154,791 R_k^n evaluations
   + bot^n), plus exact bottom-up P-normalized CloneTerm dynamic programming on k = 1.
5. Theorem T4 strict D_X-embedded guards Gamma_emb(b, q), all 5 strict AdmissibleE families
   (including 50,005 structured/seeded inputs at q = 4, h = 12), and exhaustive h = 3
   <= 7-leaf conjunction-triple search (53,289 triples <= 7 leaves, 29,448 exact 7-leaf).
6. Complete Raw-Leaf Classification & Frontier Closures (Theorems A-H):
   - Theorem B (b = 2, h >= 6 -> 2n + 11): exhaustive 27-leaf (0^6, 1, 2) evaluation over all
     5^8 = 390,625 words of R_2^8 via exact 17-state E-compression ({bot: 374992, top: 8,
     e: 15625}), selector-pattern checks for c = (2, 2) on k = 2 (10,625) and k = 3 (55,223),
     and h = 7, 8 AST checks;
   - Theorem D (universal embedding gammaUnivEmb with shifted nonadjacent C_{p,r}): zero
     clause conflicts, exact leaf formula 4b^2 + 2(m - b) + s - q, exhaustive symbolic weak-(W)
     verification over {bot, e, a_1, fresh}^q x {0, 1}^b for b = 3..6, 3 <= q <= b, merged-pair
     checks for b = 3..8, and proved all-negative K_q corollary for b = 4..8 (0 failures,
     alongside historical old_skeleton_comparison showing 180 failures across b in {4, 5, 7});
   - Theorem E (optimal weak families E1-E5, subdivided negative K_4): exact leaf sum
     s_weak(q, h) = 2h + q - eta(q, h) and BConj syntax across q = 3..7, h = 1..9, exhaustive
     weak-(W) checks (k = 2 for h <= 5; k = 1 for h <= 7), and exhaustive K_4 (q = 4, h = 6)
     evaluation over all 9^6 = 531,441 words of R_4^6 (nonfixed-row distribution
     508,545 / 22,464 / 432 / 0);
   - Theorem F (exact strict vs weak costs): exhaustive unordered conjunction-family enumeration
     on R_1^h for (h, q) in {(1,3..6), (2,3..5), (3,3)} plus threshold verification
     s_strict(q, h) = 2h <-> h >= q(q - 1) across q = 3..12, h = 1..150;
   - Theorem G (ambient-rank independence & individual-guard failure witness): exhaustive check
     of G_{(0,1)} v G_{(1,2)} on R_1^2 (9 words, exact for (0, 1)) and R_2^2 (25 words, fails
     on all 8 words of (1, 2));
   - Theorem H + S04 (exact e-augmented guards): all 51 b = 1 grid triples (154,791 R_k^n evals,
     including unsafe 1-var y_0 v e mapping bot -> e, T_0-safe 2-var optimum, and 1-var state
     closure on k = 1..4) plus b >= 2 exact 4b^2 + 2n - 3b var leaves (3,068 R_k^n evals).
7. Executed AST benchmark table (21 optimal guard ASTs including 27, 39, 41, 42, 44, 45, 67,
   68, 69, 70, 71, 72, 74, 82, 84, 105, 107, 108, 109) and Theorem T6 + S02 uniform +4 additive
   depth bound (Kraft prefix-tree balancing across 2 <= b <= 30, 0 <= h <= 100, 4 multiplicities,
   plus b = 1) and internal-P / leaf-P DAG checks (10,786 input words per DAG variant).
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import random
import sys
import tempfile
import time
from typing import Any, Sequence

sys.dont_write_bytecode = True

if not __debug__:
    raise RuntimeError(
        "python -O (__debug__ == False) is not permitted for verify_guard_complexity.py"
    )

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT = REPO_ROOT / "data" / "guard_complexity_verification.json"

BOT = 0
NEUT = 1


def _require(cond: bool, msg: str = "Verification assertion failed") -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 1. Odd Flat Carrier M_k (integer encoding) and CloneTerm AST
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CarrierTables:
    k: int
    top: int
    size: int
    atoms: tuple[int, ...]
    inv_p: tuple[int, ...]
    meet: tuple[tuple[int, ...], ...]
    join: tuple[tuple[int, ...], ...]
    hasse: tuple[tuple[int, ...], ...]


_CARRIER_CACHE: dict[int, CarrierTables] = {}


def get_carrier(k: int) -> CarrierTables:
    _require(k >= 1, f"k must be >= 1, got {k}")
    cached = _CARRIER_CACHE.get(k)
    if cached is not None:
        return cached
    top = 2 * k + 2
    size = top + 1
    atoms = tuple(range(1, top))
    inv_p = tuple(u if (u <= 1 or u == top) else (u ^ 1) for u in range(size))

    meet_rows: list[tuple[int, ...]] = []
    join_rows: list[tuple[int, ...]] = []
    hasse_rows: list[tuple[int, ...]] = []
    for u in range(size):
        m_row: list[int] = []
        j_row: list[int] = []
        h_row: list[int] = []
        u_is_atom = 1 <= u < top
        for v in range(size):
            if u == BOT or v == BOT:
                m_row.append(BOT)
            elif u == top:
                m_row.append(v)
            elif v == top:
                m_row.append(u)
            elif u == v:
                m_row.append(u)
            else:
                m_row.append(BOT)

            if u == top or v == top:
                j_row.append(top)
            elif u == BOT:
                j_row.append(v)
            elif v == BOT:
                j_row.append(u)
            elif u == v:
                j_row.append(u)
            else:
                j_row.append(top)

            v_is_atom = 1 <= v < top
            if u == v:
                h_row.append(0)
            elif u_is_atom != v_is_atom:
                h_row.append(1)
            else:
                h_row.append(2)
        meet_rows.append(tuple(m_row))
        join_rows.append(tuple(j_row))
        hasse_rows.append(tuple(h_row))

    tbl = CarrierTables(
        k=k,
        top=top,
        size=size,
        atoms=atoms,
        inv_p=inv_p,
        meet=tuple(meet_rows),
        join=tuple(join_rows),
        hasse=tuple(hasse_rows),
    )
    _CARRIER_CACHE[k] = tbl
    return tbl


Term = tuple[Any, ...]


def t_var(idx: int) -> Term:
    return ("var", idx)


def t_inv(sub: Term) -> Term:
    return ("invP", sub)


def t_lit(idx: int, neg: bool = False) -> Term:
    return ("invP", ("var", idx)) if neg else ("var", idx)


def t_meet(lhs: Term, rhs: Term) -> Term:
    return ("meet", lhs, rhs)


def t_join(lhs: Term, rhs: Term) -> Term:
    return ("join", lhs, rhs)


def t_const(val: int) -> Term:
    return ("const", val)


def fold_left_assoc(op: str, items: Sequence[Term]) -> Term:
    _require(len(items) >= 1, "Cannot fold empty term sequence")
    acc = items[0]
    for item in items[1:]:
        acc = (op, acc, item)
    return acc


def fold_balanced(op: str, items: Sequence[Term]) -> Term:
    _require(len(items) >= 1, "Cannot balanced-fold empty term sequence")
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return (op, fold_balanced(op, items[:mid]), fold_balanced(op, items[mid:]))


def fold_kraft_weighted(op: str, items: Sequence[Term]) -> Term:
    """Combine terms via binary `op` using Kraft depth pairing: depth <= ceil(log2(sum 2^d_j))."""
    _require(len(items) >= 1, "Cannot Kraft-fold empty term sequence")
    pool: list[tuple[int, int, Term]] = [
        (term_depth(t), idx, t) for idx, t in enumerate(items)
    ]
    serial = len(pool)
    while len(pool) > 1:
        pool.sort(key=lambda entry: (entry[0], entry[1]))
        d0, i0, t0 = pool[0]
        d1, i1, t1 = pool[1]
        if d0 == d1:
            merged = (op, t0, t1)
            pool = [(d0 + 1, serial, merged), *pool[2:]]
            serial += 1
        else:
            pool[0] = (d0 + 1, i0, t0)
    return pool[0][2]


def is_constant_free(term: Term) -> bool:
    tag = term[0]
    if tag == "var":
        return True
    if tag == "const":
        return False
    if tag == "invP":
        return is_constant_free(term[1])
    if tag in ("meet", "join"):
        return is_constant_free(term[1]) and is_constant_free(term[2])
    raise ValueError(f"Unknown term tag: {tag!r}")


def is_b_conj(term: Term, allowed_b_indices: frozenset[int]) -> bool:
    """Verify syntactic BConj restriction (L01): built strictly from B-literals and binary meet."""
    tag = term[0]
    if tag == "var":
        return int(term[1]) in allowed_b_indices
    if tag == "invP":
        sub = term[1]
        return sub[0] == "var" and int(sub[1]) in allowed_b_indices
    if tag == "meet":
        return is_b_conj(term[1], allowed_b_indices) and is_b_conj(term[2], allowed_b_indices)
    return False


def leaf_count(term: Term, *, count_constants: bool = True) -> int:
    tag = term[0]
    if tag == "var":
        return 1
    if tag == "const":
        return 1 if count_constants else 0
    if tag == "invP":
        return leaf_count(term[1], count_constants=count_constants)
    if tag in ("meet", "join"):
        return leaf_count(term[1], count_constants=count_constants) + leaf_count(
            term[2], count_constants=count_constants
        )
    raise ValueError(f"Unknown term tag: {tag!r}")


def term_depth(term: Term) -> int:
    tag = term[0]
    if tag in ("var", "const"):
        return 0
    if tag == "invP":
        return term_depth(term[1])
    if tag in ("meet", "join"):
        return 1 + max(term_depth(term[1]), term_depth(term[2]))
    raise ValueError(f"Unknown term tag: {tag!r}")


def eval_term_scalar(term: Term, x: Sequence[int], tbl: CarrierTables) -> int:
    tag = term[0]
    if tag == "var":
        return x[term[1]]
    if tag == "const":
        return int(term[1])
    if tag == "invP":
        return tbl.inv_p[eval_term_scalar(term[1], x, tbl)]
    if tag == "meet":
        return tbl.meet[eval_term_scalar(term[1], x, tbl)][eval_term_scalar(term[2], x, tbl)]
    if tag == "join":
        return tbl.join[eval_term_scalar(term[1], x, tbl)][eval_term_scalar(term[2], x, tbl)]
    raise ValueError(f"Unknown term tag: {tag!r}")


def eval_term_batch(term: Term, cols: Sequence[list[int]], tbl: CarrierTables) -> list[int]:
    n_rows = len(cols[0])
    tag = term[0]
    if tag == "var":
        return cols[term[1]]
    if tag == "const":
        return [int(term[1])] * n_rows
    if tag == "invP":
        sub = eval_term_batch(term[1], cols, tbl)
        inv_p = tbl.inv_p
        return [inv_p[u] for u in sub]
    if tag == "meet":
        lhs = eval_term_batch(term[1], cols, tbl)
        rhs = eval_term_batch(term[2], cols, tbl)
        meet = tbl.meet
        return [meet[u][v] for u, v in zip(lhs, rhs)]
    if tag == "join":
        lhs = eval_term_batch(term[1], cols, tbl)
        rhs = eval_term_batch(term[2], cols, tbl)
        join = tbl.join
        return [join[u][v] for u, v in zip(lhs, rhs)]
    raise ValueError(f"Unknown term tag: {tag!r}")


def dx_term(u: Term, v: Term, *, balanced: bool = False) -> Term:
    c1 = t_join(u, v)
    c2 = t_join(u, t_inv(v))
    c3 = t_join(t_inv(u), v)
    c4 = t_join(t_inv(u), t_inv(v))
    if balanced:
        return t_meet(t_meet(c1, c2), t_meet(c3, c4))
    return fold_left_assoc("meet", (c1, c2, c3, c4))


# ---------------------------------------------------------------------------
# 2. Cell Signatures, Orbit Classification, and Exact Formula Baselines
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CellSpec:
    sig: tuple[int, ...]
    n: int
    h: int
    m: int
    b: int
    neutral_indices: tuple[int, ...]
    blocks: tuple[tuple[tuple[int, bool], ...], ...]
    block_sizes: tuple[int, ...]


def parse_cell_sig(sig: Sequence[int]) -> CellSpec:
    sig_t = tuple(int(v) for v in sig)
    n = len(sig_t)
    _require(n >= 1, "Cell signature must be nonempty")
    neutral_idx = tuple(idx for idx, v in enumerate(sig_t) if v == 0)
    max_blk = max(abs(v) for v in sig_t)
    _require(max_blk >= 1, "Cell signature must have b >= 1")
    blocks_list: list[tuple[tuple[int, bool], ...]] = []
    for blk_id in range(1, max_blk + 1):
        entries = tuple(
            (idx, sig_t[idx] < 0) for idx in range(n) if abs(sig_t[idx]) == blk_id
        )
        _require(len(entries) >= 1, f"Missing block {blk_id} in signature {sig_t}")
        blocks_list.append(entries)
    h = len(neutral_idx)
    m = n - h
    return CellSpec(
        sig=sig_t,
        n=n,
        h=h,
        m=m,
        b=max_blk,
        neutral_indices=neutral_idx,
        blocks=tuple(blocks_list),
        block_sizes=tuple(len(bl) for bl in blocks_list),
    )


def build_all_rk_columns(k: int, n: int) -> list[list[int]]:
    tbl = get_carrier(k)
    base = len(tbl.atoms)
    total = base**n
    cols: list[list[int]] = []
    for pos in range(n):
        repeat_each = base ** (n - 1 - pos)
        tile_count = total // (base * repeat_each)
        pattern: list[int] = []
        for a in tbl.atoms:
            pattern.extend([a] * repeat_each)
        cols.append(pattern * tile_count)
    return cols


def expected_guard_outputs_batch(cell: CellSpec, cols: Sequence[list[int]], tbl: CarrierTables) -> list[int]:
    n_rows = len(cols[0])
    top = tbl.top
    inv_p = tbl.inv_p
    neut_idx = cell.neutral_indices
    blocks = cell.blocks
    out = [BOT] * n_rows

    for row in range(n_rows):
        all_supp_neut = True
        for blk in blocks:
            for idx, _neg in blk:
                if cols[idx][row] != NEUT:
                    all_supp_neut = False
                    break
            if not all_supp_neut:
                break
        if all_supp_neut:
            out[row] = NEUT
            continue

        neut_ok = True
        for idx in neut_idx:
            if cols[idx][row] != NEUT:
                neut_ok = False
                break
        if not neut_ok:
            continue

        used_mask = 0
        in_cell = True
        for blk in blocks:
            idx0, neg0 = blk[0]
            c0 = cols[idx0][row]
            val0 = inv_p[c0] if neg0 else c0
            if val0 == NEUT:
                in_cell = False
                break
            bit = 1 << ((val0 - 2) >> 1)
            if used_mask & bit:
                in_cell = False
                break
            for idx, neg in blk[1:]:
                ci = cols[idx][row]
                val = inv_p[ci] if neg else ci
                if val != val0:
                    in_cell = False
                    break
            if not in_cell:
                break
            used_mask |= bit
        if in_cell:
            out[row] = top
    return out


def verify_exact_guard_exhaustive(term: Term, cell: CellSpec, k: int) -> int:
    _require(is_constant_free(term), "CloneTerm guard must be constant-free")
    tbl = get_carrier(k)
    _require(k >= cell.b, f"Cell requires k >= b ({k} < {cell.b})")
    _require(eval_term_scalar(term, [BOT] * cell.n, tbl) == BOT)
    _require(eval_term_scalar(term, [NEUT] * cell.n, tbl) == NEUT)
    cols = build_all_rk_columns(k, cell.n)
    got = eval_term_batch(term, cols, tbl)
    exp = expected_guard_outputs_batch(cell, cols, tbl)
    _require(got == exp, f"Guard mismatch on R_{k}^{cell.n} for sig={cell.sig}")
    return len(got)


def r24_leaf_formula(cell: CellSpec) -> int:
    return 4 * (cell.b**2) + 8 * (cell.m - cell.b) + ((4 * cell.h + 2) if cell.h >= 1 else 0)


def gamma_star_leaf_formula(cell: CellSpec) -> int:
    _require(cell.b >= 2, "Gamma_* requires b >= 2")
    return 4 * (cell.b**2) + 2 * (cell.n - cell.b)


def eta_saving(b: int, h: int) -> int:
    """Exact neutral-embedding saving eta(b, h) of Theorem A / Theorem E (b >= 3)."""
    _require(b >= 3 and h >= 0, f"eta_saving requires b >= 3, h >= 0, got ({b}, {h})")
    if h == 0:
        return 0
    if 1 <= h < b:
        return h - 1
    if b <= h <= b + 1:
        return h - 2
    if b == 3 and h == 5:
        return 2
    return b


def s_weak_formula(q: int, h: int) -> int:
    """Exact minimum total leaf count of a weakly admissible q-tuple (Theorem E)."""
    _require(q >= 3 and h >= 1)
    return 2 * h + q - eta_saving(q, h)


def s_strict_formula(q: int, h: int) -> int:
    """Exact minimum total leaf count of a strictly (P0)-(P1) admissible q-tuple (Theorem F)."""
    _require(q >= 3 and h >= 1)
    if h == 1:
        return 2 * q - 1
    return max(2 * q, 2 * h + max(0, q - (h // (q - 1))))


def exact_min_leaves(cell: CellSpec) -> int:
    """Complete exact raw-leaf complexity L_min(k, g) for ALL cells (Theorem A)."""
    b, h, n = cell.b, cell.h, cell.n
    if b == 1:
        c1 = cell.block_sizes[0]
        if h == 0:
            return 2 * n
        return 2 * n + 2 if c1 == 1 else 2 * n + 4
    if b == 2:
        return 2 * n + 12 if h <= 5 else 2 * n + 11
    return 4 * (b**2) + 2 * (n - b) - eta_saving(b, h)


# ---------------------------------------------------------------------------
# 3. Guard Constructors: T1, Gamma_*, T4, Theorem B, Theorem D, Theorem E, Theorem H
# ---------------------------------------------------------------------------


def build_b1_guard(cell: CellSpec, *, balanced: bool = False) -> Term:
    _require(cell.b == 1, "build_b1_guard requires b == 1")
    fold = fold_balanced if balanced else fold_left_assoc
    blk = cell.blocks[0]
    y_lits = [t_lit(idx, neg) for idx, neg in blk]
    yr1 = y_lits[0]
    pyr1 = t_lit(blk[0][0], not blk[0][1])

    if cell.h == 0:
        z_pos = fold("meet", y_lits)
        z_neg = fold("meet", [t_lit(idx, not neg) for idx, neg in blk])
        return t_join(z_pos, z_neg)

    b_vars = [t_var(v) for v in cell.neutral_indices]
    e_lits = [*b_vars, t_inv(t_var(cell.neutral_indices[0]))]
    e_term1 = fold("meet", e_lits)
    e_term2 = fold("meet", list(e_lits))
    g_neut = t_meet(t_join(e_term1, yr1), t_join(e_term2, pyr1))
    if len(blk) == 1:
        return g_neut

    z_pos = fold("meet", y_lits)
    z_neg = fold("meet", [t_lit(idx, not neg) for idx, neg in blk])
    return t_meet(t_join(z_pos, z_neg), g_neut)


def build_gamma_star(
    cell: CellSpec,
    *,
    balanced: bool = False,
    kraft_weighted: bool = False,
) -> Term:
    _require(cell.b >= 2, "build_gamma_star requires b >= 2")
    fold_inner = fold_balanced if (balanced or kraft_weighted) else fold_left_assoc
    b = cell.b
    u_pos = [t_lit(cell.blocks[i][0][0], cell.blocks[i][0][1]) for i in range(b)]
    u_neg = [t_lit(cell.blocks[i][0][0], not cell.blocks[i][0][1]) for i in range(b)]

    f_terms: list[Term] = []
    for i in range(b):
        blk = cell.blocks[i]
        z_pos = fold_inner("meet", [t_lit(idx, neg) for idx, neg in blk])
        z_neg = fold_inner("meet", [t_lit(idx, not neg) for idx, neg in blk])
        nxt = (i + 1) % b
        if cell.h >= 1 and i in (0, 1):
            e_lits = [t_var(v) for v in cell.neutral_indices] + [
                t_inv(t_var(cell.neutral_indices[0]))
            ]
            q_i = t_join(fold_inner("meet", e_lits), u_pos[nxt])
        else:
            q_i = t_join(u_pos[nxt], u_neg[nxt])
        f_terms.append(t_join(z_pos, t_meet(z_neg, q_i)))

    dx_terms = [
        dx_term(u_pos[i], u_pos[j], balanced=(balanced or kraft_weighted))
        for i in range(b)
        for j in range(i + 1, b)
    ]

    if kraft_weighted:
        return fold_kraft_weighted("meet", [*f_terms, *dx_terms])
    if balanced:
        return t_meet(fold_balanced("meet", f_terms), fold_balanced("meet", dx_terms))
    return fold_left_assoc("meet", [*f_terms, *dx_terms])


def build_admissible_e_family(q: int, neutral_indices: Sequence[int]) -> tuple[Term, ...]:
    """Construct the 5 explicit strictly (P0)-(P1) q-admissible E-families of Theorem T4(2)."""
    h = len(neutral_indices)
    _require(q >= 3 and h >= 2)
    bv = list(neutral_indices)
    allowed_b = frozenset(bv)

    def x_pos(local_idx: int) -> Term:
        return t_var(bv[local_idx])

    def x_neg(local_idx: int) -> Term:
        return t_inv(t_var(bv[local_idx]))

    if q == 3 and h == 2:
        res = (
            t_meet(x_pos(0), x_pos(1)),
            t_meet(x_pos(0), x_neg(1)),
            t_meet(x_pos(0), x_neg(0)),
        )
    elif q == 3 and h == 3:
        res = (
            t_meet(x_pos(0), x_pos(1)),
            fold_left_assoc("meet", (x_pos(0), x_neg(1), x_pos(2))),
            fold_left_assoc("meet", (x_pos(0), x_neg(0), x_pos(2))),
        )
    elif q == 3 and h == 4:
        res = (
            fold_left_assoc("meet", (x_pos(0), x_pos(1), x_pos(2))),
            fold_left_assoc("meet", (x_pos(0), x_neg(1), x_pos(3))),
            fold_left_assoc("meet", (x_pos(2), x_neg(2), x_pos(3))),
        )
    elif q == 3 and h == 5:
        res = (
            fold_left_assoc("meet", (x_pos(0), x_pos(1), x_pos(2), x_pos(3))),
            fold_left_assoc("meet", (x_pos(0), x_neg(1), x_pos(4))),
            fold_left_assoc("meet", (x_pos(2), x_neg(2), x_pos(3), x_pos(4))),
        )
    else:
        num_pairs = q * (q - 1) // 2
        _require(h >= 2 * num_pairs)
        pairs = [(r, s) for r in range(q) for s in range(r + 1, q)]
        buckets: dict[tuple[int, int], list[int]] = {}
        cursor = 0
        for idx_p, pair in enumerate(pairs):
            sz = 2 + (h - 2 * num_pairs if idx_p == num_pairs - 1 else 0)
            buckets[pair] = list(range(cursor, cursor + sz))
            cursor += sz
        _require(cursor == h)

        e_list: list[Term] = []
        for r in range(q):
            lits: list[Term] = []
            for s in range(r + 1, q):
                for loc in buckets[(r, s)]:
                    lits.append(x_pos(loc))
            for s in range(r):
                bkt = buckets[(s, r)]
                lits.append(x_neg(bkt[0]))
                for loc in bkt[1:]:
                    lits.append(x_pos(loc))
            e_list.append(fold_left_assoc("meet", lits))
        res = tuple(e_list)

    for e_t in res:
        _require(is_b_conj(e_t, allowed_b), "Strict AdmissibleE term violated BConj syntax")
    return res


def build_weak_admissible_e_family(q: int, neutral_indices: Sequence[int]) -> tuple[Term, ...]:
    """Construct Theorem E's optimal weakly admissible E-families E1-E5 achieving s_weak(q, h)."""
    h = len(neutral_indices)
    _require(q >= 3 and h >= 1, f"Invalid (q, h) = ({q}, {h})")
    bv = list(neutral_indices)
    allowed_b = frozenset(bv)

    def xp(loc: int) -> Term:
        return t_var(bv[loc])

    def xn(loc: int) -> Term:
        return t_inv(t_var(bv[loc]))

    rows_lits: list[list[Term]] = []

    if h < q:
        # Construction E1: v_0^Pv_0, v_0^v_1, ..., v_{h-2}^v_{h-1}, v_{h-1}^Pv_{h-1}, plus singleton v_0 padding
        rows_lits.append([xp(0), xn(0)])
        for loc in range(h - 1):
            rows_lits.append([xp(loc), xp(loc + 1)])
        rows_lits.append([xp(h - 1), xn(h - 1)])
        while len(rows_lits) < q:
            rows_lits.append([xp(0)])
    elif h == q:
        # Construction E2: E1 on (q - 1) variables in q rows, then append v_{q-1} to rows 0 and 1
        h0 = q - 1
        rows_lits.append([xp(0), xn(0)])
        for loc in range(h0 - 1):
            rows_lits.append([xp(loc), xp(loc + 1)])
        rows_lits.append([xp(h0 - 1), xn(h0 - 1)])
        rows_lits[0].append(xp(q - 1))
        rows_lits[1].append(xp(q - 1))
    elif h == q + 1:
        # Construction E3: R_0 = v_0^v_1^v_2, R_1 = v_0^Pv_1^v_3, R_2 = v_2^Pv_2^v_q, plus q-3 path rows
        rows_lits.append([xp(0), xp(1), xp(2)])
        rows_lits.append([xp(0), xn(1), xp(3)])
        rows_lits.append([xp(2), xn(2), xp(q)])
        for loc in range(3, q):
            rows_lits.append([xp(loc), xp(loc + 1)])
    elif q == 3 and h == 5:
        rows_lits.append([xp(0), xp(1), xp(2), xp(3)])
        rows_lits.append([xp(0), xn(1), xp(4)])
        rows_lits.append([xp(2), xn(2), xp(3), xp(4)])
    elif q == 3 and h >= 6:
        rows_lits.append([xp(0), xp(1), xp(2), xp(3)])
        rows_lits.append([xn(0), xp(1), xp(4), xp(5)])
        rows_lits.append([xn(2), xp(3), xn(4), xp(5)])
        for extra in range(6, h):
            rows_lits[0].append(xp(extra))
            rows_lits[1].append(xp(extra))
    else:
        # Construction E4 + E5 (q >= 4, h >= q + 2): subdivided negative K_4 + extra variables in rows 0, 1
        rows_lits = [[] for _ in range(q)]
        # Five unsubdivided K_4 edges with opposite signs: (0,1)->v_0, (0,2)->v_1, (0,3)->v_2, (1,2)->v_3, (1,3)->v_4
        for var_loc, (u_r, v_r) in enumerate(((0, 1), (0, 2), (0, 3), (1, 2), (1, 3))):
            rows_lits[u_r].append(xp(var_loc))
            rows_lits[v_r].append(xn(var_loc))
        # Subdivide edge (2, 3) through vertices [2, 4, 5, ..., q - 1, 3] using q - 3 edges (v_5 .. v_{q+1}):
        # first edge carries opposite signs (-1), remaining q - 4 edges carry positive equality (+1).
        chain = [2, *range(4, q), 3]
        for step in range(len(chain) - 1):
            u_r, v_r = chain[step], chain[step + 1]
            var_loc = 5 + step
            rows_lits[u_r].append(xp(var_loc))
            rows_lits[v_r].append(xn(var_loc) if step == 0 else xp(var_loc))
        for extra in range(q + 2, h):
            rows_lits[0].append(xp(extra))
            rows_lits[1].append(xp(extra))

    _require(len(rows_lits) == q, f"Row count {len(rows_lits)} != {q}")
    terms = tuple(fold_left_assoc("meet", lits) for lits in rows_lits)
    for e_t in terms:
        _require(is_b_conj(e_t, allowed_b), "Weak AdmissibleE term violated BConj syntax")
    got_s = sum(leaf_count(e_t) for e_t in terms)
    exp_s = s_weak_formula(q, h)
    _require(got_s == exp_s, f"s_weak({q},{h}) leaf sum {got_s} != {exp_s}")
    return terms


def build_kq_all_negative_family(q: int, neutral_indices: Sequence[int]) -> tuple[Term, ...]:
    """Build the all-negative K_q family at h = C(q, 2) (one opposite-sign variable per pair)."""
    h = len(neutral_indices)
    _require(q >= 3 and h == math.comb(q, 2))
    bv = list(neutral_indices)
    allowed_b = frozenset(bv)
    rows_lits: list[list[Term]] = [[] for _ in range(q)]
    cursor = 0
    for r in range(q):
        for s in range(r + 1, q):
            v_idx = bv[cursor]
            cursor += 1
            rows_lits[r].append(t_var(v_idx))
            rows_lits[s].append(t_inv(t_var(v_idx)))
    terms = tuple(fold_left_assoc("meet", lits) for lits in rows_lits)
    for e_t in terms:
        _require(is_b_conj(e_t, allowed_b))
    return terms


def build_b2_large_h_guard(cell: CellSpec) -> Term:
    """Construct Theorem B's 2n + 11 optimal guard for b = 2, h >= 6."""
    _require(cell.b == 2 and cell.h >= 6, f"Theorem B requires b == 2, h >= 6, got ({cell.b}, {cell.h})")
    e1, e2, e3 = build_weak_admissible_e_family(3, cell.neutral_indices)
    blk0, blk1 = cell.blocks[0], cell.blocks[1]
    x_lit = t_lit(blk0[0][0], blk0[0][1])
    y_lit = t_lit(blk1[0][0], blk1[0][1])
    x_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in blk0])
    x_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in blk0])
    y_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in blk1])
    y_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in blk1])

    f_x = t_join(x_pos, t_meet(x_neg, t_join(y_lit, e3)))
    f_y = t_join(
        t_meet(y_pos, t_join(x_lit, e1)),
        t_meet(y_neg, t_join(x_lit, e2)),
    )
    guard = fold_left_assoc("meet", (f_x, f_y, dx_term(x_lit, y_lit)))
    _require(leaf_count(guard) == 2 * cell.n + 11)
    return guard


def build_gamma_emb(cell: CellSpec, q: int, e_family: Sequence[Term]) -> Term:
    """Construct Theorem T4's original strict-(P1) D_X-embedded guard Gamma_emb(b, q)."""
    b = cell.b
    _require(b >= 3 and 3 <= q <= b and len(e_family) == q)
    u_pos = [t_lit(cell.blocks[i][0][0], cell.blocks[i][0][1]) for i in range(b)]
    u_neg = [t_lit(cell.blocks[i][0][0], not cell.blocks[i][0][1]) for i in range(b)]
    q_terms = [
        t_join(e_family[i], u_pos[i]) if i < q else t_join(u_pos[i], u_neg[i])
        for i in range(b)
    ]

    factors: list[Term] = []
    replaced_pp: set[tuple[int, int]] = set()
    replaced_pm: set[tuple[int, int]] = set()

    def mark_pp(p: int, r: int) -> None:
        key = (min(p, r), max(p, r))
        _require(key not in replaced_pp)
        replaced_pp.add(key)

    def mark_pm(p: int, r: int) -> None:
        _require((p, r) not in replaced_pm)
        replaced_pm.add((p, r))

    if b == 3:
        for i in range(3):
            z_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in cell.blocks[i]])
            z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in cell.blocks[i]])
            p1, p2 = (i + 1) % 3, (i + 2) % 3
            factors.append(t_join(z_pos, t_meet(z_neg, t_join(u_pos[p1], u_pos[p2]))))
            mark_pp(p1, p2)
        for i in range(3):
            p1, p2 = (i + 1) % 3, (i + 2) % 3
            factors.append(t_join(u_pos[p1], t_meet(u_neg[p2], q_terms[i])))
            mark_pm(p1, p2)
    elif b == 4:
        for i in range(4):
            z_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in cell.blocks[i]])
            z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in cell.blocks[i]])
            p1, p2 = (i + 2) % 4, (i + 3) % 4
            factors.append(t_join(z_pos, t_meet(z_neg, t_join(u_pos[p1], u_pos[p2]))))
            mark_pp(p1, p2)
        for i, j1, j2 in ((0, 1, 3), (1, 0, 2), (2, 3, 1), (3, 2, 0)):
            factors.append(t_join(u_pos[j1], t_meet(u_neg[j2], q_terms[i])))
            mark_pm(j1, j2)
    else:
        for i in range(b):
            z_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in cell.blocks[i]])
            z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in cell.blocks[i]])
            p1, p2 = (i + 1) % b, (i + 2) % b
            factors.append(t_join(z_pos, t_meet(z_neg, t_join(u_pos[p1], u_pos[p2]))))
            mark_pp(p1, p2)
        for i in range(b):
            p1, p2 = (i + 1) % b, (i + 2) % b
            factors.append(t_join(u_pos[p1], t_meet(u_neg[p2], q_terms[i])))
            mark_pm(p1, p2)
        if q < b or (b % 2 == 0):
            a, c_idx, d, f = (q - 2) % b, q % b, (q - 3) % b, (q - 1) % b
            factors.append(t_join(u_pos[a], t_meet(u_neg[c_idx], t_join(u_pos[d], u_pos[f]))))
            mark_pm(a, c_idx)
            mark_pp(d, f)
        if b % 2 == 0:
            a, c_idx, d, f = (q - 1) % b, (q + 1) % b, q % b, (q + 2) % b
            factors.append(t_join(u_pos[a], t_meet(u_neg[c_idx], t_join(u_pos[d], u_pos[f]))))
            mark_pm(a, c_idx)
            mark_pp(d, f)

    for i in range(b):
        for j in range(i + 1, b):
            if (i, j) not in replaced_pp:
                factors.append(t_join(u_pos[i], u_pos[j]))
            if (i, j) not in replaced_pm:
                factors.append(t_join(u_pos[i], u_neg[j]))
            if (j, i) not in replaced_pm:
                factors.append(t_join(u_neg[i], u_pos[j]))
            factors.append(t_join(u_neg[i], u_neg[j]))

    term = fold_left_assoc("meet", factors)
    s_e = sum(leaf_count(e_t) for e_t in e_family)
    _require(leaf_count(term) == 4 * (b**2) + 2 * (cell.m - b) + s_e - q)
    return term


def build_gamma_univ_emb(cell: CellSpec, q: int, e_family: Sequence[Term]) -> Term:
    """Construct Theorem D's universal embedding gammaUnivEmb(b, q) using shifted nonadjacent C_{p,r}."""
    b = cell.b
    _require(b >= 3 and 3 <= q <= b and len(e_family) == q)
    u_pos = [t_lit(cell.blocks[i][0][0], cell.blocks[i][0][1]) for i in range(b)]
    u_neg = [t_lit(cell.blocks[i][0][0], not cell.blocks[i][0][1]) for i in range(b)]
    q_terms = [
        t_join(e_family[i], u_pos[i]) if i < q else t_join(u_pos[i], u_neg[i])
        for i in range(b)
    ]

    factors: list[Term] = []
    replaced_pp: set[tuple[int, int]] = set()
    replaced_pm: set[tuple[int, int]] = set()

    def mark_pp(p: int, r: int) -> None:
        key = (min(p, r), max(p, r))
        _require(key not in replaced_pp, f"Clause conflict on (++) {key} at b={b}")
        replaced_pp.add(key)

    def mark_pm(p: int, r: int) -> None:
        _require((p, r) not in replaced_pm, f"Clause conflict on (+-) {(p, r)} at b={b}")
        replaced_pm.add((p, r))

    for i in range(b):
        z_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in cell.blocks[i]])
        z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in cell.blocks[i]])
        p1, p2 = (i + 1) % b, (i + 2) % b
        factors.append(t_join(z_pos, t_meet(z_neg, t_join(u_pos[p1], u_pos[p2]))))
        mark_pp(p1, p2)

    for i in range(b):
        p1, p2 = (i + 1) % b, (i + 2) % b
        factors.append(t_join(u_pos[p1], t_meet(u_neg[p2], q_terms[i])))
        mark_pm(p1, p2)

    # All nonadjacent unordered pairs {p, r} (0 <= p < r < b with cyclic distance not in {1, b-1})
    for p in range(b):
        for r in range(p + 1, b):
            if (r - p) % b in (1, b - 1):
                continue
            p_next, r_next = (p + 1) % b, (r + 1) % b
            factors.append(
                t_join(u_pos[p_next], t_meet(u_neg[r_next], t_join(u_pos[p], u_pos[r])))
            )
            mark_pp(p, r)
            mark_pm(p_next, r_next)

    for i in range(b):
        for j in range(i + 1, b):
            if (i, j) not in replaced_pp:
                factors.append(t_join(u_pos[i], u_pos[j]))
            if (i, j) not in replaced_pm:
                factors.append(t_join(u_pos[i], u_neg[j]))
            if (j, i) not in replaced_pm:
                factors.append(t_join(u_neg[i], u_pos[j]))
            factors.append(t_join(u_neg[i], u_neg[j]))

    term = fold_left_assoc("meet", factors)
    s_e = sum(leaf_count(e_t) for e_t in e_family)
    _require(leaf_count(term) == 4 * (b**2) + 2 * (cell.m - b) + s_e - q)
    return term


def build_optimal_guard(cell: CellSpec) -> Term:
    """Construct an exact guard achieving Theorem A's exact_min_leaves(cell) for ANY cell."""
    if cell.b == 1:
        g = build_b1_guard(cell)
    elif cell.b == 2:
        g = build_gamma_star(cell) if cell.h <= 5 else build_b2_large_h_guard(cell)
    elif cell.h in (0, 1):
        g = build_gamma_star(cell)
    else:
        e_weak = build_weak_admissible_e_family(cell.b, cell.neutral_indices)
        g = build_gamma_univ_emb(cell, cell.b, e_weak)
    _require(leaf_count(g) == exact_min_leaves(cell))
    return g


def build_best_waveh_guard(cell: CellSpec) -> Term:
    """Alias returning the Theorem A optimal exact guard for cell."""
    return build_optimal_guard(cell)


# ---------------------------------------------------------------------------
# 4. Precomputed Symbolic Evaluators for Gamma_emb (T4) and gammaUnivEmb (Thm D)
# ---------------------------------------------------------------------------

_EMB_PLAN_CACHE: dict[tuple[str, int, int], tuple[Any, ...]] = {}


def _get_emb_plan(kind: str, b: int, q: int) -> tuple[Any, ...]:
    cached = _EMB_PLAN_CACHE.get((kind, b, q))
    if cached is not None:
        return cached
    f_specs: list[tuple[int, int, int]] = []
    s_specs: list[tuple[int, int, int]] = []
    c_specs: list[tuple[int, int, int, int]] = []
    replaced_pp: set[tuple[int, int]] = set()
    replaced_pm: set[tuple[int, int]] = set()

    if kind == "univ":
        for i in range(b):
            p1, p2 = (i + 1) % b, (i + 2) % b
            f_specs.append((i, p1, p2))
            replaced_pp.add((min(p1, p2), max(p1, p2)))
            s_specs.append((i, p1, p2))
            replaced_pm.add((p1, p2))
        for p in range(b):
            for r in range(p + 1, b):
                if (r - p) % b in (1, b - 1):
                    continue
                pn, rn = (p + 1) % b, (r + 1) % b
                c_specs.append((pn, rn, p, r))
                replaced_pp.add((p, r))
                replaced_pm.add((pn, rn))
    elif b == 3:
        for i in range(3):
            p1, p2 = (i + 1) % 3, (i + 2) % 3
            f_specs.append((i, p1, p2))
            replaced_pp.add((min(p1, p2), max(p1, p2)))
            s_specs.append((i, p1, p2))
            replaced_pm.add((p1, p2))
    elif b == 4:
        for i in range(4):
            p1, p2 = (i + 2) % 4, (i + 3) % 4
            f_specs.append((i, p1, p2))
            replaced_pp.add((min(p1, p2), max(p1, p2)))
        for i, j1, j2 in ((0, 1, 3), (1, 0, 2), (2, 3, 1), (3, 2, 0)):
            s_specs.append((i, j1, j2))
            replaced_pm.add((j1, j2))
    else:
        for i in range(b):
            p1, p2 = (i + 1) % b, (i + 2) % b
            f_specs.append((i, p1, p2))
            replaced_pp.add((min(p1, p2), max(p1, p2)))
            s_specs.append((i, p1, p2))
            replaced_pm.add((p1, p2))
        if q < b or (b % 2 == 0):
            a, c_idx, d, f = (q - 2) % b, q % b, (q - 3) % b, (q - 1) % b
            c_specs.append((a, c_idx, d, f))
            replaced_pm.add((a, c_idx))
            replaced_pp.add((min(d, f), max(d, f)))
        if b % 2 == 0:
            a, c_idx, d, f = (q - 1) % b, (q + 1) % b, q % b, (q + 2) % b
            c_specs.append((a, c_idx, d, f))
            replaced_pm.add((a, c_idx))
            replaced_pp.add((min(d, f), max(d, f)))

    untouched_pp = [
        (i, j) for i in range(b) for j in range(i + 1, b) if (i, j) not in replaced_pp
    ]
    untouched_pm: list[tuple[int, int]] = []
    all_mm: list[tuple[int, int]] = []
    for i in range(b):
        for j in range(i + 1, b):
            if (i, j) not in replaced_pm:
                untouched_pm.append((i, j))
            if (j, i) not in replaced_pm:
                untouched_pm.append((j, i))
            all_mm.append((i, j))

    plan = (
        tuple(f_specs),
        tuple(s_specs),
        tuple(c_specs),
        tuple(untouched_pp),
        tuple(untouched_pm),
        tuple(all_mm),
    )
    _EMB_PLAN_CACHE[(kind, b, q)] = plan
    return plan


def _eval_plan_symbolic(
    plan: tuple[Any, ...],
    b: int,
    q: int,
    u_vec: Sequence[int],
    e_vec: Sequence[int],
    tbl: CarrierTables,
) -> int:
    inv_p = tbl.inv_p
    meet = tbl.meet
    join = tbl.join
    u_neg = [inv_p[u] for u in u_vec]
    q_vals = [
        join[e_vec[i]][u_vec[i]] if i < q else join[u_vec[i]][u_neg[i]]
        for i in range(b)
    ]
    f_specs, s_specs, c_specs, untouched_pp, untouched_pm, all_mm = plan

    acc = tbl.top
    for i, p1, p2 in f_specs:
        acc = meet[acc][join[u_vec[i]][meet[u_neg[i]][join[u_vec[p1]][u_vec[p2]]]]]
        if acc == BOT:
            return BOT
    for i, j1, j2 in s_specs:
        acc = meet[acc][join[u_vec[j1]][meet[u_neg[j2]][q_vals[i]]]]
        if acc == BOT:
            return BOT
    for a, c_idx, d, f in c_specs:
        acc = meet[acc][join[u_vec[a]][meet[u_neg[c_idx]][join[u_vec[d]][u_vec[f]]]]]
        if acc == BOT:
            return BOT
    for i, j in untouched_pp:
        acc = meet[acc][join[u_vec[i]][u_vec[j]]]
        if acc == BOT:
            return BOT
    for i, j in untouched_pm:
        acc = meet[acc][join[u_vec[i]][u_neg[j]]]
        if acc == BOT:
            return BOT
    for i, j in all_mm:
        acc = meet[acc][join[u_neg[i]][u_neg[j]]]
        if acc == BOT:
            return BOT
    return acc


# ---------------------------------------------------------------------------
# 5. Verification Suites (Baseline + Round-2 Theorems A-H)
# ---------------------------------------------------------------------------


def check_hasse_metric() -> dict[str, Any]:
    pair_checks = 0
    triple_checks = 0
    subadd_checks = 0
    for k in range(1, 5):
        tbl = get_carrier(k)
        sz = tbl.size
        h = tbl.hasse
        inv_p = tbl.inv_p
        meet = tbl.meet
        join = tbl.join

        for u in range(sz):
            for v in range(sz):
                pair_checks += 1
                _require((h[u][v] == 0) == (u == v))
                _require(h[u][v] == h[v][u])
                _require(h[inv_p[u]][inv_p[v]] == h[u][v])
                for w in range(sz):
                    triple_checks += 1
                    _require(h[u][w] <= h[u][v] + h[v][w])

        for u1 in range(sz):
            for u2 in range(sz):
                du = h[u1][u2]
                for v1 in range(sz):
                    m1 = meet[u1][v1]
                    j1 = join[u1][v1]
                    for v2 in range(sz):
                        rhs = du + h[v1][v2]
                        _require(h[m1][meet[u2][v2]] <= rhs)
                        _require(h[j1][join[u2][v2]] <= rhs)
                        subadd_checks += 2

    return {
        "k_range": [1, 2, 3, 4],
        "pair_checks": pair_checks,
        "triple_checks": triple_checks,
        "subadditivity_checks": subadd_checks,
        "failures": 0,
    }


def check_b0_impossibility() -> dict[str, Any]:
    term_cases = 0
    for k in range(1, 5):
        tbl = get_carrier(k)
        for n in range(1, 5):
            sample_terms = (
                t_var(0),
                t_inv(t_var(n - 1)),
                t_join(t_var(0), t_inv(t_var(0))),
                t_meet(t_var(0), t_inv(t_var(n - 1))),
                dx_term(t_var(0), t_var(n - 1)),
            )
            for term in sample_terms:
                _require(is_constant_free(term))
                _require(eval_term_scalar(term, [NEUT] * n, tbl) == NEUT)
                _require(eval_term_scalar(term, [BOT] * n, tbl) == BOT)
                term_cases += 1
    return {
        "k_range": [1, 2, 3, 4],
        "n_range": [1, 2, 3, 4],
        "term_cases": term_cases,
        "total_scalar_evaluations": 2 * term_cases,
        "all_neut_always_e": True,
        "all_bot_always_bot": True,
    }


def check_gamma_star_vs_r24() -> dict[str, Any]:
    formula_cases = 0
    for b in range(2, 7):
        for h in range(0, 6):
            for extra in (0, 1, 2, 4):
                c_sizes = [1] * b
                c_sizes[0] += extra
                sig = [0] * h
                for i, sz in enumerate(c_sizes, start=1):
                    sig.extend([i] * sz)
                cell = parse_cell_sig(sig)
                g_star = build_gamma_star(cell)
                lc = leaf_count(g_star)
                _require(lc == gamma_star_leaf_formula(cell))
                r24 = r24_leaf_formula(cell)
                expected_saving = (
                    6 * (cell.m - cell.b) + 2 * cell.h + 2
                    if cell.h >= 1
                    else 6 * (cell.m - cell.b)
                )
                _require(r24 - lc == expected_saving)
                formula_cases += 1

    exhaustive_specs: tuple[tuple[int, tuple[int, ...]], ...] = (
        (2, (1, 2)),
        (3, (1, 2)),
        (4, (1, -2)),
        (2, (1, 1, 2)),
        (2, (1, -1, 2)),
        (3, (1, -1, 2)),
        (2, (1, 1, 2, 2)),
        (2, (1, -1, 2, -2)),
        (2, (1, 1, 1, 2)),
        (2, (1, -1, 1, 2, 2)),
        (3, (1, -1, 2, -2)),
        (2, (0, 1, 2)),
        (3, (0, 1, 2)),
        (4, (0, 1, -2)),
        (2, (0, 1, -1, 2)),
        (3, (0, 1, -1, 2)),
        (2, (0, 1, 1, 2, 2)),
        (2, (0, 1, 1, 1, 2)),
        (2, (0, 0, 1, 2)),
        (3, (0, 0, 1, -2)),
        (2, (0, 0, 1, -1, 2)),
        (2, (0, 0, 0, 1, 2)),
        (3, (1, 2, 3)),
        (4, (1, -2, 3)),
        (3, (1, -1, 2, 3)),
        (3, (0, 1, 2, 3)),
        (3, (0, 1, -1, 2, 3)),
        (4, (1, 2, 3, 4)),
    )
    _require(len(exhaustive_specs) == 28)

    total_rn_evals = 0
    disjoint_aee_checked = False
    for k, sig in exhaustive_specs:
        cell = parse_cell_sig(sig)
        term = build_gamma_star(cell)
        total_rn_evals += verify_exact_guard_exhaustive(term, cell, k)
        if sig == (0, 1, 2):
            tbl = get_carrier(k)
            _require(eval_term_scalar(term, [2, NEUT, NEUT], tbl) == NEUT)
            disjoint_aee_checked = True

    _require(disjoint_aee_checked)
    return {
        "formula_grid_cases": formula_cases,
        "exhaustive_cases": len(exhaustive_specs),
        "exhaustive_rn_evaluations": total_rn_evals,
        "disjoint_support_a_e_e_verified": True,
        "failures": 0,
    }


def _exact_b1_min_leaves_dp(sig: Sequence[int], max_leaves: int) -> int:
    cell = parse_cell_sig(sig)
    _require(cell.b == 1)
    tbl = get_carrier(1)
    cols = build_all_rk_columns(1, cell.n)
    n_pts = len(cols[0])
    target_vec = tuple(expected_guard_outputs_batch(cell, cols, tbl))
    shifts = [3 * i for i in range(n_pts)]

    def pack(vec: Sequence[int]) -> int:
        acc = 0
        for val, sh in zip(vec, shifts):
            acc |= val << sh
        return acc

    target_code = pack(target_vec)
    inv_p = tbl.inv_p
    meet = tbl.meet
    join = tbl.join

    layers: dict[int, dict[int, tuple[int, ...]]] = {1: {}}
    for v_idx in range(cell.n):
        pos_vec = tuple(cols[v_idx])
        neg_vec = tuple(inv_p[u] for u in pos_vec)
        for vec in (pos_vec, neg_vec):
            code = pack(vec)
            if code == target_code:
                return 1
            layers[1][code] = vec

    seen: set[int] = set(layers[1].keys())
    for sz in range(2, max_leaves + 1):
        cur_layer: dict[int, tuple[int, ...]] = {}
        for left_sz in range(1, sz // 2 + 1):
            right_sz = sz - left_sz
            left_items = list(layers[left_sz].items())
            right_items = list(layers[right_sz].items())
            same_bucket = left_sz == right_sz
            for idx_l, (_cl, vl) in enumerate(left_items):
                start_r = idx_l if same_bucket else 0
                for _cr, vr in right_items[start_r:]:
                    m_vec = tuple(meet[u][v] for u, v in zip(vl, vr))
                    m_code = pack(m_vec)
                    if m_code == target_code:
                        return sz
                    if m_code not in seen:
                        seen.add(m_code)
                        cur_layer[m_code] = m_vec

                    j_vec = tuple(join[u][v] for u, v in zip(vl, vr))
                    j_code = pack(j_vec)
                    if j_code == target_code:
                        return sz
                    if j_code not in seen:
                        seen.add(j_code)
                        cur_layer[j_code] = j_vec
        layers[sz] = cur_layer
    raise AssertionError(f"No guard of leaf count <= {max_leaves} found for {sig}")


def check_b1_guards_and_dp() -> dict[str, Any]:
    cases = 0
    rn_evals = 0
    for k in (1, 2, 3):
        for h in range(0, 5):
            for c1 in range(1, 5):
                n = h + c1
                if (2 * k + 1) ** n > 50000:
                    continue
                c_part = [1 if idx % 2 == 0 else -1 for idx in range(c1)]
                cell = parse_cell_sig([0] * h + c_part)
                term = build_b1_guard(cell)
                _require(leaf_count(term) == exact_min_leaves(cell))
                rn_evals += verify_exact_guard_exhaustive(term, cell, k)
                cases += 1

    _require(cases == 51 and rn_evals == 154791)

    dp_targets: tuple[tuple[tuple[int, ...], int], ...] = (
        ((1,), 2),
        ((1, 1), 4),
        ((1, 1, 1), 6),
        ((0, 1), 6),
        ((0, 0, 1), 8),
    )
    dp_results: dict[str, int] = {}
    for sig, expected_min in dp_targets:
        got_min = _exact_b1_min_leaves_dp(sig, expected_min)
        _require(got_min == expected_min)
        dp_results[str(list(sig))] = got_min

    return {
        "parameter_grid": "k in {1,2,3}, 0 <= h <= 4, 1 <= c_1 <= 4, |R_k|^n <= 50000",
        "exhaustive_parameter_triples": cases,
        "exhaustive_rn_evaluations": rn_evals,
        "dp_exact_optima": dp_results,
        "failures": 0,
    }


def _j2_map_orig(b: int) -> tuple[int, ...]:
    if b == 4:
        return (3, 2, 1, 0)
    return tuple((i + 2) % b for i in range(b))


def _is_p1_tuple(vals: Sequence[int]) -> bool:
    n_bot = sum(1 for v in vals if v == BOT)
    n_atom = sum(1 for v in vals if v >= 2)
    return (n_atom == 1 and n_bot == len(vals) - 1) or (n_atom == 0 and n_bot >= 2)


def check_gamma_emb_and_admissible_e() -> dict[str, Any]:
    # 1. Exhaustive 39-leaf (0,0,1,2,3) on R_3^5 (16,807) and R_4^5 (59,049) + bot^5
    cell_39 = parse_cell_sig((0, 0, 1, 2, 3))
    term_39 = build_gamma_emb(cell_39, 3, build_admissible_e_family(3, cell_39.neutral_indices))
    _require(leaf_count(term_39) == 39)
    evals_39_k3 = verify_exact_guard_exhaustive(term_39, cell_39, 3)
    evals_39_k4 = verify_exact_guard_exhaustive(term_39, cell_39, 4)
    _require(evals_39_k3 == 16807 and evals_39_k4 == 59049)

    # 2. Exhaustive 41-leaf (0,0,1,-1,2,3) on R_3^6 (117,649) + bot^6
    cell_41 = parse_cell_sig((0, 0, 1, -1, 2, 3))
    term_41 = build_gamma_emb(cell_41, 3, build_admissible_e_family(3, cell_41.neutral_indices))
    _require(leaf_count(term_41) == 41)
    evals_41_k3 = verify_exact_guard_exhaustive(term_41, cell_41, 3)
    _require(evals_41_k3 == 117649)

    # 3. Exact subset x E check across all b = 3..8, 3 <= q <= b (197,328 checks)
    subset_e_checks = 0
    for b in range(3, 9):
        tbl = get_carrier(b + 1)
        ext_atom = 2 + 2 * b
        j2 = _j2_map_orig(b)
        for q in range(3, b + 1):
            plan = _get_emb_plan("orig", b, q)
            e_patterns: list[tuple[tuple[int, ...], bool]] = [((NEUT,) * q, True)]
            for r in range(q):
                a_j2 = 2 + 2 * j2[r]
                pa_j2 = a_j2 ^ 1
                for c_val in (a_j2, pa_j2, ext_atom):
                    pat = [BOT] * q
                    pat[r] = c_val
                    e_patterns.append((tuple(pat), False))
            for mask_e in range(1 << q):
                if (q - mask_e.bit_count()) >= 2:
                    pat_eb = tuple(NEUT if (mask_e >> r) & 1 else BOT for r in range(q))
                    e_patterns.append((pat_eb, False))

            full_mask = (1 << b) - 1
            for s_mask in range(1 << b):
                u_vec = [2 + 2 * i if (s_mask >> i) & 1 else NEUT for i in range(b)]
                for e_pat, is_all_e in e_patterns:
                    got = _eval_plan_symbolic(plan, b, q, u_vec, e_pat, tbl)
                    exp = NEUT if s_mask == 0 else (tbl.top if (s_mask == full_mask and is_all_e) else BOT)
                    _require(got == exp)
                    subset_e_checks += 1

    _require(subset_e_checks == 197328)

    # 4. Merged-pair check across all b = 3..8, 3 <= q <= b (42,000 checks)
    rng_merged = random.Random(20261217)
    merged_checks = 0
    for b in range(3, 9):
        tbl = get_carrier(b + 1)
        ext_atom = 2 + 2 * b
        for q in range(3, b + 1):
            plan = _get_emb_plan("orig", b, q)
            pair_list = [(p, r) for p in range(b) for r in range(p + 1, b)]
            for trial in range(2000):
                p_idx, r_idx = pair_list[trial % len(pair_list)]
                same_sign = (trial // len(pair_list)) % 2 == 0
                shared_orbit = rng_merged.randrange(b)
                c_atom = 2 + 2 * shared_orbit + rng_merged.randrange(2)
                u_vec = [NEUT] * b
                u_vec[p_idx] = c_atom
                u_vec[r_idx] = c_atom if same_sign else (c_atom ^ 1)
                for other in range(b):
                    if other in (p_idx, r_idx):
                        continue
                    pick = rng_merged.randrange(4)
                    u_vec[other] = (
                        NEUT
                        if pick == 0
                        else 2 + 2 * rng_merged.randrange(b + 1) + rng_merged.randrange(2)
                    )

                mode = trial % 3
                if mode == 0:
                    e_pat = (NEUT,) * q
                elif mode == 1:
                    pos_r = rng_merged.randrange(q)
                    tmp = [BOT] * q
                    tmp[pos_r] = rng_merged.choice((c_atom, c_atom ^ 1, ext_atom))
                    e_pat = tuple(tmp)
                else:
                    b1, b2 = rng_merged.sample(range(q), 2)
                    tmp = [NEUT if rng_merged.randrange(2) else BOT for _ in range(q)]
                    tmp[b1] = BOT
                    tmp[b2] = BOT
                    e_pat = tuple(tmp)

                _require(_eval_plan_symbolic(plan, b, q, u_vec, e_pat, tbl) == BOT)
                merged_checks += 1

    _require(merged_checks == 42000)

    # 5. All 5 explicit strict AdmissibleE families
    tbl_k2 = get_carrier(2)
    q3_exhaustive_counts: dict[str, dict[str, int]] = {}
    expected_se = {2: 6, 3: 8, 4: 9, 5: 11, 6: 12}
    for h in (2, 3, 4, 5, 6):
        e_fam = build_admissible_e_family(3, tuple(range(h)))
        s_e = sum(leaf_count(e_t) for e_t in e_fam)
        _require(s_e == expected_se[h])
        cols = build_all_rk_columns(2, h)
        evals = [eval_term_batch(e_t, cols, tbl_k2) for e_t in e_fam]
        n_rows = len(cols[0])
        _require(n_rows == 5**h)
        for row in range(n_rows):
            triple = (evals[0][row], evals[1][row], evals[2][row])
            if all(cols[v][row] == NEUT for v in range(h)):
                _require(triple == (NEUT, NEUT, NEUT))
            else:
                _require(_is_p1_tuple(triple))
        q3_exhaustive_counts[f"q3_h{h}"] = {"leaf_sum": s_e, "rk_inputs_checked": n_rows}

    tbl_k4 = get_carrier(4)
    e_fam_q4 = build_admissible_e_family(4, tuple(range(12)))
    _require(sum(leaf_count(e_t) for e_t in e_fam_q4) == 24)
    rng_q4 = random.Random(20261217 + 412)
    q4_inputs: list[list[int]] = [
        [NEUT] * 12,
        [2] * 12,
        [3] * 12,
        [2 if i % 2 == 0 else 3 for i in range(12)],
        [2 + (i % 8) for i in range(12)],
    ]
    atoms_k4 = tbl_k4.atoms
    for idx in range(50000):
        if idx < 4000:
            pt = [NEUT] * 12
            pt[rng_q4.randrange(12)] = atoms_k4[1 + rng_q4.randrange(len(atoms_k4) - 1)]
            if idx % 2 == 1:
                pt[rng_q4.randrange(12)] = atoms_k4[1 + rng_q4.randrange(len(atoms_k4) - 1)]
            q4_inputs.append(pt)
        elif idx < 10000:
            dom = atoms_k4[1 + rng_q4.randrange(len(atoms_k4) - 1)]
            q4_inputs.append([dom if rng_q4.randrange(4) != 0 else (dom ^ 1) for _ in range(12)])
        else:
            q4_inputs.append([rng_q4.choice(atoms_k4) for _ in range(12)])

    _require(len(q4_inputs) == 50005)
    q4_cols = [[q4_inputs[row][col] for row in range(50005)] for col in range(12)]
    q4_evals = [eval_term_batch(e_t, q4_cols, tbl_k4) for e_t in e_fam_q4]
    for row in range(50005):
        quad = (q4_evals[0][row], q4_evals[1][row], q4_evals[2][row], q4_evals[3][row])
        _require(quad == (NEUT, NEUT, NEUT, NEUT) if row == 0 else _is_p1_tuple(quad))

    # 6. Exhaustive <= 7-literal conjunction triple search at h = 3 on R_2^3
    cols_r2_3 = build_all_rk_columns(2, 3)
    non_e_rows = [
        r for r in range(125) if not (cols_r2_3[0][r] == NEUT and cols_r2_3[1][r] == NEUT and cols_r2_3[2][r] == NEUT)
    ]
    lit_defs = [(v, neg) for v in range(3) for neg in (False, True)]
    conj_table: list[tuple[int, tuple[int, ...]]] = []
    for mask in range(1, 1 << 6):
        chosen = [lit_defs[i] for i in range(6) if (mask >> i) & 1]
        term_c = fold_left_assoc("meet", [t_lit(v, neg) for v, neg in chosen])
        full_vals = eval_term_batch(term_c, cols_r2_3, tbl_k2)
        conj_table.append((mask.bit_count(), tuple(full_vals[r] for r in non_e_rows)))

    triples_le7 = 0
    triples_eq7 = 0
    found_two_bot = 0
    found_p1 = 0
    for sz0, v0 in conj_table:
        for sz1, v1 in conj_table:
            if sz0 + sz1 > 6:
                continue
            for sz2, v2 in conj_table:
                tot = sz0 + sz1 + sz2
                if tot > 7:
                    continue
                triples_le7 += 1
                if tot == 7:
                    triples_eq7 += 1
                ok_two_bot = True
                ok_p1 = True
                for idx_pt in range(124):
                    a0, a1, a2 = v0[idx_pt], v1[idx_pt], v2[idx_pt]
                    nb = (a0 == BOT) + (a1 == BOT) + (a2 == BOT)
                    na = (a0 >= 2) + (a1 >= 2) + (a2 >= 2)
                    if nb < 2:
                        ok_two_bot = False
                    if not ((na == 1 and nb == 2) or (na == 0 and nb >= 2)):
                        ok_p1 = False
                    if not ok_two_bot and not ok_p1:
                        break
                if ok_two_bot:
                    found_two_bot += 1
                if ok_p1:
                    found_p1 += 1

    _require(triples_le7 == 53289 and triples_eq7 == 29448)
    _require(found_two_bot == 0 and found_p1 == 0)

    return {
        "guard_39_00123_r3_5_evals": evals_39_k3,
        "guard_39_00123_r4_5_evals": evals_39_k4,
        "guard_41_001m123_r3_6_evals": evals_41_k3,
        "symbolic_subset_x_e_checks": subset_e_checks,
        "merged_pair_checks": merged_checks,
        "admissible_e_q3_exhaustive": q3_exhaustive_counts,
        "admissible_e_q4_h12_structured_inputs": 5,
        "admissible_e_q4_h12_seeded_inputs": 50000,
        "admissible_e_q4_h12_checks": len(q4_inputs),
        "h3_conjunction_triple_search": {
            "distinct_nonempty_conjunctions": len(conj_table),
            "triples_leaf_sum_le_7": triples_le7,
            "triples_leaf_sum_eq_7": triples_eq7,
            "found_ge_2_bot": found_two_bot,
            "found_3_admissible": found_p1,
        },
        "failures": 0,
    }


def check_theorem_b_b2_large_h() -> dict[str, Any]:
    """Verify Theorem B (b = 2, h >= 6 -> 2n + 11), including exhaustive 390,625-word R_2^8 check."""
    cell_27 = parse_cell_sig((0,) * 6 + (1, 2))
    guard_27 = build_b2_large_h_guard(cell_27)
    _require(leaf_count(guard_27) == 27)
    tbl_k2 = get_carrier(2)
    _require(eval_term_scalar(guard_27, [BOT] * 8, tbl_k2) == BOT)
    _require(eval_term_scalar(guard_27, [NEUT] * 8, tbl_k2) == NEUT)

    # Exact E-compression over all 5^6 = 15,625 neutral assignments z_B in R_2^6
    e1, e2, e3 = build_weak_admissible_e_family(3, tuple(range(6)))
    cols_b6 = build_all_rk_columns(2, 6)
    ev1 = eval_term_batch(e1, cols_b6, tbl_k2)
    ev2 = eval_term_batch(e2, cols_b6, tbl_k2)
    ev3 = eval_term_batch(e3, cols_b6, tbl_k2)

    state_weights_k2: dict[tuple[tuple[int, int, int], bool], int] = {}
    state_rep_b_k2: dict[tuple[tuple[int, int, int], bool], tuple[int, ...]] = {}
    for row in range(len(ev1)):
        is_all_e = all(cols_b6[v][row] == NEUT for v in range(6))
        st = ((ev1[row], ev2[row], ev3[row]), is_all_e)
        state_weights_k2[st] = state_weights_k2.get(st, 0) + 1
        if st not in state_rep_b_k2:
            state_rep_b_k2[st] = tuple(cols_b6[v][row] for v in range(6))

    _require(len(state_weights_k2) == 17, f"Expected 17 exact E-states on R_2^6, got {len(state_weights_k2)}")
    _require(sum(state_weights_k2.values()) == 5**6 == 15625)

    # Evaluate the actual 27-leaf AST across all 17 representative z_B x 25 support pairs in R_2^2
    hist = {"bot": 0, "top": 0, "e": 0}
    compressed_evals = 0
    for (etriple, is_all_e), weight in state_weights_k2.items():
        z_b = state_rep_b_k2[(etriple, is_all_e)]
        for x_val in tbl_k2.atoms:
            for y_val in tbl_k2.atoms:
                word = [*z_b, x_val, y_val]
                got = eval_term_scalar(guard_27, word, tbl_k2)
                if x_val == NEUT and y_val == NEUT:
                    exp = NEUT
                elif (
                    is_all_e
                    and x_val >= 2
                    and y_val >= 2
                    and ((x_val - 2) >> 1) != ((y_val - 2) >> 1)
                ):
                    exp = tbl_k2.top
                else:
                    exp = BOT
                _require(got == exp, f"27-leaf mismatch on {word}: {got} != {exp}")
                if got == BOT:
                    hist["bot"] += weight
                elif got == tbl_k2.top:
                    hist["top"] += weight
                else:
                    hist["e"] += weight
                compressed_evals += 1

    _require(
        hist == {"bot": 374992, "top": 8, "e": 15625},
        f"Unexpected R_2^8 output histogram: {hist}",
    )
    _require(sum(hist.values()) == 5**8 == 390625)

    # Selector-pattern checks for c = (2, 2) (sig = (0^6, 1, -1, 2, 2), 31 leaves) at k = 2 and k = 3
    cell_c22 = parse_cell_sig((0,) * 6 + (1, -1, 2, 2))
    guard_c22 = build_b2_large_h_guard(cell_c22)
    _require(leaf_count(guard_c22) == 31 == 2 * cell_c22.n + 11)

    c22_counts: dict[str, int] = {}
    for k_val, exp_cases in ((2, 10625), (3, 55223)):
        tbl_k = get_carrier(k_val)
        cols_bk = build_all_rk_columns(k_val, 6)
        ek1 = eval_term_batch(e1, cols_bk, tbl_k)
        ek2 = eval_term_batch(e2, cols_bk, tbl_k)
        ek3 = eval_term_batch(e3, cols_bk, tbl_k)
        rep_b: dict[tuple[tuple[int, int, int], bool], tuple[int, ...]] = {}
        for r_idx in range(len(ek1)):
            all_e = all(cols_bk[v][r_idx] == NEUT for v in range(6))
            key = ((ek1[r_idx], ek2[r_idx], ek3[r_idx]), all_e)
            if key not in rep_b:
                rep_b[key] = tuple(cols_bk[v][r_idx] for v in range(6))

        supp_cols = build_all_rk_columns(k_val, 4)
        n_supp = len(supp_cols[0])
        total_cases = 0
        for (_etr, all_e), zb in rep_b.items():
            batch_cols = [[zb[v]] * n_supp for v in range(6)] + supp_cols
            got_batch = eval_term_batch(guard_c22, batch_cols, tbl_k)
            exp_batch = expected_guard_outputs_batch(cell_c22, batch_cols, tbl_k)
            _require(got_batch == exp_batch, f"c=(2,2) selector-pattern mismatch at k={k_val}")
            total_cases += n_supp
        _require(total_cases == exp_cases, f"Expected {exp_cases} cases at k={k_val}, got {total_cases}")
        c22_counts[f"k={k_val}"] = total_cases

    # h = 7 and h = 8 AST leaf-count & spot checks
    extra_h_leaves: dict[str, int] = {}
    for h_val in (7, 8):
        c_h = parse_cell_sig((0,) * h_val + (1, 2))
        g_h = build_b2_large_h_guard(c_h)
        _require(leaf_count(g_h) == 2 * c_h.n + 11)
        _require(eval_term_scalar(g_h, [NEUT] * h_val + [2, 4], tbl_k2) == tbl_k2.top)
        _require(eval_term_scalar(g_h, [2] + [NEUT] * (h_val - 1) + [2, 4], tbl_k2) == BOT)
        _require(eval_term_scalar(g_h, [2] + [NEUT] * (h_val - 1) + [NEUT, NEUT], tbl_k2) == NEUT)
        extra_h_leaves[f"h={h_val}_m=2"] = leaf_count(g_h)

    return {
        "guard_27_06_12_leaves": 27,
        "r2_8_total_words": 390625,
        "r2_6_distinct_e_states": len(state_weights_k2),
        "r2_8_compressed_ast_evaluations": compressed_evals,
        "r2_8_output_histogram": hist,
        "c22_selector_pattern_checks": c22_counts,
        "larger_h_leaf_counts": extra_h_leaves,
        "failures": 0,
    }


def check_theorem_d_universal_embedding_and_kq() -> dict[str, Any]:
    """Verify Theorem D gammaUnivEmb (symbolic weak-(W), merged pairs, and K_q corollary)."""
    # 1. Clause-conflict-free AST construction & exact leaf formula for b = 3..8, 3 <= q <= b
    ast_pairs_checked = 0
    for b in range(3, 9):
        cell = parse_cell_sig((0, 0) + tuple(range(1, b + 1)))
        for q in range(3, b + 1):
            e_fam = build_weak_admissible_e_family(q, cell.neutral_indices)
            g_u = build_gamma_univ_emb(cell, q, e_fam)
            s_e = sum(leaf_count(t) for t in e_fam)
            _require(leaf_count(g_u) == 4 * b * b + 2 * (cell.m - b) + s_e - q)
            ast_pairs_checked += 1

    # 2. Exhaustive symbolic weak-(W) checks over {bot, e, a_1, fresh}^q x {0, 1}^b for b = 3..6
    symbolic_weak_checks = 0
    for b in range(3, 7):
        tbl = get_carrier(b + 1)
        a1_atom = 2  # u_0 = a_1
        fresh_atom = 2 + 2 * b
        alphabet = (BOT, NEUT, a1_atom, fresh_atom)
        full_mask = (1 << b) - 1
        for q in range(3, b + 1):
            plan = _get_emb_plan("univ", b, q)
            valid_e: list[tuple[tuple[int, ...], bool]] = []
            for tup in itertools.product(alphabet, repeat=q):
                if all(v == NEUT for v in tup):
                    valid_e.append((tup, True))
                elif sum(1 for v in tup if v == BOT) >= 2:
                    valid_e.append((tup, False))
            for s_mask in range(1 << b):
                u_vec = [2 + 2 * i if (s_mask >> i) & 1 else NEUT for i in range(b)]
                for e_pat, is_all_e in valid_e:
                    got = _eval_plan_symbolic(plan, b, q, u_vec, e_pat, tbl)
                    exp = NEUT if s_mask == 0 else (tbl.top if (s_mask == full_mask and is_all_e) else BOT)
                    _require(got == exp, f"gammaUnivEmb weak-(W) failure at b={b}, q={q}")
                    symbolic_weak_checks += 1

    # 3. Merged-pair checks across b = 3..8, 3 <= q <= b (21 * 1,000 = 21,000 checks)
    rng_u = random.Random(20261217 + 404)
    univ_merged_checks = 0
    for b in range(3, 9):
        tbl = get_carrier(b + 1)
        fresh_atom = 2 + 2 * b
        for q in range(3, b + 1):
            plan = _get_emb_plan("univ", b, q)
            pairs = [(p, r) for p in range(b) for r in range(p + 1, b)]
            for trial in range(1000):
                p_idx, r_idx = pairs[trial % len(pairs)]
                same_sign = (trial // len(pairs)) % 2 == 0
                c_atom = 2 + 2 * rng_u.randrange(b) + rng_u.randrange(2)
                u_vec = [
                    NEUT
                    if rng_u.randrange(4) == 0
                    else (2 + 2 * rng_u.randrange(b + 1) + rng_u.randrange(2))
                    for _ in range(b)
                ]
                u_vec[p_idx] = c_atom
                u_vec[r_idx] = c_atom if same_sign else (c_atom ^ 1)
                if trial % 2 == 0:
                    e_pat = (NEUT,) * q
                else:
                    b1, b2 = rng_u.sample(range(q), 2)
                    tmp = [
                        rng_u.choice((BOT, NEUT, c_atom, c_atom ^ 1, fresh_atom))
                        for _ in range(q)
                    ]
                    tmp[b1] = BOT
                    tmp[b2] = BOT
                    e_pat = tuple(tmp)
                _require(_eval_plan_symbolic(plan, b, q, u_vec, e_pat, tbl) == BOT)
                univ_merged_checks += 1

    # 4. All-negative K_b (h = C(b, 2)) two-atom check for b = 4..8:
    #    - Under Theorem D gammaUnivEmb(b, b): 0 failures across ALL b = 4..8 (PROVED corollary!)
    #    - Under historical T4 Gamma_emb(b, b): passed [6, 8], failed [4, 5, 7] (180 total failures)
    univ_kq_checks = 0
    old_per_b: dict[str, dict[str, Any]] = {}
    old_passed: list[int] = []
    old_failed: list[int] = []
    old_total_failures = 0

    for b in range(4, 9):
        tbl = get_carrier(b + 1)
        cand_atoms = tuple(range(2, tbl.top))
        plan_univ = _get_emb_plan("univ", b, b)
        plan_orig = _get_emb_plan("orig", b, b)
        checks_b = 0
        fails_orig_b = 0
        for s_mask in range(1, (1 << b) - 1):
            u_vec = [2 + 2 * i if (s_mask >> i) & 1 else NEUT for i in range(b)]
            for r in range(b):
                for s in range(r + 1, b):
                    for c_val in cand_atoms:
                        e_vec = [BOT] * b
                        e_vec[r] = c_val
                        e_vec[s] = c_val ^ 1
                        checks_b += 1
                        _require(
                            _eval_plan_symbolic(plan_univ, b, b, u_vec, e_vec, tbl) == BOT,
                            f"Theorem D K_{b} corollary failed!",
                        )
                        if _eval_plan_symbolic(plan_orig, b, b, u_vec, e_vec, tbl) != BOT:
                            fails_orig_b += 1
        univ_kq_checks += checks_b
        old_total_failures += fails_orig_b
        if fails_orig_b == 0:
            old_passed.append(b)
        else:
            old_failed.append(b)
        old_per_b[str(b)] = {
            "h_binom_b_2": math.comb(b, 2),
            "checks": checks_b,
            "failures": fails_orig_b,
        }

    _require(univ_kq_checks == 187812 and old_total_failures == 180)
    _require(old_passed == [6, 8] and old_failed == [4, 5, 7])

    return {
        "ast_bq_pairs_verified": ast_pairs_checked,
        "symbolic_weak_w_checks_b3_to_6": symbolic_weak_checks,
        "merged_pair_checks_b3_to_8": univ_merged_checks,
        "kq_universal_embedding_corollary": {
            "status": "proved_corollary_of_theorem_D",
            "proved": True,
            "b_range": [4, 5, 6, 7, 8],
            "total_two_atom_checks": univ_kq_checks,
            "failures": 0,
        },
        "old_skeleton_comparison": {
            "description": "Historical T4 skeleton tested against two-atom K_b tuples (b = 4..8)",
            "passed_b": old_passed,
            "failed_b": old_failed,
            "total_two_atom_checks": univ_kq_checks,
            "total_failures": old_total_failures,
            "per_b": old_per_b,
        },
        "failures": 0,
    }


def check_theorem_e_f_g() -> dict[str, Any]:
    """Verify Theorems E (E1-E5 & K_4 on R_4^6), F (s_strict & s_weak), and G (G_g v G_f)."""
    # 1. Theorem E: E1-E5 across q = 3..7, h = 1..9 (45 pairs)
    e_grid_pairs = 0
    e_exhaustive_evals = 0
    rng_e = random.Random(20261217 + 505)
    for q in range(3, 8):
        for h in range(1, 10):
            fam = build_weak_admissible_e_family(q, tuple(range(h)))
            _require(sum(leaf_count(t) for t in fam) == s_weak_formula(q, h))
            e_grid_pairs += 1
            if h <= 5:
                k_test = 2
            elif h <= 7:
                k_test = 1
            else:
                k_test = 0  # seeded R_3^h check for h in {8, 9}
            if k_test >= 1:
                tbl = get_carrier(k_test)
                cols = build_all_rk_columns(k_test, h)
                evs = [eval_term_batch(t, cols, tbl) for t in fam]
                n_pts = len(cols[0])
                for r_idx in range(n_pts):
                    if r_idx == 0:
                        _require(all(evs[i][0] == NEUT for i in range(q)))
                    else:
                        _require(sum(1 for i in range(q) if evs[i][r_idx] == BOT) >= 2)
                e_exhaustive_evals += n_pts
            else:
                tbl3 = get_carrier(3)
                pts = [[NEUT] * h]
                for loc in range(h):
                    p1 = [NEUT] * h
                    p1[loc] = 2
                    pts.append(p1)
                for _ in range(1000):
                    pts.append([rng_e.choice(tbl3.atoms) for _ in range(h)])
                cols3 = [[pts[r][c] for r in range(len(pts))] for c in range(h)]
                evs3 = [eval_term_batch(t, cols3, tbl3) for t in fam]
                for r_idx in range(len(pts)):
                    if all(pts[r_idx][c] == NEUT for c in range(h)):
                        _require(all(evs3[i][r_idx] == NEUT for i in range(q)))
                    else:
                        _require(sum(1 for i in range(q) if evs3[i][r_idx] == BOT) >= 2)

    # K_4 (q = 4, h = 6) exhaustive over all 9^6 = 531,441 neutral inputs of R_4^6
    tbl4 = get_carrier(4)
    k4_fam = build_kq_all_negative_family(4, tuple(range(6)))
    _require(sum(leaf_count(t) for t in k4_fam) == 12 == s_weak_formula(4, 6))
    cols_r4_6 = build_all_rk_columns(4, 6)
    n_r4_6 = len(cols_r4_6[0])
    _require(n_r4_6 == 9**6 == 531441)
    k4_evs = [eval_term_batch(t, cols_r4_6, tbl4) for t in k4_fam]
    e0, e1, e2, e3 = k4_evs
    nf_dist = [0, 0, 0, 0]  # counts of 0, 1, 2, >=3 nonfixed rows across all 531,441 inputs
    for r_idx in range(n_r4_6):
        v0, v1, v2, v3 = e0[r_idx], e1[r_idx], e2[r_idx], e3[r_idx]
        nf = (v0 >= 2) + (v1 >= 2) + (v2 >= 2) + (v3 >= 2)
        if r_idx == 0:
            _require((v0, v1, v2, v3) == (NEUT, NEUT, NEUT, NEUT))
        else:
            nb = (v0 == BOT) + (v1 == BOT) + (v2 == BOT) + (v3 == BOT)
            _require(nb >= 2, f"K_4 violated (W) at row {r_idx}")
        nf_dist[min(nf, 3)] += 1
    _require(
        nf_dist == [508545, 22464, 432, 0],
        f"Unexpected K_4 nonfixed-row distribution on R_4^6: {nf_dist}",
    )

    # 2. Theorem F: exact unordered conjunction-family enumeration on R_1^h + 1,500-pair sweep
    tbl1 = get_carrier(1)
    enum_pairs = ((1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (3, 3))
    enum_records: list[dict[str, int]] = []
    total_families_enumerated = 0
    for h_val, q_val in enum_pairs:
        cols_1 = build_all_rk_columns(1, h_val)
        n_non_e = (3**h_val) - 1
        lit_list = [(v, neg) for v in range(h_val) for neg in (False, True)]
        n_lits = 2 * h_val
        # Precompute for each nonempty subset of literals: (cost, bot_mask, nf_mask)
        # Note: if a row contains both x_v and Px_v, repeating a literal costs more for the same truth table,
        # while for h=1 a dead row x_0 ^ Px_0 IS already a 2-element subset of the 2 signed literals!
        row_pool: list[tuple[int, int, int]] = []
        for mask in range(1, 1 << n_lits):
            chosen = [lit_list[i] for i in range(n_lits) if (mask >> i) & 1]
            t_c = fold_left_assoc("meet", [t_lit(v, neg) for v, neg in chosen])
            vals = eval_term_batch(t_c, cols_1, tbl1)
            bot_m = 0
            nf_m = 0
            for idx_pt in range(n_non_e):
                val = vals[idx_pt + 1]
                if val == BOT:
                    bot_m |= 1 << idx_pt
                elif val >= 2:
                    nf_m |= 1 << idx_pt
            row_pool.append((mask.bit_count(), bot_m, nf_m))

        all_pts_mask = (1 << n_non_e) - 1
        best_strict = 10**9
        best_weak = 10**9
        fam_cnt = 0
        for comb in itertools.combinations_with_replacement(row_pool, q_val):
            fam_cnt += 1
            cost = sum(item[0] for item in comb)
            if cost >= best_strict and cost >= best_weak:
                continue
            # Check >= 2 bots at every non-e point via bitwise adder over q_val masks
            at_least_1_bot = 0
            at_least_2_bot = 0
            at_least_1_nf = 0
            at_least_2_nf = 0
            all_bot_or_1nf = all_pts_mask
            for _c, bm, nfm in comb:
                at_least_2_bot |= at_least_1_bot & bm
                at_least_1_bot |= bm
                at_least_2_nf |= at_least_1_nf & nfm
                at_least_1_nf |= nfm
                # When a point has >=1 nf, every non-nf row must be bot (so not e): e_mask = ~(bm | nfm)
                em = all_pts_mask ^ (bm | nfm)
                all_bot_or_1nf &= ~em  # temporary; refine below if needed

            if at_least_2_bot != all_pts_mask:
                continue
            if cost < best_weak:
                best_weak = cost
            if cost < best_strict and at_least_2_nf == 0:
                # Where at_least_1_nf has bit=1, exactly 1 row is nf and all other q-1 rows must be bot
                e_anywhere = 0
                for _c, bm, nfm in comb:
                    e_anywhere |= all_pts_mask ^ (bm | nfm)
                if (at_least_1_nf & e_anywhere) == 0:
                    best_strict = cost

        exp_st = s_strict_formula(q_val, h_val)
        exp_wk = s_weak_formula(q_val, h_val)
        _require(best_strict == exp_st and best_weak == exp_wk)
        total_families_enumerated += fam_cnt
        enum_records.append(
            {
                "h": h_val,
                "q": q_val,
                "families": fam_cnt,
                "s_strict": best_strict,
                "s_weak": best_weak,
            }
        )

    threshold_pairs = 0
    for q_val in range(3, 13):
        for h_val in range(1, 151):
            st = s_strict_formula(q_val, h_val)
            wk = s_weak_formula(q_val, h_val)
            _require((st == 2 * h_val) == (h_val >= q_val * (q_val - 1)))
            exp_wk_2h = (h_val >= 6) if q_val == 3 else (h_val >= q_val + 2)
            _require((wk == 2 * h_val) == exp_wk_2h)
            _require(wk <= st)
            threshold_pairs += 1

    # 3. Theorem G: G_{(0,1)} v G_{(1,2)} exact on R_1^2 (9 words), fails on R_2^2 (8 words of (1,2))
    cell_g = parse_cell_sig((0, 1))
    cell_f = parse_cell_sig((1, 2))
    t_union = t_join(build_optimal_guard(cell_g), build_optimal_guard(cell_f))
    r1_2_evals = verify_exact_guard_exhaustive(t_union, cell_g, 1)
    _require(r1_2_evals == 9)

    tbl2 = get_carrier(2)
    cols_r2_2 = build_all_rk_columns(2, 2)
    got_r2_2 = eval_term_batch(t_union, cols_r2_2, tbl2)
    exp_g_r2_2 = expected_guard_outputs_batch(cell_g, cols_r2_2, tbl2)
    mismatches_r2_2 = sum(1 for a, b_v in zip(got_r2_2, exp_g_r2_2) if a != b_v)
    _require(len(got_r2_2) == 25 and mismatches_r2_2 == 8)

    return {
        "theorem_e_grid_pairs": e_grid_pairs,
        "theorem_e_exhaustive_rk_evaluations": e_exhaustive_evals,
        "k4_r4_6_total_inputs": n_r4_6,
        "k4_r4_6_nonfixed_row_distribution": nf_dist,
        "theorem_f_enumerated_families": total_families_enumerated,
        "theorem_f_small_optima": enum_records,
        "theorem_f_threshold_pairs_checked": threshold_pairs,
        "theorem_g_union_witness": {
            "r1_2_words_exact": r1_2_evals,
            "r2_2_words_checked": len(got_r2_2),
            "r2_2_fresh_orbit_failures": mismatches_r2_2,
        },
        "failures": 0,
    }


# ---------------------------------------------------------------------------
# 6. Executed AST Benchmark Table & Theorems T6 / S02 / H / S04
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class DagCircuit:
    n_inputs: int
    leaf_p_only: bool
    nodes: tuple[tuple[Any, ...], ...]
    output_idx: int

    def binary_gate_count(self) -> int:
        cnt = 0
        for nd in self.nodes:
            if self.leaf_p_only and nd[0] == "invP":
                raise AssertionError("Internal invP gate present in leaf-P-only DAG")
            if nd[0] in ("meet", "join"):
                cnt += 1
        return cnt

    def eval_batch(self, cols: Sequence[list[int]], tbl: CarrierTables) -> list[int]:
        inv_p = tbl.inv_p
        meet = tbl.meet
        join = tbl.join
        vals: list[list[int]] = []
        for nd in self.nodes:
            op = nd[0]
            if op == "in":
                col = cols[nd[1]]
                vals.append([inv_p[u] for u in col] if nd[2] else col)
            elif op == "invP":
                src = vals[nd[1]]
                vals.append([inv_p[u] for u in src])
            elif op == "meet":
                vals.append([meet[u][v] for u, v in zip(vals[nd[1]], vals[nd[2]])])
            elif op == "join":
                vals.append([join[u][v] for u, v in zip(vals[nd[1]], vals[nd[2]])])
            else:
                raise ValueError(f"Unknown DAG node op: {op!r}")
        return vals[self.output_idx]


def build_dag_guard(cell: CellSpec, *, leaf_p_only: bool) -> DagCircuit:
    nodes: list[tuple[Any, ...]] = []

    def add_node(nd: tuple[Any, ...]) -> int:
        nodes.append(nd)
        return len(nodes) - 1

    def fold_dag(op: str, idxs: Sequence[int]) -> int:
        _require(len(idxs) >= 1)
        acc = idxs[0]
        for nxt in idxs[1:]:
            acc = add_node((op, acc, nxt))
        return acc

    if cell.b == 1:
        blk = cell.blocks[0]
        y_pos = [add_node(("in", idx, neg)) for idx, neg in blk]
        z_pos = fold_dag("meet", y_pos)
        if leaf_p_only:
            y_neg = [add_node(("in", idx, not neg)) for idx, neg in blk]
            z_neg = fold_dag("meet", y_neg)
        else:
            z_neg = add_node(("invP", z_pos))

        if cell.h == 0:
            out = add_node(("join", z_pos, z_neg))
            return DagCircuit(cell.n, leaf_p_only, tuple(nodes), out)

        b_in = [add_node(("in", v, False)) for v in cell.neutral_indices]
        b0_neg = add_node(("in", cell.neutral_indices[0], True))
        e_node = fold_dag("meet", [*b_in, b0_neg])
        g1 = add_node(("join", e_node, y_pos[0]))
        g2 = add_node(("join", e_node, y_neg[0])) if leaf_p_only else add_node(("invP", g1))
        neut_guard = add_node(("meet", g1, g2))
        if len(blk) == 1:
            return DagCircuit(cell.n, leaf_p_only, tuple(nodes), neut_guard)
        coh = add_node(("join", z_pos, z_neg))
        out = add_node(("meet", coh, neut_guard))
        return DagCircuit(cell.n, leaf_p_only, tuple(nodes), out)

    b = cell.b
    z_pos_nodes: list[int] = []
    z_neg_nodes: list[int] = []
    u_pos_nodes: list[int] = []
    u_neg_nodes: list[int] = []

    for i in range(b):
        blk = cell.blocks[i]
        yp = [add_node(("in", idx, neg)) for idx, neg in blk]
        zp = fold_dag("meet", yp)
        z_pos_nodes.append(zp)
        u_pos_nodes.append(yp[0])
        if leaf_p_only:
            yn = [add_node(("in", idx, not neg)) for idx, neg in blk]
            zn = fold_dag("meet", yn)
            z_neg_nodes.append(zn)
            u_neg_nodes.append(yn[0])
        else:
            z_neg_nodes.append(add_node(("invP", zp)))
            u_neg_nodes.append(add_node(("invP", yp[0])))

    e_shared: int | None = None
    if cell.h >= 1:
        b_in = [add_node(("in", v, False)) for v in cell.neutral_indices]
        b0_neg = add_node(("in", cell.neutral_indices[0], True))
        e_shared = fold_dag("meet", [*b_in, b0_neg])

    top_conjuncts: list[int] = []
    for i in range(b):
        nxt = (i + 1) % b
        if e_shared is not None and i in (0, 1):
            q_node = add_node(("join", e_shared, u_pos_nodes[nxt]))
        else:
            q_node = add_node(("join", u_pos_nodes[nxt], u_neg_nodes[nxt]))
        f_node = add_node(("join", z_pos_nodes[i], add_node(("meet", z_neg_nodes[i], q_node))))
        top_conjuncts.append(f_node)

    for i in range(b):
        for j in range(i + 1, b):
            c_pp = add_node(("join", u_pos_nodes[i], u_pos_nodes[j]))
            c_pm = add_node(("join", u_pos_nodes[i], u_neg_nodes[j]))
            if leaf_p_only:
                c_mp = add_node(("join", u_neg_nodes[i], u_pos_nodes[j]))
                c_mm = add_node(("join", u_neg_nodes[i], u_neg_nodes[j]))
            else:
                c_mm = add_node(("invP", c_pp))
                c_mp = add_node(("invP", c_pm))
            top_conjuncts.extend((c_pp, c_pm, c_mp, c_mm))

    out = fold_dag("meet", top_conjuncts)
    return DagCircuit(cell.n, leaf_p_only, tuple(nodes), out)


def simplify_bot_top_constants(term: Term, top_val: int) -> Term:
    tag = term[0]
    if tag in ("var", "const"):
        return term
    if tag == "invP":
        sub = simplify_bot_top_constants(term[1], top_val)
        if sub[0] == "const" and sub[1] in (BOT, top_val):
            return sub
        return ("invP", sub)
    if tag == "meet":
        lhs = simplify_bot_top_constants(term[1], top_val)
        rhs = simplify_bot_top_constants(term[2], top_val)
        if (lhs[0] == "const" and lhs[1] == BOT) or (rhs[0] == "const" and rhs[1] == BOT):
            return ("const", BOT)
        if lhs[0] == "const" and lhs[1] == top_val:
            return rhs
        if rhs[0] == "const" and rhs[1] == top_val:
            return lhs
        return ("meet", lhs, rhs)
    if tag == "join":
        lhs = simplify_bot_top_constants(term[1], top_val)
        rhs = simplify_bot_top_constants(term[2], top_val)
        if (lhs[0] == "const" and lhs[1] == top_val) or (rhs[0] == "const" and rhs[1] == top_val):
            return ("const", top_val)
        if lhs[0] == "const" and lhs[1] == BOT:
            return rhs
        if rhs[0] == "const" and rhs[1] == BOT:
            return lhs
        return ("join", lhs, rhs)
    raise ValueError(f"Unknown term tag: {tag!r}")


def build_e_augmented_guard(cell: CellSpec, *, require_t0_safe: bool = True) -> Term:
    """Build Theorem H's e-augmented exact guard achieving optimal variable-leaf count."""
    if cell.b == 1:
        blk = cell.blocks[0]
        y_lits = [t_lit(idx, neg) for idx, neg in blk]
        yr1 = y_lits[0]
        pyr1 = t_lit(blk[0][0], not blk[0][1])
        if cell.h == 0:
            if len(blk) == 1 and not require_t0_safe:
                return t_join(yr1, t_const(NEUT))
            z_pos = fold_left_assoc("meet", y_lits)
            z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in blk])
            return t_join(z_pos, z_neg)
        e_e1 = fold_left_assoc("meet", [*(t_var(v) for v in cell.neutral_indices), t_const(NEUT)])
        e_e2 = fold_left_assoc("meet", [*(t_var(v) for v in cell.neutral_indices), t_const(NEUT)])
        g_neut = t_meet(t_join(e_e1, yr1), t_join(e_e2, pyr1))
        if len(blk) == 1:
            return g_neut
        z_pos = fold_left_assoc("meet", y_lits)
        z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in blk])
        return t_meet(t_join(z_pos, z_neg), g_neut)

    b = cell.b
    u_pos = [t_lit(cell.blocks[i][0][0], cell.blocks[i][0][1]) for i in range(b)]
    f_terms: list[Term] = []
    for i in range(b):
        blk = cell.blocks[i]
        z_pos = fold_left_assoc("meet", [t_lit(idx, neg) for idx, neg in blk])
        z_neg = fold_left_assoc("meet", [t_lit(idx, not neg) for idx, neg in blk])
        nxt = (i + 1) % b
        if cell.h >= 1 and i in (0, 1):
            e_e = fold_left_assoc(
                "meet", [*(t_var(v) for v in cell.neutral_indices), t_const(NEUT)]
            )
            q_i = t_join(e_e, u_pos[nxt])
        else:
            q_i = t_join(u_pos[nxt], t_const(NEUT))
        f_terms.append(t_join(z_pos, t_meet(z_neg, q_i)))

    dx_terms = [
        dx_term(u_pos[i], u_pos[j]) for i in range(b) for j in range(i + 1, b)
    ]
    return fold_left_assoc("meet", [*f_terms, *dx_terms])


def _ceil_log2(val: int) -> int:
    _require(val >= 1)
    return 0 if val == 1 else (val - 1).bit_length()


def check_benchmarks_t6_s02_and_theorem_h() -> dict[str, Any]:
    """Verify 21 executed optimal AST benchmarks, S02 uniform +4 depth, DAGs, and Theorem H."""
    benchmark_sigs: tuple[tuple[str, tuple[int, ...]], ...] = (
        ("(0,0,1,2)", (0, 0, 1, 2)),
        ("(0^6,1,2)", (0,) * 6 + (1, 2)),
        ("(0,0,1,2,3)", (0, 0, 1, 2, 3)),
        ("(0,0,1,-1,2,3)", (0, 0, 1, -1, 2, 3)),
        ("(0,0,0,1,2,3)", (0, 0, 0, 1, 2, 3)),
        ("(0^4,1,2,3)", (0,) * 4 + (1, 2, 3)),
        ("(0^5,1,2,3)", (0,) * 5 + (1, 2, 3)),
        ("(0^6,1,2,3)", (0,) * 6 + (1, 2, 3)),
        ("(0,0,1,2,3,4)", (0, 0, 1, 2, 3, 4)),
        ("(0,0,1,-1,2,3,4)", (0, 0, 1, -1, 2, 3, 4)),
        ("(0,0,0,1,2,3,4)", (0, 0, 0, 1, 2, 3, 4)),
        ("(0^4,1,2,3,4)", (0,) * 4 + (1, 2, 3, 4)),
        ("(0^5,1,2,3,4)", (0,) * 5 + (1, 2, 3, 4)),
        ("(0^6,1,2,3,4)", (0,) * 6 + (1, 2, 3, 4)),
        ("(0^7,1,2,3,4)", (0,) * 7 + (1, 2, 3, 4)),
        ("(0^11,1,2,3,4)", (0,) * 11 + (1, 2, 3, 4)),
        ("(0^12,1,2,3,4)", (0,) * 12 + (1, 2, 3, 4)),
        ("(0^4,1,2,3,4,5)", (0,) * 4 + (1, 2, 3, 4, 5)),
        ("(0^5,1,2,3,4,5)", (0,) * 5 + (1, 2, 3, 4, 5)),
        ("(0^6,1,2,3,4,5)", (0,) * 6 + (1, 2, 3, 4, 5)),
        ("(0^7,1,2,3,4,5)", (0,) * 7 + (1, 2, 3, 4, 5)),
    )

    rng_bench = random.Random(20261217 + 84)
    benchmark_rows: list[dict[str, Any]] = []
    spot_checks = 0
    for label, sig in benchmark_sigs:
        cell = parse_cell_sig(sig)
        term = build_optimal_guard(cell)
        lc = leaf_count(term)
        l_min = exact_min_leaves(cell)
        _require(lc == l_min)
        r24 = r24_leaf_formula(cell)
        g_star = gamma_star_leaf_formula(cell)

        tbl = get_carrier(cell.b)
        _require(eval_term_scalar(term, [BOT] * cell.n, tbl) == BOT)
        _require(eval_term_scalar(term, [NEUT] * cell.n, tbl) == NEUT)
        pts: list[list[int]] = [[NEUT] * cell.n]
        rep = [NEUT] * cell.n
        for bi, blk in enumerate(cell.blocks):
            a_val = 2 + 2 * bi
            for idx, neg in blk:
                rep[idx] = tbl.inv_p[a_val] if neg else a_val
        pts.append(rep)
        for v in range(cell.n):
            pert = list(rep)
            pert[v] = 2 if v in cell.neutral_indices else NEUT
            pts.append(pert)
        if cell.h >= 1:
            ds = [NEUT] * cell.n
            for v in cell.neutral_indices:
                ds[v] = 2
            pts.append(ds)
        while len(pts) < 2000:
            mode = len(pts) % 4
            if mode == 0:
                pts.append([rng_bench.choice(tbl.atoms) for _ in range(cell.n)])
            elif mode == 1:
                cand = list(rep)
                for v in cell.neutral_indices:
                    cand[v] = rng_bench.choice(tbl.atoms)
                pts.append(cand)
            elif mode == 2:
                cand = list(rep)
                for idx, neg in cell.blocks[1]:
                    cand[idx] = tbl.inv_p[2] if neg else 2
                pts.append(cand)
            else:
                cand = list(rep)
                for idx, _neg in cell.blocks[rng_bench.randrange(cell.b)]:
                    cand[idx] = NEUT
                pts.append(cand)

        cols = [[pts[r][c] for r in range(len(pts))] for c in range(cell.n)]
        _require(eval_term_batch(term, cols, tbl) == expected_guard_outputs_batch(cell, cols, tbl))
        spot_checks += len(pts)

        benchmark_rows.append(
            {
                "label": label,
                "b": cell.b,
                "h": cell.h,
                "m": cell.m,
                "n": cell.n,
                "r24_leaves": r24,
                "gamma_star_leaves": g_star,
                "exact_min_leaves": l_min,
                "constructed_leaves": lc,
                "exact": True,
            }
        )

    observed_leaves = {row["constructed_leaves"] for row in benchmark_rows}
    for req_l in (20, 27, 39, 41, 42, 44, 45, 67, 68, 69, 70, 71, 72, 74, 82, 84, 105, 107, 108, 109):
        _require(req_l in observed_leaves, f"Missing required benchmark leaf count {req_l}")

    # S02: Uniform additive +4 depth bound across 2 <= b <= 30, 0 <= h <= 100, 4 multiplicities + b = 1
    for h_pos in range(1, 101):
        _require((1 << _ceil_log2(h_pos + 1)) <= 2 * h_pos)

    s02_b_ge2_configs = 0
    for b in range(2, 31):
        mult_patterns = (
            (1,) * b,
            (2,) + (1,) * (b - 1),
            (2,) * b,
            (3, 2) + (1,) * (b - 2),
        )
        for h in range(0, 101):
            for c_tup in mult_patterns:
                m = sum(c_tup)
                n = h + m
                if b == 2:
                    l_min = 2 * n + 12 if h <= 5 else 2 * n + 11
                else:
                    l_min = 4 * b * b + 2 * (n - b) - eta_saving(b, h)
                _require(4 * b * (b - 1) + 8 * m + 32 * h <= 16 * l_min)
                s02_b_ge2_configs += 1

    s02_b1_configs = 0
    for h in range(0, 101):
        for c1 in range(1, 31):
            n = h + c1
            l_min = 2 * n if h == 0 else (2 * n + 2 if c1 == 1 else 2 * n + 4)
            if h == 0:
                d_ub = _ceil_log2(n) + 1
            elif c1 == 1:
                d_ub = _ceil_log2(h + 1) + 2
            else:
                d_ub = max(_ceil_log2(c1) + 1, _ceil_log2(h + 1) + 2) + 1
            _require(_ceil_log2(l_min) <= d_ub <= _ceil_log2(l_min) + 4)
            s02_b1_configs += 1

    # Construct actual Kraft-weighted ASTs on representative cells (including b=8, h=64) and assert depth <= ceilLog2(L_min) + 4
    kraft_ast_cases = 0
    for sig in (
        (1,),
        (0, 0, 1, 1, 1),
        (1, 2),
        (0, 0, 1, 2, 3),
        (0,) * 16 + (1, 2, 3, 4),
        (0,) * 64 + tuple(range(1, 9)),
    ):
        cell = parse_cell_sig(sig)
        t_k = (
            build_b1_guard(cell, balanced=True)
            if cell.b == 1
            else build_gamma_star(cell, kraft_weighted=True)
        )
        d_k = term_depth(t_k)
        d_lb = _ceil_log2(exact_min_leaves(cell))
        _require(d_lb <= d_k <= d_lb + 4, f"Kraft AST depth {d_k} exceeded {d_lb} + 4")
        kraft_ast_cases += 1

    # T6(2): DAG binary-gate counts & functional equivalence on 10 signatures
    dag_sigs: tuple[tuple[int, ...], ...] = (
        (1, 1, 1),
        (0, 0, 1),
        (0, 1, 1),
        (1, 2),
        (0, 1, 2),
        (1, -1, 2, 2),
        (0, 1, -1, 2),
        (1, 2, 3),
        (0, 1, 2, 3),
        (1, 2, 3, 4),
    )
    dag_records: list[dict[str, Any]] = []
    dag_words_per_variant = 0
    for sig in dag_sigs:
        cell = parse_cell_sig(sig)
        dag_int = build_dag_guard(cell, leaf_p_only=False)
        dag_leaf = build_dag_guard(cell, leaf_p_only=True)
        g_int = dag_int.binary_gate_count()
        g_leaf = dag_leaf.binary_gate_count()
        g_lb = max(cell.n - 1, cell.b**2)

        if cell.b == 1:
            c1 = cell.block_sizes[0]
            exp_int = cell.n if cell.h == 0 else (cell.n + 1 if c1 == 1 else cell.n + 3)
            exp_leaf = (2 * cell.n - 1) if cell.h == 0 else (cell.n + 2 if c1 == 1 else cell.n + c1 + 3)
            ref_term = build_b1_guard(cell)
        else:
            exp_int = 3 * (cell.b**2) + cell.n - 1
            exp_leaf = 4 * (cell.b**2) + cell.n + cell.m - 2 * cell.b - 1
            ref_term = build_gamma_star(cell)

        _require(g_int == exp_int and g_leaf == exp_leaf and g_lb <= g_int <= g_leaf)
        tbl = get_carrier(cell.b)
        cols = build_all_rk_columns(cell.b, cell.n)
        ref_out = eval_term_batch(ref_term, cols, tbl)
        _require(dag_int.eval_batch(cols, tbl) == ref_out)
        _require(dag_leaf.eval_batch(cols, tbl) == ref_out)
        dag_words_per_variant += len(ref_out)
        dag_records.append(
            {
                "sig": list(sig),
                "dag_lb": g_lb,
                "internal_p_gates": g_int,
                "leaf_p_gates": g_leaf,
                "rn_input_words": len(ref_out),
            }
        )

    _require(dag_words_per_variant == 10786)

    # T6(3a): {bot, top} constant-absorption elimination check
    rng_const = random.Random(20261217 + 603)
    tbl_c2 = get_carrier(2)
    cols_m2_3 = [list(col) for col in zip(*itertools.product(range(tbl_c2.size), repeat=3))]
    const_absorption_checks = 0
    atoms_pool = (
        t_var(0),
        t_var(1),
        t_var(2),
        t_inv(t_var(0)),
        t_const(BOT),
        t_const(tbl_c2.top),
    )
    for _ in range(300):
        cur = [rng_const.choice(atoms_pool) for _ in range(rng_const.randint(2, 8))]
        while len(cur) > 1:
            i = rng_const.randrange(len(cur) - 1)
            op = rng_const.choice(("meet", "join"))
            merged = (op, cur[i], cur[i + 1])
            if rng_const.randrange(3) == 0:
                merged = t_inv(merged)
            cur = [*cur[:i], merged, *cur[i + 2 :]]
        raw_t = cur[0]
        simp_t = simplify_bot_top_constants(raw_t, tbl_c2.top)
        _require(eval_term_batch(raw_t, cols_m2_3, tbl_c2) == eval_term_batch(simp_t, cols_m2_3, tbl_c2))
        _require(leaf_count(simp_t, count_constants=False) <= leaf_count(raw_t, count_constants=False))
        _require(leaf_count(simp_t, count_constants=True) <= leaf_count(raw_t, count_constants=True))
        if simp_t[0] != "const":
            _require(is_constant_free(simp_t))
        const_absorption_checks += 1

    # Theorem H + S04: b = 1 e-augmented branches across all 51 triples (154,791 R_k^n evaluations)
    # plus 1-var state closure on k = 1..4, and b >= 2 exact 4b^2 + 2n - 3b var leaves (3,068 evaluations)
    b1_e_triples = 0
    b1_e_rn_evals = 0
    b1_unsafe_single_cases = 0
    for k in (1, 2, 3):
        tbl_k = get_carrier(k)
        for h in range(0, 5):
            for c1 in range(1, 5):
                n = h + c1
                if (2 * k + 1) ** n > 50000:
                    continue
                c_part = [1 if idx % 2 == 0 else -1 for idx in range(c1)]
                cell = parse_cell_sig([0] * h + c_part)
                cols_k = build_all_rk_columns(k, n)
                exp_k = expected_guard_outputs_batch(cell, cols_k, tbl_k)

                safe_g = build_e_augmented_guard(cell, require_t0_safe=True)
                exp_safe_var = 2 if (h == 0 and c1 == 1) else (2 * n if (h == 0 or c1 == 1) else 2 * n + 2)
                exp_safe_tot = 2 * n if h == 0 else (2 * n + 2 if c1 == 1 else 2 * n + 4)
                _require(leaf_count(safe_g, count_constants=False) == exp_safe_var)
                _require(leaf_count(safe_g, count_constants=True) == exp_safe_tot)
                _require(eval_term_scalar(safe_g, [BOT] * n, tbl_k) == BOT)
                _require(eval_term_batch(safe_g, cols_k, tbl_k) == exp_k)
                b1_e_rn_evals += len(exp_k)
                b1_e_triples += 1

                if h == 0 and c1 == 1:
                    unsafe_g = build_e_augmented_guard(cell, require_t0_safe=False)
                    _require(leaf_count(unsafe_g, count_constants=False) == 1)
                    _require(leaf_count(unsafe_g, count_constants=True) == 2)
                    _require(eval_term_scalar(unsafe_g, [BOT], tbl_k) == NEUT)
                    _require(eval_term_batch(unsafe_g, cols_k, tbl_k) == exp_k)
                    b1_unsafe_single_cases += 1

    _require(b1_e_triples == 51 and b1_e_rn_evals == 154791 and b1_unsafe_single_cases == 3)

    # 1-variable {meet, join, P, e} state closure on (a_1, bot) across k = 1..4:
    # confirms (top, bot) is unreachable with <= 1 variable leaf, so T_0-safe b=1 e-guards need >= 2 var leaves.
    for k in range(1, 5):
        tbl_k = get_carrier(k)
        # States reachable using 0 variable leaves (constants e only) vs 1 variable leaf (x_0, Px_0, e)
        zero_var: set[tuple[int, int]] = {(NEUT, NEUT)}
        one_var: set[tuple[int, int]] = {(2, BOT), (3, BOT)}
        changed = True
        while changed:
            changed = False
            for u, v in list(one_var):
                p_pair = (tbl_k.inv_p[u], tbl_k.inv_p[v])
                if p_pair not in one_var:
                    one_var.add(p_pair)
                    changed = True
                for e_u, e_v in zero_var:
                    for nxt in (
                        (tbl_k.meet[u][e_u], tbl_k.meet[v][e_v]),
                        (tbl_k.join[u][e_u], tbl_k.join[v][e_v]),
                    ):
                        if nxt not in one_var:
                            one_var.add(nxt)
                            changed = True
        _require((tbl_k.top, BOT) not in one_var)

    # b >= 2 e-augmented guards (3,068 exhaustive R_k^n evaluations)
    cell_12 = parse_cell_sig((1, 2))
    e_guard_12 = build_e_augmented_guard(cell_12)
    _require(leaf_count(e_guard_12, count_constants=False) == 14)
    _require(leaf_count(e_guard_12, count_constants=True) == 16)
    b_ge2_e_evals = 0
    for k in (2, 3):
        tbl_k = get_carrier(k)
        _require(eval_term_scalar(e_guard_12, [BOT, BOT], tbl_k) == BOT)
        cols_k = build_all_rk_columns(k, 2)
        _require(
            eval_term_batch(e_guard_12, cols_k, tbl_k)
            == expected_guard_outputs_batch(cell_12, cols_k, tbl_k)
        )
        b_ge2_e_evals += len(cols_k[0])

    for sig_e in ((0, 1, 2), (1, 1, 2), (1, 2, 3), (0, 1, 2, 3)):
        c_e = parse_cell_sig(sig_e)
        t_e = build_e_augmented_guard(c_e)
        _require(leaf_count(t_e, count_constants=False) == 4 * (c_e.b**2) + 2 * c_e.n - 3 * c_e.b)
        _require(leaf_count(t_e, count_constants=True) == 4 * (c_e.b**2) + 2 * (c_e.n - c_e.b))
        tbl_e = get_carrier(c_e.b)
        _require(eval_term_scalar(t_e, [BOT] * c_e.n, tbl_e) == BOT)
        cols_e = build_all_rk_columns(c_e.b, c_e.n)
        _require(eval_term_batch(t_e, cols_e, tbl_e) == expected_guard_outputs_batch(c_e, cols_e, tbl_e))
        b_ge2_e_evals += len(cols_e[0])

    _require(b_ge2_e_evals == 3068)

    return {
        "executed_ast_benchmarks": benchmark_rows,
        "executed_ast_benchmark_count": len(benchmark_rows),
        "benchmark_spot_evaluations": spot_checks,
        "s02_uniform_depth_plus_4": {
            "b_ge2_configs_verified": s02_b_ge2_configs,
            "b1_configs_verified": s02_b1_configs,
            "kraft_ast_cases_verified": kraft_ast_cases,
            "additive_constant": 4,
        },
        "t6_dag_records": dag_records,
        "t6_dag_input_words_per_variant": dag_words_per_variant,
        "t6_dag_variants": 2,
        "t6_dag_total_word_evaluations": 2 * dag_words_per_variant,
        "t6_bot_top_absorption_checks": const_absorption_checks,
        "theorem_h_e_augmented": {
            "b1_grid_triples_verified": b1_e_triples,
            "b1_safe_rn_evaluations": b1_e_rn_evals,
            "b1_unsafe_single_even_cases": b1_unsafe_single_cases,
            "b1_one_var_state_closure_k_range": [1, 2, 3, 4],
            "b_ge2_12_variable_leaves": 14,
            "b_ge2_12_total_leaves": 16,
            "b_ge2_rn_evaluations": b_ge2_e_evals,
            "t0_safe": True,
        },
        "failures": 0,
    }


def run_all_verifications() -> dict[str, Any]:
    hasse_res = check_hasse_metric()
    b0_res = check_b0_impossibility()
    gstar_res = check_gamma_star_vs_r24()
    b1_res = check_b1_guards_and_dp()
    gemb_res = check_gamma_emb_and_admissible_e()
    thm_b_res = check_theorem_b_b2_large_h()
    thm_d_res = check_theorem_d_universal_embedding_and_kq()
    thm_efg_res = check_theorem_e_f_g()
    bench_t6_h_res = check_benchmarks_t6_s02_and_theorem_h()

    return {
        "schema_version": "2.0",
        "release": "odd-flat-guard-complexity",
        "companion_release": 28,
        "version": "1.0.0",
        "extends_release": {
            "number": 24,
            "repository": "ycmath/odd-flat-clone-counting",
            "version": "1.0.1",
            "doi": "10.5281/zenodo.25265560",
        },
        "status": "PASS",
        "headline_counts": {
            "hasse_subadditivity_checks": hasse_res["subadditivity_checks"],
            "b0_term_cases": b0_res["term_cases"],
            "b0_total_scalar_evaluations": b0_res["total_scalar_evaluations"],
            "gamma_star_exhaustive_cases": gstar_res["exhaustive_cases"],
            "gamma_star_rn_evaluations": gstar_res["exhaustive_rn_evaluations"],
            "b1_exhaustive_triples": b1_res["exhaustive_parameter_triples"],
            "b1_rn_evaluations": b1_res["exhaustive_rn_evaluations"],
            "guard_39_r3_5_evaluations": gemb_res["guard_39_00123_r3_5_evals"],
            "guard_39_r4_5_evaluations": gemb_res["guard_39_00123_r4_5_evals"],
            "guard_41_r3_6_evaluations": gemb_res["guard_41_001m123_r3_6_evals"],
            "gamma_emb_subset_x_e_checks": gemb_res["symbolic_subset_x_e_checks"],
            "gamma_emb_merged_pair_checks": gemb_res["merged_pair_checks"],
            "admissible_e_q4_h12_structured_and_seeded_inputs": gemb_res[
                "admissible_e_q4_h12_checks"
            ],
            "h3_conjunction_triples_le_7": gemb_res["h3_conjunction_triple_search"][
                "triples_leaf_sum_le_7"
            ],
            "h3_conjunction_triples_eq_7": gemb_res["h3_conjunction_triple_search"][
                "triples_leaf_sum_eq_7"
            ],
            "theorem_b_27_leaf_r2_8_words": thm_b_res["r2_8_total_words"],
            "theorem_b_c22_k2_checks": thm_b_res["c22_selector_pattern_checks"]["k=2"],
            "theorem_b_c22_k3_checks": thm_b_res["c22_selector_pattern_checks"]["k=3"],
            "theorem_d_symbolic_weak_w_checks": thm_d_res["symbolic_weak_w_checks_b3_to_6"],
            "theorem_d_merged_pair_checks": thm_d_res["merged_pair_checks_b3_to_8"],
            "theorem_e_k4_r4_6_words": thm_efg_res["k4_r4_6_total_inputs"],
            "theorem_f_enumerated_families": thm_efg_res["theorem_f_enumerated_families"],
            "theorem_f_threshold_pairs": thm_efg_res["theorem_f_threshold_pairs_checked"],
            "executed_ast_benchmark_count": bench_t6_h_res["executed_ast_benchmark_count"],
            "s02_depth_configs_verified": (
                bench_t6_h_res["s02_uniform_depth_plus_4"]["b_ge2_configs_verified"]
                + bench_t6_h_res["s02_uniform_depth_plus_4"]["b1_configs_verified"]
            ),
            "t6_dag_input_words_per_variant": bench_t6_h_res["t6_dag_input_words_per_variant"],
            "theorem_h_b1_e_rn_evaluations": bench_t6_h_res["theorem_h_e_augmented"][
                "b1_safe_rn_evaluations"
            ],
            "theorem_h_b_ge2_e_rn_evaluations": bench_t6_h_res["theorem_h_e_augmented"][
                "b_ge2_rn_evaluations"
            ],
            "kq_two_atom_checks": thm_d_res["kq_universal_embedding_corollary"][
                "total_two_atom_checks"
            ],
        },
        "hasse_metric": hasse_res,
        "b0_impossibility": b0_res,
        "gamma_star_vs_r24": gstar_res,
        "b1_exact_guards_and_dp": b1_res,
        "gamma_emb_and_admissible_e": gemb_res,
        "theorem_b_b2_large_h": thm_b_res,
        "theorem_d_universal_embedding": thm_d_res,
        "theorems_e_f_g": thm_efg_res,
        "benchmarks_t6_and_theorem_h": bench_t6_h_res,
    }


def serialize_report(report: dict[str, Any]) -> bytes:
    return (json.dumps(report, indent=2, ensure_ascii=True) + "\n").encode("utf-8")


# ---------------------------------------------------------------------------
# 7. F13 Hardened Destination Validation & Exclusive Atomic Write
# ---------------------------------------------------------------------------


def _raise_walk_error(exc: OSError) -> None:
    raise ValueError(
        f"Directory traversal failed during destination validation ({exc.__class__.__name__})"
    ) from exc


def _iter_repo_files(repo_root: Path) -> list[Path]:
    out: list[Path] = []
    lean_resolved = (repo_root / "lean").resolve()
    for dirpath, dirnames, filenames in os.walk(repo_root, onerror=_raise_walk_error):
        dirnames[:] = [
            d
            for d in dirnames
            if d != ".git" and not (d == ".lake" and Path(dirpath).resolve() == lean_resolved)
        ]
        dp = Path(dirpath)
        for fn in filenames:
            out.append(dp / fn)
    return out


def _ensure_strictly_outside_repo(raw_path: Path, repo_root: Path, label: str) -> Path:
    """Validate raw_path lies strictly outside repo_root and shares no os.path.samefile identity."""
    repo_resolved = repo_root.resolve(strict=True)
    expanded = raw_path.expanduser()
    resolved = expanded.resolve(strict=False)
    if resolved == repo_resolved or repo_resolved in resolved.parents:
        raise ValueError(f"{label} must lie strictly outside repository root: {raw_path}")
    for anc in (expanded, *expanded.parents, resolved, *resolved.parents):
        if anc.exists():
            if os.path.samefile(anc, repo_resolved):
                raise ValueError(f"{label} aliases repository root via filesystem link: {raw_path}")
    if expanded.exists() or resolved.exists():
        probe = expanded if expanded.exists() else resolved
        for rf in _iter_repo_files(repo_resolved):
            if os.path.samefile(probe, rf):
                rel = rf.relative_to(repo_resolved).as_posix()
                raise ValueError(f"{label} shares file identity with repository file {rel}")
    return resolved


def validate_out_destination(
    out_raw: Path,
    *,
    repo_root: Path = REPO_ROOT,
    check_only: bool = False,
) -> Path:
    """Allow ONLY unredirected data/guard_complexity_verification.json inside repo, or external paths (CP07)."""
    expanded = out_raw.expanduser()
    resolved = expanded.resolve(strict=False)
    if check_only:
        return resolved

    repo_resolved = repo_root.resolve(strict=True)
    expected_data_dir = repo_resolved / "data"
    expected_canonical = expected_data_dir / "guard_complexity_verification.json"
    raw_data_dir = repo_root / "data"
    raw_canonical = raw_data_dir / "guard_complexity_verification.json"

    # CP07: Verify neither data/ nor data/guard_complexity_verification.json is symlinked or redirected.
    if raw_data_dir.is_symlink() or expected_data_dir.is_symlink():
        raise ValueError("Canonical data/ directory must not be a symlink")
    if raw_data_dir.exists() or expected_data_dir.exists():
        if (
            not expected_data_dir.is_dir()
            or raw_data_dir.resolve(strict=True) != expected_data_dir
            or expected_data_dir.resolve(strict=True) != expected_data_dir
            or not os.path.samefile(raw_data_dir, expected_data_dir)
        ):
            raise ValueError("Canonical data/ directory is redirected outside its expected path")

    if raw_canonical.is_symlink() or expected_canonical.is_symlink():
        raise ValueError(
            "Canonical data/guard_complexity_verification.json must not be a symlink"
        )
    if raw_canonical.exists() or expected_canonical.exists():
        if (
            raw_canonical.resolve(strict=True) != expected_canonical
            or expected_canonical.resolve(strict=True) != expected_canonical
            or not os.path.samefile(raw_canonical, expected_canonical)
        ):
            raise ValueError(
                "Canonical data/guard_complexity_verification.json resolves away from expected path"
            )

    if resolved == expected_canonical:
        if expanded.is_symlink():
            raise ValueError("--out path to canonical ledger must not be a symlink")
        if expanded.exists() and expected_canonical.exists():
            if not os.path.samefile(expanded, expected_canonical):
                raise ValueError(
                    "--out path resolves to canonical ledger but differs in file identity"
                )
        if expected_canonical.exists():
            for rf in _iter_repo_files(repo_resolved):
                if rf != expected_canonical and os.path.samefile(expected_canonical, rf):
                    rel = rf.relative_to(repo_resolved).as_posix()
                    raise ValueError(
                        f"Canonical ledger shares os.path.samefile identity with repository file {rel}"
                    )
        return expected_canonical

    return _ensure_strictly_outside_repo(
        out_raw,
        repo_resolved,
        "--out (only canonical data/guard_complexity_verification.json is allowed inside repository)",
    )


def _atomic_write_exclusive(target: Path, payload: bytes) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(
        mode="wb",
        prefix=f".{target.name}.",
        suffix=".tmp",
        dir=str(target.parent),
        delete=False,
    ) as tf:
        tf.write(payload)
        tmp_path = Path(tf.name)
    try:
        os.replace(tmp_path, target)
    finally:
        if tmp_path.exists():
            tmp_path.unlink()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic verification suite for Companion Release 28 (odd-flat-guard-complexity)."
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_OUT,
        help="Output JSON path (only canonical data/guard_complexity_verification.json or external path).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Read-only check mode: recompute in memory and verify exact byte parity against --out.",
    )
    parser.add_argument(
        "--timing-out",
        type=Path,
        default=None,
        help="Optional external JSON file (strictly outside repo) receiving elapsed_sec.",
    )
    args = parser.parse_args(argv)

    if args.check and args.timing_out is not None:
        raise ValueError("--timing-out cannot be combined with --check")

    out_target = validate_out_destination(args.out, repo_root=REPO_ROOT, check_only=args.check)
    timing_target: Path | None = None
    if args.timing_out is not None:
        timing_target = _ensure_strictly_outside_repo(args.timing_out, REPO_ROOT, "--timing-out")
        if timing_target == out_target:
            raise ValueError("--out and --timing-out must not refer to the same file")
        if args.out.expanduser().exists() and args.timing_out.expanduser().exists():
            if os.path.samefile(args.out.expanduser(), args.timing_out.expanduser()):
                raise ValueError("--out and --timing-out share os.path.samefile identity")

    t0 = time.perf_counter()
    report = run_all_verifications()
    payload = serialize_report(report)
    elapsed = round(time.perf_counter() - t0, 3)
    digest = hashlib.sha256(payload).hexdigest()

    if args.check:
        if not out_target.is_file():
            raise FileNotFoundError(f"--check target does not exist: {out_target}")
        disk_bytes = out_target.read_bytes()
        if disk_bytes != payload:
            disk_sha = hashlib.sha256(disk_bytes).hexdigest()
            raise RuntimeError(
                f"--check byte-parity mismatch: disk={disk_sha} ({len(disk_bytes)} B) "
                f"!= recomputed={digest} ({len(payload)} B)"
            )
        print(
            f"[PASS] Verified byte-identical parity ({len(payload)} B, SHA-256={digest}, "
            f"elapsed={elapsed}s)"
        )
        return 0

    _atomic_write_exclusive(out_target, payload)
    if timing_target is not None:
        _atomic_write_exclusive(
            timing_target,
            (json.dumps({"elapsed_sec": elapsed}, indent=2) + "\n").encode("utf-8"),
        )

    print(
        f"[PASS] Wrote deterministic verification ledger ({len(payload)} B, "
        f"SHA-256={digest}, elapsed={elapsed}s)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
