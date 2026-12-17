# Raw-Leaf Formula Complexity of Exact Guards on Odd Flat Carriers

**Companion Release 28 (`v1.0.0`) of the Dual-Rail Carrier Program**

**Author:** Won Chul Yang — Independent Researcher — [ORCID 0009-0004-6447-2688](https://orcid.org/0009-0004-6447-2688) — `wcy0969@gmail.com`  
**Repository:** [`https://github.com/ycmath/odd-flat-guard-complexity`](https://github.com/ycmath/odd-flat-guard-complexity)  
**Extends:** Companion Release 24 ([`ycmath/odd-flat-clone-counting`](https://github.com/ycmath/odd-flat-clone-counting) `v1.0.1`, DOI [`10.5281/zenodo.25265560`](https://doi.org/10.5281/zenodo.25265560))  
**Licenses:** `Apache-2.0` (`LICENSE`, for Python verification scripts, Lean 4 formalization, tests, and JSON data) and `CC BY 4.0` (`LICENSE-text`, for the companion manuscript and documentation)

---

## Overview

Over the odd flat carrier algebra $(M_k, \wedge, \vee, P)$ ($k \ge 1$) of cardinality $2k + 3$ with carrier atoms $R_k = \{e, a_1, \bar{a}_1, \dots, a_k, \bar{a}_k\}$ ($|R_k| = 2k + 1$), every non-neutral orbit of the hyperoctahedral automorphism group $W_k = \mathbb{Z}_2^k \rtimes S_k$ on $R_k^n$ forms a cell $g \in \mathrm{Cell}(k, n)$ determined by:

- a neutral block $B \subseteq [n]$ of size $h = |B| \ge 0$, and
- a partition of the non-fixed support $C = [n] \setminus B$ of size $m = n - h \ge 1$ into $b \in \{1, \dots, \min(m, k)\}$ occupied orbit blocks $C_1, \dots, C_b$ of sizes $c_i = |C_i| \ge 1$ ($\sum_{i=1}^b c_i = m$), together with relative literal signs inside each block.

An **exact guard** for $g$ is a constant-free formula $t \in \mathrm{CloneTerm}(n)$ over $\{\wedge, \vee, P\}$ satisfying $t(z) = \top$ for $z \in g$, $t(z) = e$ whenever $z|_C = e^m$ (for every $z|_B \in R_k^h$), and $t(z) = \bot$ on all remaining tuples $z \in R_k^n$ (with $t(\bot^n) = \bot$ automatic by $T_0$-safety). Raw variable-leaf complexity $L_{\min}(k, g)$ counts each variable leaf with full syntactic multiplicity as $1$ and unary applications of $P$ as $0$.

Companion Release 24 (`10.5281/zenodo.25265560`, Proposition 3.3; recorded here as Proposition 2.6) established the general upper bound $L_{\mathrm{R24}}(g) = 4b^2 + 8(m - b) + \mathbf{1}_{h \ge 1}(4h + 2)$ and lower bounds $\max(n, 4b^2)$ ($b \ge 2$), determining $L_{\min}(k, g) = 4n^2$ solely in the all-distinct even regime $h = 0, b = m = n \ge 2$ ($k \ge n \ge 2$). This release determines the **complete** unrestricted raw-leaf complexity $L_{\min}(k, g)$ across every parameter tuple $(k, b, h, c_1, \dots, c_b)$ with $k \ge b \ge 1$ (**zero open raw-leaf windows**), proves full ambient-rank independence $L_{\min}(k, g) = L_{\min}(b, g)$, and establishes sharp formula-depth, circuit binary-gate, and adjoined-constant laws.

### Key Results

1. **Degenerate All-Neutral Impossibility ($b = 0$, Remark 2.7) & $P$-Normalization**: The all-neutral singleton $\{e^n\}$ ($b = 0, m = 0, h = n$) lies outside $\mathrm{Cell}(k, n)$ and admits no constant-free guard mapping $e^n \mapsto \top$ because every $t \in \mathrm{CloneTerm}(n)$ satisfies $t(e^n) = e \ne \top$ (and $\mathrm{CloneTerm}(0)$ is empty). Because $P$ is an involutive lattice automorphism of $M_k$, pushing $P$ to literals preserves `leafCount` and semantics identically.
2. **Cyclic-Selector Guard $\Gamma_*$ ($b \ge 2$, Proposition 4.2) & Opposite-Arm $b = 2, h \ge 6$ Guard (Theorem 5.2 [B])**: $\Gamma_*$ achieves $L_*(b, n) := 4b^2 + 2(n - b)$ raw variable leaves for all $b \ge 2$ and $h \ge 0$, saving $6(m - b) + 2h + 2$ leaves over $L_{\mathrm{R24}}(g)$ when $h \ge 1$ and $6(m - b)$ leaves when $h = 0$. This bound is exact for $h \in \{0, 1\}$ (Theorem 4.3 [T2]) and for $b = 2, 1 \le h \le 5$ (Theorem 4.4 [T3]). For $b = 2$ and $h \ge 6$, placing two neutral selectors on opposite arms of the second block join (Theorem 5.2 [B]) attains $2n + 11$ (e.g., $27$ leaves on $(0^6, 1, 2)$ vs. $28$ for $\Gamma_*$), matching the exact $h \le 5$ cutoff of Lemma 3.8 [L4].
3. **Universal Shifted-Clause Embedding $\Gamma_{\mathrm{univ}}(b, q)$ & Optimal Weak Families ($b \ge 3$, Theorems 4.6 [T4], 5.3 [D], 5.5 [E], 5.7 [F] & Corollary 5.4)**: While the strict single-atom embedding $\Gamma_{\mathrm{emb}}(b, q)$ ($3 \le q \le b, h \ge 2$, Theorem 4.6 [T4]) requires condition `(P1)` — whose exact minimum leaf cost $s_{\mathrm{strict}}(q, h)$ ($q \ge 3, h \ge 1$) hits $2h$ if and only if $h \ge q(q - 1)$ (Theorem 5.7 [F]) — replacing every nonadjacent $(+,+)$ clause of $D_X$ by the shifted factor $C_{p,r} = u_{p+1} \vee (Pu_{r+1} \wedge (u_p \vee u_r))$ yields $\Gamma_{\mathrm{univ}}(b, q)$ ($3 \le q \le b, h \ge 1$) of size $4b^2 + 2(m - b) + s_E - q$ (Theorem 5.3 [D]), requiring only the weak two-bottom condition `(W)` ($|\{r : E_r(z|_B) = \bot\}| \ge 2$ on $R_k^h \setminus \{e^h\}$). Consequently, for all $q \ge 4$ and $h \ge \binom{q}{2}$, the all-negative $K_q$ family (`kqFamily`) is weakly $q$-admissible of leaf count $2h$ (Corollary 5.4; $q = 3$ is excluded because $(a_1, a_1, Pa_1)$ produces only one $\bot$). For $b \ge 3$ and $h \ge 1$, combining $\Gamma_{\mathrm{univ}}(b, b)$ with signed-path and subdivided all-negative $K_4$ families achieves optimal weak cost $s_{\mathrm{weak}}(b, h) = 2h + b - \eta(b, h)$ (Theorem 5.5 [E]; while $h = 0$ is handled directly by $\Gamma_*$ in Theorem 4.3 [T2]), dropping the exact full-saving threshold for $4b^2 + 2n - 3b$ from quadratic $b(b - 1)$ to linear $h_0(3) = 6$ and $h_0(b) = b + 2$ ($b \ge 4$).
4. **Matching Structural-Induction & Row-Deletion Lower Bounds for Exact Guards (Propositions 3.1--3.2, Lemmas 3.3 & 3.5--3.14 [L0--L5, C1--C5], Corollary 3.4 [L1'])**:
   - **Class-size budget (Lemma 3.3 [L1] / Corollary 3.4 [L1'])**: For every constant-free exact guard $t \in \mathrm{CloneTerm}(n)$ for $g$, $B_1^{\mathrm{int}}(t) \ge 2c_1$ when $b = 1, c_1 \ge 2$ and $B_i(t) = B_i^{\mathrm{int}}(t) + 2e_i(t) \ge 2c_i + \max(2, 2e_i(t))$ when $b \ge 2$. This completely eliminates the historical block-size slack $\sum_{c_i \ge 2} (c_i - 2)$ between naive single-occurrence counting and the $2c_i$ per-block cost, and fixes the block-multiplicity dependence relative to the singleton-block baseline ($c_1 = \dots = c_b = 1$) to $2(m - b) + 2\,\mathbf{1}_{b = 1,\; h \ge 1,\; m \ge 2}$ (i.e., $2(m - b)$ for all $b \ge 2$ and for $b = 1, h = 0$, plus the $+2$ mixed single-block transition penalty when $b = 1, h \ge 1$ passes from $c_1 = 1$ to $c_1 = m \ge 2$, illustrated by $L_{\min}((0, 1)) = 6$ versus $L_{\min}((0, 1, 1)) = 10$).
   - **$b = 1$ neutral budget (Lemma 3.6 [L2])**: For every exact guard at $b = 1, h \ge 1$, $B_B(t) = a_B(t) + 2e_1(t) \ge 2h + 4$, yielding exact optima $2n$ ($h = 0$), $2n + 2$ ($h \ge 1, c_1 = 1$), and $2n + 4$ ($h \ge 1, c_1 \ge 2$) (Theorem 4.1 [T1]).
   - **Neutral-block budgets & single-row deletion ($b \ge 2, h \ge 1$)**: For every exact guard, combines the linear bound $a_B + e_B \ge 2h$ (Lemma 3.7 [L3]), the sharp outer $e_B$-clash bound $B_B \ge 2h + 3 + \mathbf{1}_{h \le 5}$ (Lemma 3.8 [L4]), the signed-multigraph component bound $L_{\min} \ge L_*(b, n) - (h - 1)$ (Lemma 3.9 [L5]), and target pruning plus neutral single-row deletion lifting the signed-component bound from $h + 1$ to $h + 2$ whenever $h \ge b$ (Lemmas 3.10--3.14 [C1--C5], closing $(b, h) = (3, 3)$ at $2n + 29$ and matching every case of Theorem 5.5 [E]).
5. **Rank Independence, Uniform $+4$ Depth, Circuit Size, & Separately Attained $e$-Augmented Minima (Theorems 5.8 [G], 6.2 [T6], 6.4 [H], Remarks 6.3 & 6.5)**:
   - **Ambient-rank independence (Theorem 5.8 [G])**: $L_{\min}(k, g) = L_{\min}(b, g)$ for every $k \ge b \ge 1$, even though individual exact guards need not persist at higher rank (e.g., $G_{(0,1)} \vee G_{(1,2)}$ is exact on $R_1^2$ and fails on $8/25$ words of $R_2^2$) and no lattice retraction $M_{b+1} \to M_b$ fixes $M_b$ pointwise.
   - **Formula depth (Theorem 6.2(i) [T6])**: Uniform Kraft-weighted meet binary-gate depth bound $\lceil \log_2 L_{\min}(k, g) \rceil \le D_{\min}(k, g) \le \lceil \log_2 L_{\min}(k, g) \rceil + 4$ for all $n \ge 1$ (so $D_{\min}(k, g) = \Theta(\log n)$ for $n \ge 2$).
   - **Circuit (DAG) binary-gate size (Theorem 6.2(ii) [T6])**: $S_{\mathrm{DAG}}(k, g) \ge \max(n - 1, b^2)$ for all $b \ge 1$; for $b \ge 2, h \ge 0$, $S_{\mathrm{DAG}}(k, g) \le 3b^2 + n - 1$ (unrestricted internal $P$) and $S_{\mathrm{DAG}}^{\mathrm{leaf-}P}(k, g) \le 4b^2 + n + m - 2b - 1$ (leaf-only $P$); for $b = 1$, $S_{\mathrm{DAG}} \le n, n + 1, n + 3$ and $S_{\mathrm{DAG}}^{\mathrm{leaf-}P} \le 2n - 1, n + 2, n + c_1 + 3$ across $(h = 0)$, $(h \ge 1, c_1 = 1)$, and $(h \ge 1, c_1 \ge 2)$.
   - **Adjoined constants & exact $e$-complexity (Theorem 6.2(iii) [T6], Theorem 6.4 [H], Remarks 6.3 & 6.5)**: Adjoining $\{\bot, \top\}$ preserves every attainable variable-leaf and total-leaf threshold ($L_{\min}(k, g)$). Adjoining $e$ yields the exact minima $L_{e,\mathrm{var}}(k, g)$ and $L_{e,\mathrm{tot}}(k, g)$ tabulated below. For $b \ge 2$, the $e$-augmented $\Gamma_*$ guard attains $L_{e,\mathrm{var}} = 4b^2 + 2n - 3b$ with $4b^2 + 2(n - b)$ total leaves, while the constant-free optimal guard attains $L_{e,\mathrm{tot}} = L_{\min}(k, g)$; these two minima are attained **separately** rather than simultaneously in general (Remark 6.5: on $(0^6, 1, 2)$, $e$-augmented $\Gamma_*$ gives $(26, 28)$ and the constant-free optimum gives $(27, 27)$, whereas simultaneous $(26, 27)$ is impossible because $26 \ge 16 + s_{\mathrm{var}} + q - 2p \ge 26$ forces $q = p = 2$, whence Lemma 3.13 [C4] gives $\ell_1, \ell_2 \ge 7$ and $L_{\mathrm{tot}} \ge 16 + (\ell_1 - 1) + (\ell_2 - 1) \ge 28$).

---

## Complete Raw-Leaf Classification (Theorem 5.6 [A])

Here $n = h + m$, $m = \sum_{i=1}^b c_i \ge 1$, $1 \le b \le \min(m, k)$, and $L_* := 4b^2 + 2(n - b)$. For $b \ge 3$, $\eta(b, 0) = 0$, $\eta(b, h) = h - 1$ ($1 \le h < b$), $\eta(b, h) = h - 2$ ($b \le h \le b + 1$), $\eta(3, 5) = 2$, and $\eta(b, h) = b$ otherwise, so the exact full-saving threshold for $L_{\min}(k, g) = 4b^2 + 2n - 3b$ is $h_0(3) = 6$ and $h_0(b) = b + 2$ ($b \ge 4$). Every parameter window is exact and independent of $k \ge b$.

| Regime | Baseline $L_{\mathrm{R24}}(g)$ (Prop. 2.6) | $\Gamma_*$ (Prop. 4.2) | Exact $L_{\min}(k, g)$ | Reference |
| --- | --- | --- | --- | --- |
| $b = 1,\; h = 0$ | $8n - 4$ | --- | $2n$ | **Thm. 4.1 [T1]** |
| $b = 1,\; h \ge 1,\; c_1 = 1$ | $4n + 2$ | --- | $2n + 2$ | **Thm. 4.1 [T1]** |
| $b = 1,\; h \ge 1,\; c_1 \ge 2$ | $8c_1 + 4h - 2$ | --- | $2n + 4$ | **Thm. 4.1 [T1]** |
| $b = 2,\; h = 0$ | $8m$ | $2n + 12$ | $2n + 12$ | **Thm. 4.3 [T2]** |
| $b = 2,\; 1 \le h \le 5$ | $8m + 4h + 2$ | $2n + 12$ | $2n + 12$ | **Thm. 4.4 [T3]** |
| $b = 2,\; h \ge 6$ | $8m + 4h + 2$ | $2n + 12$ | $2n + 11$ | **Thm. 5.2 [B]** |
| $b \ge 3,\; h = 0$ | $4b^2 + 8(m - b)$ | $L_*$ | $L_*$ | **Thm. 4.3 [T2]** |
| $b \ge 3,\; h = 1$ | $4b^2 + 8(m - b) + 6$ | $L_*$ | $L_*$ | **Thm. 4.3 [T2]** |
| $b \ge 3,\; 2 \le h < b$ | $4b^2 + 8(m - b) + 4h + 2$ | $L_*$ | $L_* - (h - 1)$ | **Thm. 5.6 [A]** |
| $b \ge 3,\; b \le h \le b + 1$ | $4b^2 + 8(m - b) + 4h + 2$ | $L_*$ | $L_* - (h - 2)$ | **Thm. 5.6 [A]** |
| $b = 3,\; h = 5$ | $8m + 34$ | $2n + 30$ | $2n + 28$ | **Thm. 4.8 [T5]** |
| $b = 3,\; h \ge 6$ | $8m + 4h + 14$ | $2n + 30$ | $2n + 27$ | **Thm. 5.6 [A]** |
| $b \ge 4,\; h \ge b + 2$ | $4b^2 + 8(m - b) + 4h + 2$ | $L_*$ | $4b^2 + 2n - 3b$ | **Thm. 5.6 [A]** |

### Exact Complexity with Adjoined Neutral Constant $e$ (Theorem 6.4 [H])

For $b \ge 2$, $L_{e,\mathrm{var}}(k, g)$ and $L_{e,\mathrm{tot}}(k, g)$ are attained **separately** by $T_0$-safe witnesses ($e$-augmented $\Gamma_*$ with $4b^2 + 2(n - b)$ total leaves for $L_{e,\mathrm{var}}$, and the constant-free optimal guard of Theorem 5.6 [A] for $L_{e,\mathrm{tot}}$; Remark 6.5).

| Regime | Exact $L_{e,\mathrm{var}}(k, g)$ | Exact $L_{e,\mathrm{tot}}(k, g)$ | $T_0$-Safe Witness |
| --- | --- | --- | --- |
| $b \ge 2,\; h \ge 0$ | $4b^2 + 2n - 3b$ | $L_{\min}(k, g)$ | Yes (separate; e.g. `(14, 16)` on `(1, 2)`, `(26, 28)` vs. `(27, 27)` on `(0^6, 1, 2)`) |
| $b = 1,\; h = 0,\; c_1 = 1$ | $1$ (`2` if $T_0$-safe) | $2$ | $y_0 \vee Py_0$ for $T_0$-safe ($y_0 \vee e$ maps $\bot \mapsto e$) |
| $b = 1,\; h = 0,\; c_1 \ge 2$ | $2n$ | $2n$ | Yes ($Z \vee PZ$) |
| $b = 1,\; h \ge 1,\; c_1 = 1$ | $2n$ | $2n + 2$ | Yes (Thm. 6.2(iii)(b) [T6]) |
| $b = 1,\; h \ge 1,\; c_1 \ge 2$ | $2n + 2$ | $2n + 4$ | Yes (Thm. 6.2(iii)(b) [T6]) |

### Representative Numerical Benchmarks (28 Signatures)

All `28` rows below are formula-derived from Theorem 5.6 [A] (valid for every $k \ge b$). The `21` rows with $b \ge 2, h \ge 2$ correspond one-to-one with the constructed and spot-evaluated optimal AST guards in `executed_ast_benchmarks` inside `data/guard_complexity_verification.json`, while the remaining `7` rows (`5` with $b = 1$ and `2` with $b = 2, h = 0$) are covered by the exhaustive $b = 1$ and $\Gamma_*$ verification suites.

| Cell Signature | $(b, h, m, n)$ | $L_{\mathrm{R24}}$ | $\Gamma_*$ | Exact $L_{\min}$ | Saving vs. $\Gamma_*$ |
| --- | --- | --- | --- | --- | --- |
| `(1)` | $(1, 0, 1, 1)$ | `4` | --- | `2` | --- |
| `(1, 1, 1)` | $(1, 0, 3, 3)$ | `20` | --- | `6` | --- |
| `(0, 1)` | $(1, 1, 1, 2)$ | `10` | --- | `6` | --- |
| `(0, 0, 1)` | $(1, 2, 1, 3)$ | `14` | --- | `8` | --- |
| `(0, 1, 1)` | $(1, 1, 2, 3)$ | `18` | --- | `10` | --- |
| `(1, 2)` | $(2, 0, 2, 2)$ | `16` | `16` | `16` | `0` |
| `(1, 1, 2)` | $(2, 0, 3, 3)$ | `24` | `18` | `18` | `0` |
| `(0, 0, 1, 2)` | $(2, 2, 2, 4)$ | `26` | `20` | `20` | `0` |
| `(0^6, 1, 2)` | $(2, 6, 2, 8)$ | `42` | `28` | `27` | `1` |
| `(0, 0, 1, 2, 3)` | $(3, 2, 3, 5)$ | `46` | `40` | `39` | `1` |
| `(0, 0, 1, -1, 2, 3)` | $(3, 2, 4, 6)$ | `54` | `42` | `41` | `1` |
| `(0^3, 1, 2, 3)` | $(3, 3, 3, 6)$ | `50` | `42` | `41` | `1` |
| `(0^4, 1, 2, 3)` | $(3, 4, 3, 7)$ | `54` | `44` | `42` | `2` |
| `(0^5, 1, 2, 3)` | $(3, 5, 3, 8)$ | `58` | `46` | `44` | `2` |
| `(0^6, 1, 2, 3)` | $(3, 6, 3, 9)$ | `62` | `48` | `45` | `3` |
| `(0^2, 1, 2, 3, 4)` | $(4, 2, 4, 6)$ | `74` | `68` | `67` | `1` |
| `(0^2, 1, -1, 2, 3, 4)` | $(4, 2, 5, 7)$ | `82` | `70` | `69` | `1` |
| `(0^3, 1, 2, 3, 4)` | $(4, 3, 4, 7)$ | `78` | `70` | `68` | `2` |
| `(0^4, 1, 2, 3, 4)` | $(4, 4, 4, 8)$ | `82` | `72` | `70` | `2` |
| `(0^5, 1, 2, 3, 4)` | $(4, 5, 4, 9)$ | `86` | `74` | `71` | `3` |
| `(0^6, 1, 2, 3, 4)` | $(4, 6, 4, 10)$ | `90` | `76` | `72` | `4` |
| `(0^7, 1, 2, 3, 4)` | $(4, 7, 4, 11)$ | `94` | `78` | `74` | `4` |
| `(0^11, 1, 2, 3, 4)` | $(4, 11, 4, 15)$ | `110` | `86` | `82` | `4` |
| `(0^12, 1, 2, 3, 4)` | $(4, 12, 4, 16)$ | `114` | `88` | `84` | `4` |
| `(0^4, 1, 2, 3, 4, 5)` | $(5, 4, 5, 9)$ | `118` | `108` | `105` | `3` |
| `(0^5, 1, 2, 3, 4, 5)` | $(5, 5, 5, 10)$ | `122` | `110` | `107` | `3` |
| `(0^6, 1, 2, 3, 4, 5)` | $(5, 6, 5, 11)$ | `126` | `112` | `108` | `4` |
| `(0^7, 1, 2, 3, 4, 5)` | $(5, 7, 5, 12)$ | `130` | `114` | `109` | `5` |

---

## Remaining Open Problems (Section 7)

With raw-leaf formula complexity completely resolved in both $\mathrm{CloneTerm}(n)$ (Theorem 5.6 [A]) and $\{\wedge, \vee, P, e\}$ (Theorem 6.4 [H]) together with full ambient-rank independence (Theorem 5.8 [G]), three natural questions remain open (Open Problems 7.1--7.3 of the manuscript):

1. **Exact circuit binary-gate complexity (Open Problem 7.1)**: Closing the constant-factor gap between $\max(n - 1, b^2)$ and $3b^2 + n - 1$ for $S_{\mathrm{DAG}}(k, g)$ (and $4b^2 + n + m - 2b - 1$ for $S_{\mathrm{DAG}}^{\mathrm{leaf-}P}(k, g)$) for $b \ge 2$, as well as exact circuit constants at $b = 1$.
2. **Optimal additive formula-depth constant (Open Problem 7.2)**: Determining the least absolute constant $C_{\mathrm{depth}} \in \{0, 1, 2, 3, 4\}$ (or exact $D_{\min}(k, g)$) in $\lceil \log_2 L_{\min}(k, g) \rceil \le D_{\min}(k, g) \le \lceil \log_2 L_{\min}(k, g) \rceil + C_{\mathrm{depth}}$.
3. **General multi-cell clone operations (Open Problem 7.3)**: Determining exact raw-leaf formula and circuit complexity for general $W_k$-equivariant operations in the constant-free clone on $(M_k, \wedge, \vee, P)$.

---

## Machine Verification (Lean 4 `v4.35.0`)

`lean/` contains the standalone, dependency-free Lean 4 package `OddFlatGuardComplexity` (toolchain `leanprover/lean4:v4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, zero `mathlib`, `"packages": []` in `lake-manifest.json`, `12` submodules + root `OddFlatGuardComplexity.lean` = `13` `.lean` files, `18,968` lines total). It reuses the carrier, detector, cell, and exact-guard definitions of Companion Release 24 (`v1.0.1`, `10.5281/zenodo.25265560`) and adds `eval_all_top`, `Mk.swapBounds`, and `hasseDist_swap_bounds` in `Carrier`; Release 24's original `compactGuard` resides in Release 24 `v1.0.1` (`CyclicGuard.lean`) and general hyperoctahedral equivariance in Release 24 `v1.0.1` (`Equivariance.lean`), while Release 28 proves the Proposition 2.6 baseline constructively via `padLeaves` and `r24_baseline_proposition` in `MainTheorems`.

`lean/check_axioms.py` (schema `2.0`, `lean/axioms_summary.json` and `lean/AXIOMS_REPORT.txt`) audits every constant originating from the `12` submodules and root across three nested populations:

- **`4,841` total package declarations (`3,583` theorems)** (all package constants, including private and compiler-generated helpers): `[]`: `1,600`, `[propext]`: `611`, `[Quot.sound]`: `2`, `[propext, Quot.sound]`: `2,628`.
- **`1,346` non-internal declarations (`730` theorems)** (`!isPrivateName && !Name.isInternal`): `[]`: `812`, `[propext]`: `256`, `[Quot.sound]`: `1`, `[propext, Quot.sound]`: `277`.
- **`821` curated public declarations (`419` theorems)** (presentation subset excluding compiler-generated `eq_`/`match_`/`proof_`/`_cstage`/`_rarg` helpers): `[]`: `410`, `[propext]`: `160`, `[Quot.sound]`: `1`, `[propext, Quot.sound]`: `250` (and across the `419` curated theorems: `[]`: `86`, `[propext]`: `121`, `[Quot.sound]`: `1`, `[propext, Quot.sound]`: `211`).
- **Kernel soundness & reachability**: `0` forbidden axioms under `{propext, Quot.sound}` (`0` `sorryAx`, `0` `Classical.choice`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`), `0` `unsafe`, `0` `opaque`, `0` custom `axiom`, `0` `extern`, `0` `implemented_by`, and **`3,859` reachable package declarations** traversed across types and theorem proof bodies via `getUsedConstantsAsSet` with **`0` logically reachable `partial` declarations** (`67` compiler-generated `._unsafe_rec` helpers carry the partial flag, with `0` source `partial` tokens); **`95` mapped theorem entries** (`all_mapped_are_theorems: true`) and **`17` supporting invariants** (including public `ClassInv`, `class_budget_inv`, `qCost`, `LinInv`, `lin_inv_all`, `B1Inv`, `b1_inv_all`, `countNe_le_pureW`, `SelectorBehaviour`, `BConj`, `AdmissibleE`, `WeakSelectorBehaviour`, `WeakAdmissibleE`, `IsPruned`, and `PinUFInv`). One tactic-level `set_option maxHeartbeats 400000` is used on `rows_small_q_obstruction` as a standard elaboration resource budget.

| Lean Submodule | Total Decls | Non-Internal | Curated Public | Curated Theorems | Scope |
| --- | --- | --- | --- | --- | --- |
| `OddFlatGuardComplexity.Carrier` | `270` | `186` | `151` | `84` | `Mk`, `Mk.swapBounds`, `CloneTerm`, `evalTerm`, `eval_all_top`, `hasseDist` subadditivity & swap bounds |
| `OddFlatGuardComplexity.Detectors` | `242` | `135` | `66` | `56` | `leafCount`, `dxTerm` ($D_X$), and pairwise orbit detection |
| `OddFlatGuardComplexity.Cells` | `216` | `98` | `72` | `34` | `Cell`, support/neutral blocks, `disjointSupport` |
| `OddFlatGuardComplexity.Guards` | `31` | `25` | `17` | `14` | `IsExactGuardFor`, `r24LeafCount_formula`, $b = 0$ impossibility (`no_exact_guard_all_neut`) |
| `OddFlatGuardComplexity.NNF` | `244` | `149` | `83` | `31` | $P$-normalized `NNFTerm`, event counters, `bCls_eq`, Propositions 3.1 & 3.2 (incl. pruned cross-class) |
| `OddFlatGuardComplexity.ClassBudget` | `178` | `18` | `12` | `8` | `ClassInv`, Lemma 3.3 [L1] & Corollary 3.4 [L1'] ($B_i$ class-size budget, incl. pruned bound) |
| `OddFlatGuardComplexity.NeutralBudget` | `789` | `60` | `23` | `9` | `pureData`, `B1Inv`, `qCost`, `LinInv`, Lemmas 3.5--3.9 [L0, L2, L3, L4 ($h \le 5$ clash), L5 (multigraph)] |
| `OddFlatGuardComplexity.UpperBounds` | `456` | `93` | `55` | `29` | T1 guards, $\Gamma_*$ (Prop. 4.2) & savings, `SelectorBehaviour`/`BConj`, T4 $\Gamma_{\mathrm{emb}}(b, q)$ & 5 `AdmissibleE` families |
| `OddFlatGuardComplexity.MainTheorems` | `145` | `29` | `19` | `17` | `padLeaves` & Prop. 2.6 baseline, Theorems 4.1 [T1], 4.3 [T2], 4.4 [T3], and 4.8 [T5] |
| `OddFlatGuardComplexity.Secondary` | `951` | `315` | `204` | `72` | Theorem 6.2 [T6] (`kraft_weighted_meet` $+4$ depth, internal-$P$ & leaf-$P$ DAG bounds, `ExactExt`/`ExtTerm` $\{\bot, \top\}$ elimination & `ETerm` $\{e\}$ bounds) |
| `OddFlatGuardComplexity.CompleteClassification` | `1,184` | `220` | `111` | `62` | Lemmas 3.10--3.14 [C1--C5], `eta`, `exactMinLeaves`, Theorems 5.2 [B], 5.3 [D] ($\Gamma_{\mathrm{univ}}$), Cor. 5.4 (`kqFamily`), 5.5 [E], 5.6 [A], 5.7 [F], and 5.8 [G] |
| `OddFlatGuardComplexity.NeutralExact` | `135` | `18` | `8` | `3` | `improved_neutral_budget_eterm` & Theorem 6.4 [H] exact separately attained `ETerm` minima over $\{\wedge, \vee, P, e\}$ |
| **Total (`12` submodules)** | **`4,841`** | **`1,346`** | **`821`** | **`419`** | **Zero forbidden axioms (`{propext, Quot.sound}` only, `0` `Classical.choice`, `95` mapped theorems)** |

---

## Finite Computational Verification (`src/` & `data/`)

`src/verify_guard_complexity.py` (pure Python 3 stdlib, deterministic, zero timing/host fields) emits and verifies `data/guard_complexity_verification.json` (schema `2.0`, status `PASS`):

- **Hasse metric & $b = 0$**: `276` pair, `2,528` triangle, and `48,456` meet/join subadditivity checks (`k = 1..4`); `80` degenerate $b = 0$ term cases (`160` scalar evaluations confirming $t(e^n) = e$ and $t(\bot^n) = \bot$).
- **$\Gamma_*$ (Proposition 4.2) vs. $L_{\mathrm{R24}}$ (Proposition 2.6)**: `120` formula-grid savings cases + `28` exhaustive $R_k^n \cup \{\bot^n\}$ cases (`57,140` $R_k^n$ evaluations, including disjoint support `(a_1, e, e) -> e`).
- **$b = 1$ (Theorem 4.1 [T1]) & exact DP**: All `51` parameter triples $(k, h, c_1)$ on the grid $k \in \{1, 2, 3\}$, $0 \le h \le 4$, $1 \le c_1 \le 4$ with $|R_k|^n \le 50{,}000$ (`154,791` exhaustive $R_k^n$ evaluations + $\bot^n$) + exact $k = 1$ bottom-up DP confirming `(1) -> 2`, `(1,1) -> 4`, `(1,1,1) -> 6`, `(0,1) -> 6`, `(0,0,1) -> 8`.
- **Strict $\Gamma_{\mathrm{emb}}(b, q)$ & `AdmissibleE` (Theorem 4.6 [T4])**: Exhaustive `39`-leaf `(0,0,1,2,3)` on $R_3^5$ (`16,807`) and $R_4^5$ (`59,049`) and `41`-leaf `(0,0,1,-1,2,3)` on $R_3^6$ (`117,649`); `197,328` symbolic subset-by-$E$ checks and `42,000` merged-pair checks across $3 \le q \le b \le 8$; exhaustive $R_2^h$ checks for $q = 3, h = 2..6$ (`25` to `15,625`) plus `50,005` structured/seeded inputs (`5 + 50,000`) for $q = 4, h = 12$; exhaustive $h = 3$ conjunction-triple search on $R_2^3 \setminus \{e^3\}$ (`63` conjunctions, `53,289` triples with $s_E \le 7$, `29,448` with $s_E = 7$, `0` weak and `0` strict, confirming Theorem 5.5 [E] at $q = h = 3$).
- **Complete classification (Theorems 5.2 [B], 5.3 [D], 5.5 [E], 5.7 [F], 5.8 [G] & Corollary 5.4)**:
  - **Theorem 5.2 [B]**: Exhaustive verification of the `27`-leaf `(0^6, 1, 2)` guard across all `390,625` words of $R_2^8$ via `17`-state neutral compression (`425` AST evaluations; histogram `374,992` $\bot$, `8` $\top$, `15,625` $e$), plus $c = (2, 2), h = 6$ checks (`10,625` at $k = 2$ and `55,223` at $k = 3$) and $m = 2, h \in \{7, 8\}$ checks (`29` and `31` leaves).
  - **Theorem 5.3 [D] & Corollary 5.4**: `21` $\Gamma_{\mathrm{univ}}(b, q)$ AST $(b, q)$ pairs, `167,368` symbolic weak-`(W)` checks ($3 \le b \le 6$), `21,000` merged-pair checks ($3 \le b \le 8$), and `187,812` all-negative $K_b$ two-atom checks ($b = 4..8$) confirming `0` failures on $\Gamma_{\mathrm{univ}}$ (versus `180` failures — `20, 55, 105` at $b = 4, 5, 7$ — on historical $\Gamma_{\mathrm{emb}}$).
  - **Theorems 5.5 [E], 5.7 [F], 5.8 [G]**: `45` $(q, h)$ weak-family grid pairs (`34,105` exhaustive $R_k^h$ evaluations plus `10,095` additional structured/seeded $R_3^h$ evaluations at $h \in \{8, 9\}$) plus all `531,441` ($9^6$) words of $R_4^6$ for all-negative $K_4$ (non-fixed counts `[508,545, 22,464, 432, 0]`); `59,122` enumerated unordered families and `1,500` threshold pairs for Theorem 5.7 [F]; and Theorem 5.8 [G] rank-lifting witness $G_{(0,1)} \vee G_{(1,2)}$ (`0` failures on `9` words of $R_1^2$, `8` fresh-orbit failures on `25` words of $R_2^2$).
- **Executed benchmarks, Theorem 6.2 [T6], & Theorem 6.4 [H]**: `21` constructed optimal AST benchmark guards (`42,000` spot evaluations matching Theorem 5.6 [A]); `14,746` Kraft-weighted $+4$ depth configurations (`11,716` for $b \ge 2$, `3,030` for $b = 1$, plus `6` built Kraft ASTs); `10` internal-$P$ and leaf-$P$ DAG signatures (`10,786` input words per DAG variant, `21,572` total); `300` $\{\bot, \top\}$ absorption checks; `51` $b = 1$ safe $e$-guard triples (`154,791` safe-guard $R_k^n$ evaluations plus `15` additional unsafe-unary $R_k^1$ evaluations across the `3` single-even $y_0 \vee e$ cases); and `3,068` $b \ge 2$ $e$-guard $R_k^n$ evaluations (`14` var / `16` total leaves on `(1, 2)`, $T_0$-safe).

| Pinned Artifact | Size | SHA-256 |
| --- | --- | --- |
| `paper/odd_flat_guard_complexity_v1_0.pdf` | `682,010` B (`49` A4 pp.) | `c535e31d0a377e1b6ca5361cfd38b978a25296543f1a700b877d8926fc91e8ce` |
| `data/guard_complexity_verification.json` | `15,232` B | `205dc2fbccaa835bdc3778c3105c529153be506484308bf0a8018f1f7581d360` |
| `lean/axioms_summary.json` | `12,899` B | `e91173e320f3c9f595949cfa203a7cf5e5c96d03adee6a5ac91248ca10a3b966` |
| `lean/AXIOMS_REPORT.txt` | `39,935` B (`588` lines) | `df30b42aa2526c147bbf4fe391b9a53e89097eed4fc95e6c8d3388f226ffdb15` |

---

## Reproduction Commands

Run from the repository root (requires Lean `v4.35.0` via `elan`, Python $\ge 3.10$, and TeX Live / Poppler utilities for PDF build & inspection):

```bash
# 1. Build standalone core-only Lean 4 formalization and verify kernel axiom profile
#    (--check compares semantic JSON portably across platforms; add --strict-bytes for LF byte parity)
cd lean && lake build && cd ..
python -B -X utf8 lean/check_axioms.py --check

# 2. Verify deterministic Python guard-complexity ledger (byte-for-byte parity)
python -B -X utf8 src/verify_guard_complexity.py --check

# 3. Run independent release gate and pytest suite (zero cache directories)
python -B -X utf8 src/verify_release28_gate.py --require-pdf --require-lean --require-metadata
python -B -m pytest -p no:cacheprovider -q

# 4. Verify deterministic dual temp-dir LaTeX build and positional number gate (63/63 mutations)
python -B -X utf8 paper/verify_paper_numbers.py --mutation-test
python -B -X utf8 paper/build_paper.py --check-only --skip-lint
```

---

## Companion & Classical References

- **Extended baseline (`R-#24`, `v1.0.1`):** W. C. Yang, *Exact Clone Counting on Odd Flat Carriers and the Covering One-Hot Law*, [`10.5281/zenodo.25265560`](https://doi.org/10.5281/zenodo.25265560) ([`ycmath/odd-flat-clone-counting`](https://github.com/ycmath/odd-flat-clone-counting)).
- **`R-#20` (`v1.0.0`):** W. C. Yang, *Direct All-Strata Normal Form, Exact Counting, and the Odd Flat Carrier Assembly Theorem*, [`10.5281/zenodo.25179277`](https://doi.org/10.5281/zenodo.25179277) (concept [`10.5281/zenodo.25179276`](https://doi.org/10.5281/zenodo.25179276)).
- **`R-#14` (`v1.0`):** W. C. Yang, *The One-Hot Law and the Assembly Dichotomy on Odd Flat Carriers*, [`10.5281/zenodo.22069704`](https://doi.org/10.5281/zenodo.22069704).
- **`R-#13` (`v1.0`):** W. C. Yang, *Clone Counting on Flat Carriers: Corrections and the Per-Signature Theory*, [`10.5281/zenodo.21887403`](https://doi.org/10.5281/zenodo.21887403).
- **`R-#7` (`v1.0.1`):** W. C. Yang, *Exact Selector Counting on the Odd Flat Carrier: Refutation of the Linear Routing Law and the Count 103,275*, [`10.5281/zenodo.21868044`](https://doi.org/10.5281/zenodo.21868044).
- **`R-#6` (`v1.0`):** W. C. Yang, *The Resolved-Face Crown of the Dual-Rail Carrier: Self-Dual Completeness, the Exact Count, and One-Constant Completion*, [`10.5281/zenodo.21866741`](https://doi.org/10.5281/zenodo.21866741).
- **`R-#3` (Paper I):** W. C. Yang, *Finite-Energy Epistemic Logic with Conservative Pointed Extension and Negation Geometry*, [`10.5281/zenodo.21800031`](https://doi.org/10.5281/zenodo.21800031).
- **Classical universal algebra:** E. L. Post (1941), [`10.1515/9781400882366`](https://doi.org/10.1515/9781400882366); I. G. Rosenberg (1970), [`10.1002/mana.19700440120`](https://doi.org/10.1002/mana.19700440120); K. A. Baker and A. F. Pixley (1975), [`10.1007/BF01187059`](https://doi.org/10.1007/BF01187059).

---

## License & Citation

- **Code, Lean 4 formalization, tests, and JSON data** (`src/`, `lean/`, `tests/`, `data/`): [Apache License 2.0](LICENSE) (`Apache-2.0`).
- **Companion manuscript and prose** (`paper/`, `README.md`): [Creative Commons Attribution 4.0 International](LICENSE-text) (`CC BY 4.0`).

```bibtex
@misc{Yang2026R28,
  author       = {Won Chul Yang},
  title        = {Raw-Leaf Formula Complexity of Exact Guards on Odd Flat Carriers},
  year         = {2026},
  month        = dec,
  howpublished = {Dual-Rail Carrier Program, Companion Release 28, version 1.0.0},
  url          = {https://github.com/ycmath/odd-flat-guard-complexity/releases/tag/v1.0.0}
}
```
