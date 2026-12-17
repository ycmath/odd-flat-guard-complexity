#!/usr/bin/env python3
"""Exhaustive kernel axiom and soundness audit for OddFlatGuardComplexity.

Feeds a Lean 4 meta-script directly to `lake env lean --stdin` (never writing
any temporary file inside the repository), audits EVERY package-origin constant
(including private and compiler-generated declarations) under the ceiling
`{propext, Quot.sound}`, checks zero `sorryAx`, `Classical.choice`,
`Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `opaque`, custom `axiom`,
`extern`, `implemented_by`, and zero logically reachable `partial` definitions
from the curated public declarations or `theorem_map`, confirms every
`theorem_map` target has `theorem` kind (`ConstantInfo.thmInfo`), and reports
all three declaration populations (`total_package_decls`, `non_internal_decls`,
`curated_public_decls`).

Supports portable `--check` parity (comparing `lean_version` and `lean_commit`
independently of `lean_platform`, while enforcing exact LF bytes with zero CR
normalization when the platform matches or under `--strict-bytes`).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("check_axioms.py must be executed without -O optimization")

ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset(
    {"sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

ROOT_MODULE = "OddFlatGuardComplexity"
MODULES = [
    "OddFlatGuardComplexity.Carrier",
    "OddFlatGuardComplexity.Detectors",
    "OddFlatGuardComplexity.Cells",
    "OddFlatGuardComplexity.Guards",
    "OddFlatGuardComplexity.NNF",
    "OddFlatGuardComplexity.ClassBudget",
    "OddFlatGuardComplexity.NeutralBudget",
    "OddFlatGuardComplexity.UpperBounds",
    "OddFlatGuardComplexity.MainTheorems",
    "OddFlatGuardComplexity.Secondary",
    "OddFlatGuardComplexity.CompleteClassification",
    "OddFlatGuardComplexity.NeutralExact",
]

THEOREM_MAP = {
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

SUPPORTING_INVARIANTS = {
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

LEAN_INSPECTOR = r"""import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import OddFlatGuardComplexity

open Lean

private def isTargetModule (m : Name) : Bool :=
  match m.components with
  | `OddFlatGuardComplexity :: _ => true
  | _ => false

private def isGeneratedHelper (n : Name) : Bool :=
  match n with
  | .str _ s =>
      s.startsWith "_cstage" || s.startsWith "_rarg" || s.startsWith "match_" ||
      s.startsWith "proof_" || s.startsWith "eq_" || s.endsWith ".match_1"
  | _ => false

private def kindStr : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

private def isPartialInfo : ConstantInfo → Bool
  | .defnInfo d => d.safety == .partial
  | _ => false

private def b01 (b : Bool) : String := if b then "1" else "0"

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let mut rows : Array (String × String × String × String × String × String × String × String × String × String) := #[]
  let mut pkgNames : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  for (name, cinfo) in env.constants.map₁.toList do
    let some midx := env.getModuleIdxFor? name | continue
    let mname := modNames[midx.toNat]!
    if !isTargetModule mname then continue
    pkgNames := pkgNames.insert name
    let isPart := isPartialInfo cinfo
    let isPriv := isPrivateName name
    let isInt := name.isInternal
    let isCur := (!isPriv) && (!isInt) && (!isGeneratedHelper name)
    if isCur then roots := roots.push name
    let isUns := cinfo.isUnsafe
    let isExt := Lean.isExtern env name
    let isImp := (Lean.Compiler.getImplementedBy? env name).isSome
    let raw ← Lean.collectAxioms name
    let axs := raw.toList.map (·.toString) |>.mergeSort (· < ·)
    let joined := String.intercalate "," axs
    rows := rows.push (mname.toString, kindStr cinfo, name.toString,
      b01 isPriv, b01 isInt, b01 isCur, b01 isUns, b01 isPart, b01 (isExt || isImp),
      s!"{b01 isExt}:{b01 isImp}:{joined}")
  let mappedRoots : List Name := [__THEOREM_MAP_ROOTS__]
  for mr in mappedRoots do
    roots := roots.push mr
  -- Check logical reachability of any partial package constant from curated and mapped roots,
  -- traversing both types and bodies of all ConstantInfo variants (including theorems).
  let mut visited : Std.HashSet Name := {}
  let mut visitedPkg : Std.HashSet Name := {}
  let mut stack : List Name := roots.toList
  let mut reachPartial : Array Name := #[]
  while !stack.isEmpty do
    match stack with
    | [] => break
    | cur :: rest =>
        stack := rest
        if visited.contains cur then continue
        visited := visited.insert cur
        if let some ci := env.find? cur then
          if pkgNames.contains cur then
            visitedPkg := visitedPkg.insert cur
            if isPartialInfo ci then
              reachPartial := reachPartial.push cur
            for dep in ci.getUsedConstantsAsSet do
              if !visited.contains dep then stack := dep :: stack
  rows := rows.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.2.1 < b.2.2.1
  for (m, k, n, pr, it, cu, un, pa, _, rest) in rows do
    IO.println s!"DECL\t{m}\t{k}\t{n}\t{pr}\t{it}\t{cu}\t{un}\t{pa}\t{rest}"
  for p in reachPartial do
    IO.println s!"RPARTIAL\t{p}"
  IO.println s!"RPKGCOUNT\t{visitedPkg.size}"
"""

VERSION_RE = re.compile(
    r"^Lean \(version (?P<ver>[^,]+),\s*(?P<plat>[^,]+),\s*commit (?P<commit>[0-9a-fA-F]+),\s*(?P<mode>[^)]+)\)$"
)


def parse_lean_version(raw: str) -> tuple[str, str, str, str]:
    m = VERSION_RE.match(raw.strip())
    if not m:
        return (raw.strip(), "unknown", "unknown", "unknown")
    return (m.group("ver"), m.group("plat"), m.group("commit"), m.group("mode"))


def run_inspector(lean_dir: Path) -> tuple[tuple[str, str, str, str], list[dict[str, object]], list[str], int]:
    ver_proc = subprocess.run(
        ["lake", "env", "lean", "--version"],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    ver_info = parse_lean_version(ver_proc.stdout.strip().splitlines()[0])

    mapped_roots_lean = ", ".join(f"`{qname}" for qname in sorted(THEOREM_MAP.values()))
    inspector_src = LEAN_INSPECTOR.replace("__THEOREM_MAP_ROOTS__", mapped_roots_lean)
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=inspector_src,
        cwd=lean_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean axiom inspector failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
        )
    rows: list[dict[str, object]] = []
    reach_partial: list[str] = []
    reach_pkg_count: int | None = None
    for line in proc.stdout.splitlines():
        if line.startswith("RPARTIAL\t"):
            reach_partial.append(line.split("\t", 1)[1].strip())
            continue
        if line.startswith("RPKGCOUNT\t"):
            reach_pkg_count = int(line.split("\t", 1)[1].strip())
            continue
        if not line.startswith("DECL\t"):
            continue
        parts = line.split("\t", 9)
        _, mod, kind, name, pr, it, cu, un, pa, rest = parts
        ext_s, imp_s, ax_str = rest.split(":", 2)
        axioms = [a for a in ax_str.split(",") if a]
        rows.append(
            {
                "module": mod,
                "kind": kind,
                "name": name,
                "is_private": pr == "1",
                "is_internal": it == "1",
                "is_curated": cu == "1",
                "is_unsafe": un == "1",
                "is_partial": pa == "1",
                "is_extern": ext_s == "1",
                "is_implemented_by": imp_s == "1",
                "axioms": axioms,
            }
        )
    if reach_pkg_count is None:
        raise RuntimeError("Lean axiom inspector did not emit RPKGCOUNT")
    rows.sort(key=lambda r: (str(r["module"]), str(r["name"])))
    reach_partial.sort()
    return ver_info, rows, reach_partial, reach_pkg_count


def _axiom_sort_key(ax: str) -> tuple[int, str]:
    if ax == "propext":
        return (0, ax)
    if ax == "Quot.sound":
        return (1, ax)
    return (2, ax)


def build_outputs(
    ver_info: tuple[str, str, str, str],
    rows: list[dict[str, object]],
    reach_partial: list[str],
    reach_pkg_count: int,
) -> tuple[dict[str, object], str, list[dict[str, object]]]:
    lean_version, lean_platform, lean_commit, lean_mode = ver_info
    violations: list[dict[str, object]] = []
    total_profile: Counter[str] = Counter()
    non_int_profile: Counter[str] = Counter()
    cur_profile: Counter[str] = Counter()
    cur_thm_profile: Counter[str] = Counter()

    tot_by_mod: Counter[str] = Counter()
    ni_by_mod: Counter[str] = Counter()
    cur_by_mod: Counter[str] = Counter()
    cur_thm_by_mod: Counter[str] = Counter()

    row_by_name: dict[str, dict[str, object]] = {}
    unsafe_count = 0
    opaque_count = 0
    custom_axiom_count = 0
    extern_count = 0
    implemented_by_count = 0
    partial_total_count = 0
    total_theorems = 0
    non_internal_decls = 0
    non_internal_theorems = 0
    curated_decls = 0
    curated_theorems = 0

    for r in rows:
        name = str(r["name"])
        mod = str(r["module"])
        kind = str(r["kind"])
        axs = sorted(list(r["axioms"]), key=_axiom_sort_key)  # type: ignore[arg-type]
        r["axioms"] = axs
        row_by_name[name] = r
        key = "[" + ", ".join(axs) + "]"

        tot_by_mod[mod] += 1
        total_profile[key] += 1
        if kind == "theorem":
            total_theorems += 1
        if bool(r["is_unsafe"]):
            unsafe_count += 1
        if kind == "opaque":
            opaque_count += 1
        if kind == "axiom":
            custom_axiom_count += 1
        if bool(r["is_extern"]):
            extern_count += 1
        if bool(r["is_implemented_by"]):
            implemented_by_count += 1
        if bool(r["is_partial"]):
            partial_total_count += 1

        is_ni = (not bool(r["is_private"])) and (not bool(r["is_internal"]))
        if is_ni:
            non_internal_decls += 1
            ni_by_mod[mod] += 1
            non_int_profile[key] += 1
            if kind == "theorem":
                non_internal_theorems += 1

        if bool(r["is_curated"]):
            curated_decls += 1
            cur_by_mod[mod] += 1
            cur_profile[key] += 1
            if kind == "theorem":
                curated_theorems += 1
                cur_thm_by_mod[mod] += 1
                cur_thm_profile[key] += 1

        bad = [a for a in axs if a not in ALLOWED_AXIOMS or a in FORBIDDEN_AXIOMS]
        if kind in ("axiom", "opaque") or bool(r["is_unsafe"]) or bool(r["is_extern"]) or bool(r["is_implemented_by"]) or bad:
            violations.append(
                {
                    "module": mod,
                    "kind": kind,
                    "name": name,
                    "axioms": axs,
                    "bad": bad,
                }
            )

    missing_map = {k: v for k, v in THEOREM_MAP.items() if v not in row_by_name}
    if missing_map:
        raise RuntimeError(f"Missing mapped headline declarations: {missing_map}")

    non_thm_map = {
        k: (v, row_by_name[v]["kind"])
        for k, v in THEOREM_MAP.items()
        if row_by_name[v]["kind"] != "theorem"
    }
    if non_thm_map:
        raise RuntimeError(f"Mapped headline entries are not theorems: {non_thm_map}")

    missing_inv = {k: v for k, v in SUPPORTING_INVARIANTS.items() if v not in row_by_name}
    if missing_inv:
        raise RuntimeError(f"Missing supporting invariant declarations: {missing_inv}")

    per_module = [
        {
            "module": m,
            "total_decls": tot_by_mod[m],
            "non_internal_decls": ni_by_mod[m],
            "curated_public_decls": cur_by_mod[m],
            "curated_public_theorems": cur_thm_by_mod[m],
        }
        for m in MODULES
    ]

    summary: dict[str, object] = {
        "schema_version": "2.0",
        "package": "oddflatguardcomplexity",
        "library": ROOT_MODULE,
        "root_module": ROOT_MODULE,
        "lean_version": lean_version,
        "lean_commit": lean_commit,
        "lean_platform": lean_platform,
        "lean_release_mode": lean_mode,
        "allowed_axioms": ["propext", "Quot.sound"],
        "module_count": len(MODULES),
        "lean_source_files": len(MODULES) + 1,
        "modules": MODULES,
        "population_note": (
            "All total_package_decls (every constant originating from the 12 submodules "
            "and root, including private and compiler-generated helpers) are audited. "
            "non_internal_decls restricts to !isPrivateName && !Name.isInternal. "
            "curated_public_decls is a presentation subset excluding compiler-generated "
            "eq_/match_/proof_/_cstage/_rarg helpers."
        ),
        "total_package_decls": len(rows),
        "total_package_theorems": total_theorems,
        "non_internal_decls": non_internal_decls,
        "non_internal_theorems": non_internal_theorems,
        "curated_public_decls": curated_decls,
        "curated_public_theorems": curated_theorems,
        "public_decls_checked": curated_decls,
        "public_theorems": curated_theorems,
        "per_module_counts": per_module,
        "total_package_axiom_profile": dict(sorted(total_profile.items())),
        "total_axiom_profile": dict(sorted(total_profile.items())),
        "non_internal_axiom_profile": dict(sorted(non_int_profile.items())),
        "curated_axiom_profile": dict(sorted(cur_profile.items())),
        "curated_theorem_axiom_profile": dict(sorted(cur_thm_profile.items())),
        "axiom_profile": dict(sorted(cur_profile.items())),
        "theorem_axiom_profile": dict(sorted(cur_thm_profile.items())),
        "forbidden_axioms_found": len(violations),
        "unsafe_count": unsafe_count,
        "opaque_count": opaque_count,
        "custom_axiom_count": custom_axiom_count,
        "extern_count": extern_count,
        "implemented_by_count": implemented_by_count,
        "partial_decl_count": partial_total_count,
        "reachable_package_decls_count": reach_pkg_count,
        "reachable_partial_count": len(reach_partial),
        "all_mapped_are_theorems": len(non_thm_map) == 0,
        "theorem_map_count": len(THEOREM_MAP),
        "supporting_invariants": SUPPORTING_INVARIANTS,
        "theorem_map": THEOREM_MAP,
    }

    lines = [
        "OddFlatGuardComplexity -- Exhaustive Kernel Axiom Audit Report",
        f"Lean version: {lean_version}",
        f"Lean commit: {lean_commit}",
        f"Lean platform: {lean_platform}",
        f"Lean release mode: {lean_mode}",
        f"Submodules checked: {len(MODULES)} (plus root {ROOT_MODULE})",
        f"Total package declarations audited: {len(rows)} ({total_theorems} theorems)",
        f"Non-internal public declarations (!isPrivate && !isInternal): {non_internal_decls} ({non_internal_theorems} theorems)",
        f"Curated public declarations (presentation subset): {curated_decls} ({curated_theorems} theorems)",
        f"Forbidden/unexpected axiom or kernel violations: {len(violations)}",
        f"unsafe={unsafe_count} opaque={opaque_count} axiom={custom_axiom_count} extern={extern_count} implemented_by={implemented_by_count} partial_total={partial_total_count} reachable_pkg={reach_pkg_count} reachable_partial={len(reach_partial)}",
        f"All mapped theorem_map targets have theorem kind: {len(non_thm_map) == 0} ({len(THEOREM_MAP)}/{len(THEOREM_MAP)})",
        "",
        "Allowed axiom ceiling: {propext, Quot.sound}",
        "Axiom profile (all package declarations):",
    ]
    for k, v in sorted(total_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Axiom profile (non-internal declarations):")
    for k, v in sorted(non_int_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Axiom profile (curated public declarations):")
    for k, v in sorted(cur_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Axiom profile (curated public theorems):")
    for k, v in sorted(cur_thm_profile.items()):
        lines.append(f"  {k}: {v}")
    lines.append("")
    lines.append("Per-module counts (total / non-internal / curated / curated-theorems):")
    for m in MODULES:
        lines.append(
            f"  {m}: {tot_by_mod[m]} / {ni_by_mod[m]} / {cur_by_mod[m]} / {cur_thm_by_mod[m]}"
        )
    lines.append("")
    lines.append("Supporting invariant declarations:")
    for label, qname in SUPPORTING_INVARIANTS.items():
        r = row_by_name[qname]
        lines.append(f"  {label}: {qname} ({r['kind']}) -> {r['axioms']}")
    lines.append("")
    lines.append("Headline theorem map:")
    for label, qname in THEOREM_MAP.items():
        r = row_by_name[qname]
        lines.append(f"  {label}: {qname} ({r['kind']}) -> {r['axioms']}")
    lines.append("")
    lines.append("All curated public theorems:")
    for r in rows:
        if bool(r["is_curated"]) and r["kind"] == "theorem":
            lines.append(f"  {r['name']} : {r['axioms']}")
    if violations:
        lines.append("")
        lines.append("VIOLATIONS:")
        for v in violations:
            lines.append(f"  {v}")
    if reach_partial:
        lines.append("")
        lines.append("REACHABLE PARTIAL DEFS:")
        for p in reach_partial:
            lines.append(f"  {p}")
    report_text = "\n".join(lines) + "\n"
    return summary, report_text, violations


def _strip_platform_line(text: str) -> str:
    return "\n".join(ln for ln in text.split("\n") if not ln.startswith("Lean platform: "))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-dir",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to Lean package directory (default: directory of this script).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify existing AXIOMS_REPORT.txt and axioms_summary.json match without writing.",
    )
    parser.add_argument(
        "--strict-bytes",
        action="store_true",
        help="Require exact byte-for-byte match (including lean_platform) in --check mode.",
    )
    args = parser.parse_args()
    lean_dir = args.lean_dir.resolve()
    if not (lean_dir / "lakefile.toml").is_file():
        raise RuntimeError("lakefile.toml not found in --lean-dir")

    ver_info, rows, reach_partial, reach_pkg_count = run_inspector(lean_dir)
    summary, report_text, violations = build_outputs(ver_info, rows, reach_partial, reach_pkg_count)
    json_bytes = (json.dumps(summary, indent=2, ensure_ascii=True) + "\n").encode("utf-8")
    report_bytes = report_text.encode("utf-8")

    report_path = lean_dir / "AXIOMS_REPORT.txt"
    json_path = lean_dir / "axioms_summary.json"

    if args.check:
        disk_report = report_path.read_bytes()
        disk_json = json_path.read_bytes()
        if b"\r" in disk_report or b"\r" in disk_json:
            raise RuntimeError("CR byte detected in frozen Lean audit report/JSON (LF-only required)")
        if disk_report.startswith(b"\xef\xbb\xbf") or disk_json.startswith(b"\xef\xbb\xbf"):
            raise RuntimeError("UTF-8 BOM detected in frozen Lean audit report/JSON")
        disk_summary = json.loads(disk_json.decode("utf-8"))
        same_platform = disk_summary.get("lean_platform") == summary["lean_platform"]
        if args.strict_bytes or same_platform:
            if disk_report != report_bytes:
                raise RuntimeError("AXIOMS_REPORT.txt does not match byte-for-byte")
            if disk_json != json_bytes:
                raise RuntimeError("axioms_summary.json does not match byte-for-byte")
        else:
            d_cmp = {k: v for k, v in disk_summary.items() if k != "lean_platform"}
            s_cmp = {k: v for k, v in summary.items() if k != "lean_platform"}
            if d_cmp != s_cmp:
                raise RuntimeError("axioms_summary.json differs on portable fields")
            if _strip_platform_line(disk_report.decode("utf-8")) != _strip_platform_line(report_text):
                raise RuntimeError("AXIOMS_REPORT.txt differs on portable lines")
    else:
        report_path.write_bytes(report_bytes)
        json_path.write_bytes(json_bytes)

    print(
        f"OK: total={summary['total_package_decls']} "
        f"non_internal={summary['non_internal_decls']} "
        f"curated={summary['curated_public_decls']} "
        f"curated_theorems={summary['curated_public_theorems']} "
        f"mapped={summary['theorem_map_count']} "
        f"violations={len(violations)} "
        f"reachable_pkg={summary['reachable_package_decls_count']} "
        f"reachable_partial={len(reach_partial)}"
    )
    if violations or reach_partial:
        print(
            f"FAIL: {len(violations)} violation(s), {len(reach_partial)} reachable partial(s)",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    os.environ.setdefault("PYTHONUTF8", "1")
    sys.exit(main())
