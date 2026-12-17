/-
  OddFlatGuardComplexity.MainTheorems — Assembly of principal theorems:
  - Theorem T1 (`theorem_T1_even`, `theorem_T1_mixed_single`, `theorem_T1_mixed_multi`)
  - Theorem T2 (`theorem_T2_h0`, `theorem_T2_h1`)
  - Theorem T3 (`theorem_T3_lower_b2`, `theorem_T3_lower_b3`, `theorem_T3_lower_b_ge4`)
  - Theorem T5 (`theorem_T5_exact_b2_h_le5`, `theorem_T5_exact_b_ge3_h2`,
    `theorem_T5_exact_b3_h4_h5`, `theorem_T5_exact_b_ge3_large_h`, plus
    universal upper bounds `theorem_T5_upper_q`, `theorem_T5_upper_h3`,
    `theorem_T5_upper_h4_h5`, `theorem_T5_upper_b2`)
  - Release #24 baseline proposition (`r24_baseline_proposition`)
  - Degenerate `b = 0` impossibility (`no_exact_guard_all_neut`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.NeutralBudget
import OddFlatGuardComplexity.UpperBounds

namespace OddFlatGuardComplexity

private theorem toNNF_guard {k n : Nat} {g : Cell k n} {t : CloneTerm n}
    (ht : IsExactGuardFor g t) :
    ∀ x : Word k n, evalNNF (embed x) (toNNF t) =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot := by
  intro x; rw [toNNF_eval]; exact ht x

/-! ### 1. Theorem T1: Exact Optimum for `b = 1` -/

/-- **Theorem T1 (even `b = 1`)**: `L_min = 2n`. -/
theorem theorem_T1_even {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) (hh : g.hLen = 0) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 2 * n ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n) := by
  refine ⟨fun t ht => ?_, ⟨t1GuardEven g, t1GuardEven_spec g hb hh⟩⟩
  let s := toNNF t
  have hs := toNNF_guard ht
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hrm := g.b1_mLen_eq_blockSize hb
  have hmn := g.hLen_add_mLen
  have hpos := g.blockSize_pos ⟨0, g.hblocks_pos⟩
  by_cases hc1 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
  · have hn1 : n = 1 := by omega
    have hlc_pos : ∀ a : NNFTerm n, 1 ≤ nnfLeafCount a := by
      intro a; induction a with
      | lit _ _ => exact Nat.le_refl 1
      | meet _ _ i1 i2 => simp [nnfLeafCount]; omega
      | join _ _ i1 i2 => simp [nnfLeafCount]; omega
    cases hsq : s with
    | lit v f =>
        exfalso
        have htop : evalNNF (embed g.rep) (.lit v f) = .top := by
          rw [← hsq]; simpa [s, cellOfRepresentative g] using hs g.rep
        have ha : Mk.isCarrierAtom (evalNNF (embed g.rep) (.lit v f)) := by
          rw [evalNNF, embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
        rw [htop] at ha; cases ha
    | meet u v =>
        have hu := hlc_pos u; have hv := hlc_pos v
        simp only [hsq, nnfLeafCount] at hlc; omega
    | join u v =>
        have hu := hlc_pos u; have hv := hlc_pos v
        simp only [hsq, nnfLeafCount] at hlc; omega
  · have hbi := b1_bInt_ge_two_c g s hs (by omega)
    have hacc := leafCount_accounting g s
    have h1 := single_le_sumNat (fun i => bCls g i s) (List.finRange g.blocks) (List.mem_finRange ⟨0, g.hblocks_pos⟩)
    have h2 := bInt_le_bCls g ⟨0, g.hblocks_pos⟩ s
    omega

/-- **Theorem T1 (mixed `b = 1, c_1 = 1`)**: `L_min = 2n + 2`. -/
theorem theorem_T1_mixed_single {k n : Nat} (g : Cell k n) (hb : g.blocks = 1)
    (hh : 1 ≤ g.hLen) (hc : g.blockSize ⟨0, g.hblocks_pos⟩ = 1) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 2 * n + 2 ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n + 2) := by
  refine ⟨fun t ht => ?_, ⟨t1GuardMixedSingle g, t1GuardMixedSingle_spec g hb hh hc⟩⟩
  let s := toNNF t
  have hs := toNNF_guard ht
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hacc := leafCount_accounting g s
  have hbb := b1_neutral_budget g s hs hb hh
  have h1 := single_le_sumNat (fun i => bCls g i s) (List.finRange g.blocks) (List.mem_finRange ⟨0, g.hblocks_pos⟩)
  have he := eCls_b1_eq_eB g hb s
  have hbc := bCls_eq g ⟨0, g.hblocks_pos⟩ s
  have hrm := g.b1_mLen_eq_blockSize hb
  have hmn := g.hLen_add_mLen
  unfold bB at hbb; omega

/-- **Theorem T1 (mixed `b = 1, c_1 ≥ 2`)**: `L_min = 2n + 4`. -/
theorem theorem_T1_mixed_multi {k n : Nat} (g : Cell k n) (hb : g.blocks = 1)
    (hh : 1 ≤ g.hLen) (hc : 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 2 * n + 4 ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n + 4) := by
  refine ⟨fun t ht => ?_, ⟨t1GuardMixedMulti g, t1GuardMixedMulti_spec g hb hh⟩⟩
  let s := toNNF t
  have hs := toNNF_guard ht
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hacc := leafCount_accounting g s
  have hbb := b1_neutral_budget g s hs hb hh
  have hbi := b1_bInt_ge_two_c g s hs hc
  have h1 := single_le_sumNat (fun i => bCls g i s) (List.finRange g.blocks) (List.mem_finRange ⟨0, g.hblocks_pos⟩)
  have he := eCls_b1_eq_eB g hb s
  have hbc := bCls_eq g ⟨0, g.hblocks_pos⟩ s
  have hrm := g.b1_mLen_eq_blockSize hb
  have hmn := g.hLen_add_mLen
  unfold bB at hbb; omega

/-! ### 2. Theorem T2: Exact Optimum for `b ≥ 2, h ∈ {0, 1}` -/

/-- **Theorem T2 (`b ≥ 2, h = 0`)**: `L_min = 4b^2 + 2(n - b)`. -/
theorem theorem_T2_h0 {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) (hh : g.hLen = 0) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 4 * g.blocks * g.blocks + 2 * (n - g.blocks) ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks)) := by
  refine ⟨fun t ht => ?_, ⟨gammaStar g, gammaStar_exact g hb, gammaStar_leafCount g hb⟩⟩
  let s := toNNF t
  have hred := leafCount_ge_reduced g s (toNNF_guard ht) hb
  have hpe := activeBlocks_le_eB g s
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hmn := g.hLen_add_mLen
  unfold bB at hred; omega

/-- **Theorem T2 (`b ≥ 2, h = 1`)**: `L_min = 4b^2 + 2(n - b)`. -/
theorem theorem_T2_h1 {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) (hh : g.hLen = 1) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 4 * g.blocks * g.blocks + 2 * (n - g.blocks) ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks)) := by
  refine ⟨fun t ht => ?_, ⟨gammaStar g, gammaStar_exact g hb, gammaStar_leafCount g hb⟩⟩
  let s := toNNF t
  have hl5 := signed_multigraph_component_bound g s (toNNF_guard ht) hb (by omega)
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  omega

/-! ### 3. Theorem T3: Universal Lower Bounds for `b ≥ 2, h ≥ 1` -/

/-- **Theorem T3 (universal `b = 2, h ≥ 1`)**. -/
theorem theorem_T3_lower_b2 {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hh : 1 ≤ g.hLen)
    (t : CloneTerm n) (ht : IsExactGuardFor g t) :
    (g.hLen ≤ 5 → 2 * n + 12 ≤ leafCount t) ∧
    (6 ≤ g.hLen → 2 * n + 11 ≤ leafCount t) := by
  let s := toNNF t
  have hs := toNNF_guard ht
  have hred := leafCount_ge_reduced g s hs (by omega)
  have hl4 := outer_eB_clash_bound g s hs (by omega) hh
  have hpb := activeBlocks_le_blocks g s
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  rw [hb] at hred hpb hbm
  constructor <;> intro h <;> (by_cases h5 : g.hLen ≤ 5 <;> simp [h5] at hl4 <;> omega)

/-- **Theorem T3 (universal `b = 3, h ≥ 1`)**. -/
theorem theorem_T3_lower_b3 {k n : Nat} (g : Cell k n) (hb : g.blocks = 3) (hh : 1 ≤ g.hLen)
    (t : CloneTerm n) (ht : IsExactGuardFor g t) :
    (g.hLen ≤ 5 → 2 * n + 30 - min (g.hLen - 1) 2 ≤ leafCount t) ∧
    (6 ≤ g.hLen → 2 * n + 27 ≤ leafCount t) := by
  let s := toNNF t
  have hs := toNNF_guard ht
  have hred := leafCount_ge_reduced g s hs (by omega)
  have hl3 := aB_add_eB_ge_two_h g s hs
  have hl4 := outer_eB_clash_bound g s hs (by omega) hh
  have hl5 := signed_multigraph_component_bound g s hs (by omega) hh
  have hpb := activeBlocks_le_blocks g s
  have hpe := activeBlocks_le_eB g s
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  unfold bB at hred hl4
  rw [hb] at hred hl5 hpb hbm
  constructor <;> intro h <;> (by_cases h5 : g.hLen ≤ 5 <;> simp [h5] at hl4 <;> omega)

/-- **Theorem T3 (universal `b ≥ 4, h ≥ 1`)**. -/
theorem theorem_T3_lower_b_ge4 {k n : Nat} (g : Cell k n) (hb : 4 ≤ g.blocks) (hh : 1 ≤ g.hLen)
    (t : CloneTerm n) (ht : IsExactGuardFor g t) :
    4 * g.blocks * g.blocks + 2 * (n - g.blocks) - min (g.hLen - 1) g.blocks ≤ leafCount t := by
  let s := toNNF t
  have hs := toNNF_guard ht
  have hred := leafCount_ge_reduced g s hs (by omega)
  have hl3 := aB_add_eB_ge_two_h g s hs
  have hl5 := signed_multigraph_component_bound g s hs (by omega) hh
  have hpb := activeBlocks_le_blocks g s
  have hpe := activeBlocks_le_eB g s
  have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  unfold bB at hred; omega

/-! ### 4. Theorem T5: Complete Classification of Exact Regimes -/

/-- **Theorem T5(2)**: `b = 2, 0 ≤ h ≤ 5 ⟹ L_min = 2n + 12 = 4b^2 + 2(n - b)`. -/
theorem theorem_T5_exact_b2_h_le5 {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hh : g.hLen ≤ 5) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 2 * n + 12 ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n + 12) := by
  have hbn := g.blocks_le_n
  have hub : IsExactGuardFor g (gammaStar g) ∧ leafCount (gammaStar g) = 2 * n + 12 := by
    have h1 := gammaStar_exact g (by omega); have h2 := gammaStar_leafCount g (by omega)
    rw [hb] at h2 hbn; exact ⟨h1, by omega⟩
  refine ⟨fun t ht => ?_, ⟨gammaStar g, hub⟩⟩
  by_cases h0 : g.hLen = 0
  · have := (theorem_T2_h0 g (by omega) h0).1 t ht; rw [hb] at this hbn; omega
  · exact (theorem_T3_lower_b2 g hb (by omega) t ht).1 hh

/-- **Theorem T5(4)**: `b ≥ 3, h = 2 ⟹ L_min = 4b^2 + 2(n - b) - 1`. -/
theorem theorem_T5_exact_b_ge3_h2 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh : g.hLen = 2) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 4 * g.blocks * g.blocks + 2 * (n - g.blocks) - 1 ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks) - 1) := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  constructor
  · intro t ht
    have := signed_multigraph_component_bound g (toNNF t) (toNNF_guard ht) (by omega) (by omega)
    rw [toNNF_leafCount] at this; omega
  · obtain ⟨E, hE, hsE⟩ := exists_admissibleE_h2 g hh
    exact ⟨gammaEmb g hb E, gammaEmb_exact g hb (by omega) hb E hE,
      by rw [gammaEmb_leafCount g hb (by omega) hb E, hsE]; omega⟩

/-- **Theorem T5(5)**: `b = 3, h ∈ {4, 5} ⟹ L_min = 2n + 28`. -/
theorem theorem_T5_exact_b3_h4_h5 {k n : Nat} (g : Cell k n) (hb : g.blocks = 3)
    (hh : g.hLen = 4 ∨ g.hLen = 5) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 2 * n + 28 ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n + 28) := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  constructor
  · intro t ht
    have := (theorem_T3_lower_b3 g hb (by omega) t ht).1 (by omega); omega
  · rcases hh with h4 | h5
    · obtain ⟨E, hE, hsE⟩ := exists_admissibleE_h4 g h4
      refine ⟨gammaEmb g (by omega) E, gammaEmb_exact g (by omega) (by omega) (by omega) E hE, ?_⟩
      rw [gammaEmb_leafCount g (by omega) (by omega) (by omega) E, hsE, hb]; rw [hb] at hbm; omega
    · obtain ⟨E, hE, hsE⟩ := exists_admissibleE_h5 g h5
      refine ⟨gammaEmb g (by omega) E, gammaEmb_exact g (by omega) (by omega) (by omega) E hE, ?_⟩
      rw [gammaEmb_leafCount g (by omega) (by omega) (by omega) E, hsE, hb]; rw [hb] at hbm; omega

/-- **Theorem T5(6)**: `b ≥ 3, h ≥ b(b - 1) ⟹ L_min = 4b^2 + 2n - 3b`. -/
theorem theorem_T5_exact_b_ge3_large_h {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hh : g.blocks * (g.blocks - 1) ≤ g.hLen) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks) := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  have hb6 : 6 ≤ g.blocks * (g.blocks - 1) := by
    have := Nat.mul_le_mul hb (show 2 ≤ g.blocks - 1 by omega); exact this
  constructor
  · intro t ht
    let s := toNNF t
    have hred := leafCount_ge_reduced g s (toNNF_guard ht) (by omega)
    have hl3 := aB_add_eB_ge_two_h g s (toNNF_guard ht)
    have hpb := activeBlocks_le_blocks g s
    have hpe := activeBlocks_le_eB g s
    have hlc : nnfLeafCount s = leafCount t := toNNF_leafCount t
    unfold bB at hred; omega
  · obtain ⟨E, hE, hsE⟩ := exists_admissibleE_general g hb hh
    exact ⟨gammaEmb g hb E, gammaEmb_exact g hb hb (Nat.le_refl _) E hE,
      by rw [gammaEmb_leafCount g hb hb (Nat.le_refl _) E, hsE]; omega⟩

/-- Universal upper bound for `b ≥ 3, 3 ≤ q ≤ b, h ≥ q(q - 1)`: `L ≤ 4b^2 + 2(n - b) - q`. -/
theorem theorem_T5_upper_q {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (hh : q * (q - 1) ≤ g.hLen) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧
      leafCount t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks) - q := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  obtain ⟨E, hE, hsE⟩ := exists_admissibleE_general g hq3 hh
  exact ⟨gammaEmb g hb E, gammaEmb_exact g hb hq3 hqb E hE,
    by rw [gammaEmb_leafCount g hb hq3 hqb E, hsE]; omega⟩

/-- Upper bound for `b ≥ 3, h = 3`: `L ≤ 4b^2 + 2(n - b) - 1`. -/
theorem theorem_T5_upper_h3 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) (hh : g.hLen = 3) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧
      leafCount t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks) - 1 := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  obtain ⟨E, hE, hsE⟩ := exists_admissibleE_h3 g hh
  exact ⟨gammaEmb g hb E, gammaEmb_exact g hb (by omega) hb E hE,
    by rw [gammaEmb_leafCount g hb (by omega) hb E, hsE]; omega⟩

/-- Upper bound for `b ≥ 3, h ∈ {4, 5}`: `L ≤ 4b^2 + 2(n - b) - 2`. -/
theorem theorem_T5_upper_h4_h5 {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hh : g.hLen = 4 ∨ g.hLen = 5) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧
      leafCount t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks) - 2 := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  rcases hh with h4 | h5
  · obtain ⟨E, hE, hsE⟩ := exists_admissibleE_h4 g h4
    exact ⟨gammaEmb g hb E, gammaEmb_exact g hb (by omega) hb E hE,
      by rw [gammaEmb_leafCount g hb (by omega) hb E, hsE]; omega⟩
  · obtain ⟨E, hE, hsE⟩ := exists_admissibleE_h5 g h5
    exact ⟨gammaEmb g hb E, gammaEmb_exact g hb (by omega) hb E hE,
      by rw [gammaEmb_leafCount g hb (by omega) hb E, hsE]; omega⟩

/-- Upper bound for `b = 2, h ≥ 6`: `L ≤ 2n + 12` (via `gammaStar`). -/
theorem theorem_T5_upper_b2 {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n + 12 := by
  have hbn := g.blocks_le_n
  have h2 := gammaStar_leafCount g (by omega); rw [hb] at h2 hbn
  exact ⟨gammaStar g, gammaStar_exact g (by omega), by omega⟩

/-! ### 5. Release #24 Baseline Proposition (Constructive Realization & Lower Bounds) -/

/-- Pad a single raw variable occurrence `x ↦ x ∧ x`, increasing `leafCount` by `1`
    while preserving semantics pointwise over every `M_k`. -/
def padOneLeaf {n : Nat} : CloneTerm n → CloneTerm n
  | .var i => .meet (.var i) (.var i)
  | .invP t => .invP (padOneLeaf t)
  | .meet u v => .meet (padOneLeaf u) v
  | .join u v => .join (padOneLeaf u) v

private theorem padOneLeaf_spec {n : Nat} :
    (t : CloneTerm n) →
    (∀ (k : Nat) (x : Fin n → Mk k), evalTerm x (padOneLeaf t) = evalTerm x t) ∧
    leafCount (padOneLeaf t) = leafCount t + 1
  | .var _ => ⟨fun _ _ => Mk.meet_self _, rfl⟩
  | .invP t => by
      obtain ⟨he, hl⟩ := padOneLeaf_spec t
      exact ⟨fun k x => congrArg Mk.invP (he k x), hl⟩
  | .meet u v => by
      obtain ⟨he, hl⟩ := padOneLeaf_spec u
      exact ⟨fun k x => congrArg (fun a => Mk.meet a (evalTerm x v)) (he k x),
        by simp only [padOneLeaf, leafCount, hl]; omega⟩
  | .join u v => by
      obtain ⟨he, hl⟩ := padOneLeaf_spec u
      exact ⟨fun k x => congrArg (fun a => Mk.join a (evalTerm x v)) (he k x),
        by simp only [padOneLeaf, leafCount, hl]; omega⟩

/-- Add exactly `d` duplicate leaves to `t` via iterated `padOneLeaf`. -/
def padLeaves {n : Nat} : Nat → CloneTerm n → CloneTerm n
  | 0, t => t
  | d + 1, t => padLeaves d (padOneLeaf t)

private theorem padLeaves_spec {n : Nat} :
    (d : Nat) → (t : CloneTerm n) →
    (∀ (k : Nat) (x : Fin n → Mk k), evalTerm x (padLeaves d t) = evalTerm x t) ∧
    leafCount (padLeaves d t) = leafCount t + d
  | 0, _ => ⟨fun _ _ => rfl, rfl⟩
  | d + 1, t => by
      obtain ⟨h1e, h1l⟩ := padOneLeaf_spec t
      obtain ⟨hde, hdl⟩ := padLeaves_spec d (padOneLeaf t)
      exact ⟨fun k x => (hde k x).trans (h1e k x), by simp only [padLeaves]; rw [hdl, h1l]; omega⟩

/-- **Release #24 Baseline Proposition** (Proposition 2.2):
    (i) an exact guard attains `r24LeafCount g` (via `x ↦ x ∧ x` leaf padding on T1/`gammaStar`;
        the historical `compactGuard` construction itself lives in Release #24 v1.0.1
        `CyclicGuard.lean`),
    (ii) every exact guard has `≥ n` raw leaves,
    (iii) for `b ≥ 2`, every exact guard has `≥ 4b^2` raw leaves, and
    (iv) in the all-distinct even case (`h = 0, b = m, n ≥ 2`), the exact minimum is `4n^2`. -/
theorem r24_baseline_proposition {k n : Nat} (g : Cell k n) :
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = r24LeafCount g) ∧
    (∀ t : CloneTerm n, IsExactGuardFor g t → n ≤ leafCount t) ∧
    (2 ≤ g.blocks → ∀ t : CloneTerm n, IsExactGuardFor g t →
      4 * g.blocks * g.blocks ≤ leafCount t) ∧
    (g.hLen = 0 → g.blocks = g.mLen → 2 ≤ n →
      (∀ t : CloneTerm n, IsExactGuardFor g t → 4 * n * n ≤ leafCount t) ∧
      (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 4 * n * n)) := by
  have hbpos := g.hblocks_pos
  have hbm := g.blocks_le_mLen
  have hmn := g.hLen_add_mLen
  have hr24 := r24LeafCount_formula g
  have hge4b2 : 2 ≤ g.blocks → ∀ t : CloneTerm n, IsExactGuardFor g t →
      4 * g.blocks * g.blocks ≤ leafCount t := by
    intro hb2 t ht
    by_cases hh0 : g.hLen = 0
    · have h := (theorem_T2_h0 g hb2 hh0).1 t ht; omega
    · by_cases hb2e : g.blocks = 2
      · have h := theorem_T3_lower_b2 g hb2e (by omega) t ht
        rw [hb2e] at hbm ⊢
        by_cases h5 : g.hLen ≤ 5
        · have := h.1 h5; omega
        · have := h.2 (by omega); omega
      · by_cases hb3 : g.blocks = 3
        · have h := theorem_T3_lower_b3 g hb3 (by omega) t ht
          rw [hb3] at hbm ⊢
          by_cases h5 : g.hLen ≤ 5
          · have := h.1 h5; omega
          · have := h.2 (by omega); omega
        · have h := theorem_T3_lower_b_ge4 g (by omega) (by omega) t ht; omega
  refine ⟨?_, ?_, hge4b2, ?_⟩
  · by_cases hb1 : g.blocks = 1
    · have hrm := g.b1_mLen_eq_blockSize hb1
      by_cases hh0 : g.hLen = 0
      · obtain ⟨t, ht, hl⟩ := (theorem_T1_even g hb1 hh0).2
        rw [hb1] at hr24 hbm; simp only [hh0, ite_true] at hr24
        obtain ⟨hpe, hpl⟩ := padLeaves_spec (r24LeafCount g - leafCount t) t
        exact ⟨padLeaves _ t, fun x => (hpe k (embed x)).trans (ht x), by omega⟩
      · have hex : ∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t ≤ r24LeafCount g := by
          rw [hb1] at hr24 hbm; simp only [hh0, ite_false] at hr24
          by_cases hc : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
          · obtain ⟨t, ht, hl⟩ := (theorem_T1_mixed_single g hb1 (by omega) hc).2
            exact ⟨t, ht, by omega⟩
          · obtain ⟨ht, hl⟩ := t1GuardMixedMulti_spec g hb1 (by omega)
            exact ⟨t1GuardMixedMulti g, ht, by omega⟩
        obtain ⟨t, ht, hl⟩ := hex
        obtain ⟨hpe, hpl⟩ := padLeaves_spec (r24LeafCount g - leafCount t) t
        exact ⟨padLeaves _ t, fun x => (hpe k (embed x)).trans (ht x), by omega⟩
    · have hge := gammaStar_exact g (by omega)
      have hgl := gammaStar_leafCount g (by omega)
      have hle : leafCount (gammaStar g) ≤ r24LeafCount g := by
        clear hge4b2
        rw [hr24, hgl]; by_cases hh0 : g.hLen = 0 <;> simp only [hh0, ite_true, ite_false] <;> omega
      obtain ⟨hpe, hpl⟩ := padLeaves_spec (r24LeafCount g - leafCount (gammaStar g)) (gammaStar g)
      exact ⟨padLeaves _ (gammaStar g), fun x => (hpe k (embed x)).trans (hge x), by omega⟩
  · intro t ht
    by_cases hb1 : g.blocks = 1
    · by_cases hh0 : g.hLen = 0
      · have := (theorem_T1_even g hb1 hh0).1 t ht; omega
      · by_cases hc1 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
        · have := (theorem_T1_mixed_single g hb1 (by omega) hc1).1 t ht; omega
        · have hcp := g.blockSize_pos ⟨0, g.hblocks_pos⟩
          have := (theorem_T1_mixed_multi g hb1 (by omega) (by omega)).1 t ht; omega
    · have h4b := hge4b2 (by omega) t ht
      have h4le : 4 * g.blocks ≤ 4 * g.blocks * g.blocks := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right g.blocks hbpos)
      by_cases hh0 : g.hLen = 0
      · have := (theorem_T2_h0 g (by omega) hh0).1 t ht; omega
      · by_cases hb2e : g.blocks = 2
        · have h := theorem_T3_lower_b2 g hb2e (by omega) t ht
          by_cases h5 : g.hLen ≤ 5
          · have := h.1 h5; omega
          · have := h.2 (by omega); omega
        · by_cases hb3 : g.blocks = 3
          · have h := theorem_T3_lower_b3 g hb3 (by omega) t ht
            by_cases h5 : g.hLen ≤ 5
            · have := h.1 h5; omega
            · have := h.2 (by omega); omega
          · have h := theorem_T3_lower_b_ge4 g (by omega) (by omega) t ht; omega
  · intro hh0 hbeq hn2
    have hbn : g.blocks = n := by omega
    have h := theorem_T2_h0 g (by omega) hh0
    rw [hbn] at h
    simpa [Nat.sub_self] using h

end OddFlatGuardComplexity