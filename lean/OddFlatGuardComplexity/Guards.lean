/-
  OddFlatGuardComplexity.Guards — Exact guard specification `IsExactGuardFor`,
  Release #24 Proposition 3.3 leaf-count formula `r24LeafCount`, `b = 0`
  impossibility theorem `no_exact_guard_all_neut`, and cell-mismatch helpers.

  `IsExactGuardFor` and `r24LeafCount` match Release #24 v1.0.1
  (DOI: 10.5281/zenodo.25265560) verbatim.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.Cells

namespace OddFlatGuardComplexity

/-- Exact guard trichotomy specification on `R_k^n` (Release #24). -/
def IsExactGuardFor {k n : Nat} (g : Cell k n) (t : CloneTerm n) : Prop :=
  ∀ x : Word k n,
    evalTerm (embed x) t =
      if cellOfWord x = some g then .top
      else if g.disjointSupport x then .neut
      else .bot

/-- Release #24 Proposition 3.3 (`compactGuard`) exact raw-leaf count. -/
def r24LeafCount {k n : Nat} (g : Cell k n) : Nat :=
  4 * g.mLen + (if g.hLen = 0 then 0 else 4 * g.hLen + 2) +
  4 * (g.mLen - g.blocks) + 8 * choose g.blocks 2

theorem r24LeafCount_formula {k n : Nat} (g : Cell k n) :
    r24LeafCount g =
      4 * g.blocks * g.blocks + 8 * (g.mLen - g.blocks) +
      (if g.hLen = 0 then 0 else 4 * g.hLen + 2) := by
  unfold r24LeafCount
  have hb := g.blocks_le_mLen
  have hc := choose_two_mul_two g.blocks
  have h8 : 8 * choose g.blocks 2 = 4 * (g.blocks * (g.blocks - 1)) := by omega
  have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    have hp := g.hblocks_pos
    calc g.blocks * (g.blocks - 1) + g.blocks
        = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel hp]
  have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
  split <;> omega

/-- Degenerate `b = 0` impossibility: no constant-free term sends `e^n` to `⊤`. -/
theorem no_exact_guard_all_neut {k n : Nat} (t : CloneTerm n) :
    evalTerm (embed (fun _ : Fin n => (none : RAtom k))) t ≠ .top := by
  have heq : embed (fun _ : Fin n => (none : RAtom k)) = fun _ : Fin n => (Mk.neut : Mk k) := rfl
  rw [heq, eval_all_neut t]
  intro h; cases h

theorem guard_eval_rep_top {k n : Nat} {g : Cell k n} {t : CloneTerm n}
    (ht : IsExactGuardFor g t) : evalTerm (embed g.rep) t = .top := by
  rw [ht g.rep, cellOfRepresentative g]; simp

theorem guard_eval_disjoint_neut {k n : Nat} {g : Cell k n} {t : CloneTerm n}
    (ht : IsExactGuardFor g t) {x : Word k n} (hd : g.disjointSupport x) :
    evalTerm (embed x) t = .neut := by
  have hnm : cellOfWord x ≠ some g := by
    intro hm
    have hsc := (word_matches_unique_cell x g).mp hm
    have hr := (hsc.1 g.j0).mp (hd g.j0 g.hj0)
    have hj := g.hj0; unfold Cell.inB at hj; rw [hr] at hj; cases hj
  rw [ht x, if_neg hnm, if_pos hd]

theorem guard_eval_other_bot {k n : Nat} {g : Cell k n} {t : CloneTerm n}
    (ht : IsExactGuardFor g t) {x : Word k n}
    (hnm : cellOfWord x ≠ some g) (hnd : ¬ g.disjointSupport x) :
    evalTerm (embed x) t = .bot := by
  rw [ht x, if_neg hnm, if_neg hnd]

theorem not_disjoint_of_supp_some {k n : Nat} (g : Cell k n) {x : Word k n}
    {j : Fin n} (hj : g.inB j = false) (hx : x j ≠ none) : ¬ g.disjointSupport x :=
  fun hd => hx (hd j hj)

theorem not_match_of_support_diff {k n : Nat} (g : Cell k n) {x : Word k n}
    {i : Fin n} (h : (x i = none ∧ g.rep i ≠ none) ∨ (x i ≠ none ∧ g.rep i = none)) :
    cellOfWord x ≠ some g := by
  intro hm
  have hiff := ((word_matches_unique_cell x g).mp hm).1 i
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.mp h1)
  · exact h1 (hiff.mpr h2)

theorem not_match_of_orbit_merge {k n : Nat} (g : Cell k n) {x : Word k n}
    {i j : Fin n} {r1 r2 : Fin g.blocks} (hne : r1 ≠ r2)
    (hi : g.inBlock r1 i = true) (hj : g.inBlock r2 j = true)
    {o : Fin k} {s1 s2 : Bool} (hxi : x i = some (o, s1)) (hxj : x j = some (o, s2)) :
    cellOfWord x ≠ some g := by
  intro hm
  have hsc := (word_matches_unique_cell x g).mp hm
  have hri := g.inBlock_rep hi
  have hrj := g.inBlock_rep hj
  have heq := (hsc.2 i j o o s1 s2 (g.blockOrbit r1) (g.blockOrbit r2)
    (g.coordSign i) (g.coordSign j) hxi hxj hri hrj).1.mp rfl
  have hv : (g.blockOrbit r1).val = (g.blockOrbit r2).val := congrArg Fin.val heq
  exact hne (Fin.ext hv)

/-- Build an `IsExactGuardFor` proof by separating its three evaluation cases. -/
theorem isExactGuardFor_of_cases {k n : Nat} {g : Cell k n} {t : CloneTerm n}
    (htop : ∀ x : Word k n, SameCell x g.rep → evalTerm (embed x) t = .top)
    (hneut : ∀ x : Word k n, g.disjointSupport x → evalTerm (embed x) t = .neut)
    (hbot : ∀ x : Word k n, ¬ SameCell x g.rep → ¬ g.disjointSupport x → evalTerm (embed x) t = .bot) :
    IsExactGuardFor g t := by
  intro x
  by_cases hm : cellOfWord x = some g
  · rw [if_pos hm]; exact htop x ((word_matches_unique_cell x g).mp hm)
  · rw [if_neg hm]
    by_cases hd : g.disjointSupport x
    · rw [if_pos hd]; exact hneut x hd
    · rw [if_neg hd]; exact hbot x (fun h => hm ((word_matches_unique_cell x g).mpr h)) hd

/-- Normalized literal `y_j = P^{s_j} x_j` for a support coordinate `j ∈ C`. -/
def normLit {k n : Nat} (g : Cell k n) (j : Fin n) : CloneTerm n :=
  litTerm j (g.coordSign j)

theorem leafCount_normLit {k n : Nat} (g : Cell k n) (j : Fin n) :
    leafCount (normLit g j) = 1 := leafCount_litTerm j _

theorem eval_normLit_rep {k n : Nat} (g : Cell k n) {r : Fin g.blocks} {j : Fin n}
    (hj : g.inBlock r j = true) :
    evalTerm (embed g.rep) (normLit g j) = .atom (g.blockOrbit r) false := by
  simp only [normLit, evalTerm_litTerm, embed, g.inBlock_rep hj, embedAtom, Mk.invPBool_atom]
  cases g.coordSign j <;> rfl

theorem eval_normLit_atom {k n : Nat} (g : Cell k n) (x : Word k n) (j : Fin n) :
    Mk.isCarrierAtom (evalTerm (embed x) (normLit g j)) := by
  rw [normLit, evalTerm_litTerm, embed, ← embedAtom_invPBool]
  exact embedAtom_isCarrierAtom _

theorem eval_normLit_eq_neut_iff {k n : Nat} (g : Cell k n) (x : Word k n) (j : Fin n) :
    evalTerm (embed x) (normLit g j) = .neut ↔ x j = none := by
  rw [normLit, evalTerm_litTerm, embed, ← embedAtom_invPBool]
  cases h : x j <;> cases g.coordSign j <;> simp [invPRAtomBool, invPRAtom, embedAtom]

/-- Characterize `SameCell x g.rep` in terms of `x|_B = e^h` and normalized literals `y_j`. -/
theorem sameCell_iff_normLit {k n : Nat} (g : Cell k n) (x : Word k n) :
    SameCell x g.rep ↔
      (∀ v : Fin n, g.inB v = true → x v = none) ∧
      (∀ r : Fin g.blocks, ∀ j ∈ g.blockList r,
        evalTerm (embed x) (normLit g j) = evalTerm (embed x) (normLit g (g.repCoord r))) ∧
      (∀ r : Fin g.blocks, Mk.isNonFixed (evalTerm (embed x) (normLit g (g.repCoord r)))) ∧
      (∀ r1 r2 : Fin g.blocks, r1 ≠ r2 →
        ∀ o1 s1 o2 s2,
          evalTerm (embed x) (normLit g (g.repCoord r1)) = .atom o1 s1 →
          evalTerm (embed x) (normLit g (g.repCoord r2)) = .atom o2 s2 →
          o1 ≠ o2) := by
  have hrep_sign : ∀ r : Fin g.blocks, g.coordSign (g.repCoord r) = false := fun r => by
    simp [Cell.coordSign, g.repCoord_val r]
  constructor
  · intro hsc
    refine ⟨fun v hv => (hsc.1 v).mpr (g.embed_inB_true hv), ?_, ?_, ?_⟩
    · intro r j hj
      have hjb := (List.mem_filter.mp hj).2
      have hri := g.inBlock_rep hjb
      have hrr := g.repCoord_val r
      cases hxj : x j with
      | none => have := (hsc.1 j).mp hxj; rw [hri] at this; cases this
      | some obj =>
          cases hxr : x (g.repCoord r) with
          | none => have := (hsc.1 _).mp hxr; rw [hrr] at this; cases this
          | some obr =>
              have hp := hsc.2 j (g.repCoord r) obj.1 obr.1 obj.2 obr.2
                (g.blockOrbit r) ⟨r.val, Nat.lt_of_lt_of_le r.isLt (nonfixed_block_count_le g)⟩
                (g.coordSign j) false hxj hxr hri hrr
              have ho : obj.1 = obr.1 := hp.1.mpr (Fin.ext rfl)
              have hb := hp.2 ho
              simp only [normLit, evalTerm_litTerm, embed, hxj, hxr, hrep_sign r,
                         embedAtom, Mk.invPBool_atom, ho]
              cases h1 : obj.2 <;> cases h2 : obr.2 <;> cases h3 : g.coordSign j <;> simp_all
    · intro r
      cases hxr : x (g.repCoord r) with
      | none => have := (hsc.1 _).mp hxr; rw [g.repCoord_val r] at this; cases this
      | some obr =>
          simp [normLit, evalTerm_litTerm, embed, hxr, hrep_sign r, embedAtom, Mk.invPBool, Mk.isNonFixed]
    · intro r1 r2 hne o1 s1 o2 s2 h1 h2 heq
      subst heq
      cases hx1 : x (g.repCoord r1) with
      | none => simp [normLit, evalTerm_litTerm, embed, hx1, hrep_sign, embedAtom, Mk.invPBool] at h1
      | some ob1 =>
          cases hx2 : x (g.repCoord r2) with
          | none => simp [normLit, evalTerm_litTerm, embed, hx2, hrep_sign, embedAtom, Mk.invPBool] at h2
          | some ob2 =>
              simp only [normLit, evalTerm_litTerm, embed, hx1, hx2, hrep_sign, embedAtom, Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
              injection h1 with ho1 _; injection h2 with ho2 _
              have hp := (hsc.2 _ _ ob1.1 ob2.1 ob1.2 ob2.2 _ _ false false hx1 hx2
                (g.repCoord_val r1) (g.repCoord_val r2)).1.mp (ho1.trans ho2.symm)
              have hv : r1.val = r2.val := congrArg (fun z : Fin k => z.val) hp
              exact hne (Fin.ext hv)
  · intro ⟨hB, hcls, hnf, hdiff⟩
    have hnone : ∀ i : Fin n, x i = none ↔ g.rep i = none := by
      intro i
      cases hri : g.rep i with
      | none => exact ⟨fun _ => rfl, fun _ => hB i (by simp [Cell.inB, hri])⟩
      | some ob =>
          let r : Fin g.blocks := ⟨ob.1.val, g.orbit_lt_blocks i ob.1 ob.2 hri⟩
          have hi_in : i ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [Cell.inBlock, hri, r]⟩
          constructor
          · intro hxi
            have he := hcls r i hi_in
            rw [(eval_normLit_eq_neut_iff g x i).mpr hxi] at he
            have := hnf r; rw [← he] at this; cases this
          · intro hc; cases hc
    refine ⟨hnone, ?_⟩
    intro i j oi oj bi bj oi' oj' bi' bj' hxi hxj hri hrj
    let ri : Fin g.blocks := ⟨oi'.val, g.orbit_lt_blocks i oi' bi' hri⟩
    let rj : Fin g.blocks := ⟨oj'.val, g.orbit_lt_blocks j oj' bj' hrj⟩
    have hi_in : i ∈ g.blockList ri := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [Cell.inBlock, hri, ri]⟩
    have hj_in : j ∈ g.blockList rj := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, rj]⟩
    have hci := hcls ri i hi_in
    have hcj := hcls rj j hj_in
    have hvi : evalTerm (embed x) (normLit g i) = .atom oi (xor bi' bi) := by
      simp [normLit, evalTerm_litTerm, embed, hxi, Cell.coordSign, hri, embedAtom, Mk.invPBool_atom]
    have hvj : evalTerm (embed x) (normLit g j) = .atom oj (xor bj' bj) := by
      simp [normLit, evalTerm_litTerm, embed, hxj, Cell.coordSign, hrj, embedAtom, Mk.invPBool_atom]
    rw [hvi] at hci; rw [hvj] at hcj
    have hro : oi = oj ↔ oi' = oj' := by
      constructor
      · intro heq
        by_cases hr : ri = rj
        · exact Fin.ext (congrArg (fun z : Fin g.blocks => z.val) hr)
        · exact absurd heq (hdiff ri rj hr _ _ _ _ hci.symm hcj.symm)
      · intro heq
        have hr : ri = rj := Fin.ext (congrArg (fun z : Fin k => z.val) heq)
        rw [hr] at hci
        have hm := hci.trans hcj.symm; injection hm
    refine ⟨hro, fun heq => ?_⟩
    have hr : ri = rj := Fin.ext (congrArg (fun z : Fin k => z.val) (hro.mp heq))
    rw [hr] at hci
    have hm := hci.trans hcj.symm; injection hm with _ hsb
    cases bi <;> cases bj <;> cases bi' <;> cases bj' <;> simp_all

end OddFlatGuardComplexity