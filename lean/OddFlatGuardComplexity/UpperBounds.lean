/-
  OddFlatGuardComplexity.UpperBounds — Explicit exact guard constructions:
  - Theorem T1 upper bounds (`b = 1`, all 3 regimes).
  - `gammaStar` (`b ≥ 2`, `h = 0` and `h ≥ 1`) with exactness, exact leaf count
    `4b^2 + 2(n - b)`, and exact savings over Release #24 Proposition 3.3.
  - Theorem T4: `AdmissibleE`, `gammaEmb` for `b = 3`, `b = 4`, `b ≥ 5` with
    `3 ≤ q ≤ b`, exactness and exact leaf count `4b^2 + 2(m - b) + s_E - q`,
    plus all 5 explicit `AdmissibleE` families (`q = 3, h ∈ {2,3,4,5}` and
    general `q ≥ 3, h ≥ q*(q - 1)`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.Guards

namespace OddFlatGuardComplexity

/-! ### 1. Shared building blocks: block conjunction `blockConj` and neutral conjunction `neutGuard` -/

/-- `Z_r = ⋀_{j ∈ C_r} y_j` (fallback `y_{r_r}` for the unreachable empty list). -/
def blockConj {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : CloneTerm n :=
  match g.blockList r with
  | [] => normLit g (g.repCoord r)
  | j :: js => meetAll (normLit g j) (js.map (normLit g))

/-- Representative literal `u_r = y_{r_r}` (note `coordSign (repCoord r) = false`). -/
def repLit {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : CloneTerm n :=
  .var (g.repCoord r)

theorem eval_repLit_eq_norm {k n : Nat} (g : Cell k n) (x : Word k n) (r : Fin g.blocks) :
    evalTerm (embed x) (repLit g r) = evalTerm (embed x) (normLit g (g.repCoord r)) := by
  have hs : g.coordSign (g.repCoord r) = false := by simp [Cell.coordSign, g.repCoord_val r]
  simp [repLit, normLit, evalTerm_litTerm, evalTerm, hs, Mk.invPBool]

theorem leafCount_blockConj {k n : Nat} (g : Cell k n) (r : Fin g.blocks) :
    leafCount (blockConj g r) = g.blockSize r := by
  have hne := g.blockList_ne_nil r
  unfold blockConj Cell.blockSize
  cases hb : g.blockList r with
  | nil => exact absurd hb hne
  | cons j js =>
      rw [leafCount_meetAll, leafCount_normLit, sumNat_map]
      simp only [leafCount_normLit, sumNat_const, List.length_cons, Nat.one_mul]; omega

theorem eval_blockConj_spec {k n : Nat} (g : Cell k n) (x : Word k n) (r : Fin g.blocks) :
    (∀ j ∈ g.blockList r, evalTerm (embed x) (normLit g j) = evalTerm (embed x) (repLit g r)) →
    evalTerm (embed x) (blockConj g r) = evalTerm (embed x) (repLit g r) := by
  intro hall
  have hne := g.blockList_ne_nil r
  unfold blockConj
  cases hb : g.blockList r with
  | nil => exact absurd hb hne
  | cons j js =>
      rw [hb] at hall
      apply evalTerm_meetAll_eq_const
      · exact hall j (List.Mem.head _)
      · intro t ht; rcases List.mem_map.mp ht with ⟨j', hj', rfl⟩
        exact hall j' (List.Mem.tail _ hj')

theorem eval_blockConj_cases {k n : Nat} (g : Cell k n) (x : Word k n) (r : Fin g.blocks) :
    ((∀ j ∈ g.blockList r, evalTerm (embed x) (normLit g j) = evalTerm (embed x) (repLit g r)) ∧
      evalTerm (embed x) (blockConj g r) = evalTerm (embed x) (repLit g r)) ∨
    evalTerm (embed x) (blockConj g r) = .bot := by
  have hne := g.blockList_ne_nil r
  have hrep_in : g.repCoord r ∈ g.blockList r :=
    List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r⟩
  unfold blockConj at *
  cases hb : g.blockList r with
  | nil => exact absurd hb hne
  | cons j js =>
      rw [hb] at hrep_in
      have hat := eval_meetAll_atoms_or_bot (embed x) (normLit g j) (js.map (normLit g))
        (eval_normLit_atom g x j) (fun t ht => by rcases List.mem_map.mp ht with ⟨j', _, rfl⟩; exact eval_normLit_atom g x j')
      rcases hat with ha | hbot
      · left
        have hall := eval_litConj_atoms (embed x) (normLit g j :: js.map (normLit g))
          (fun t ht => by cases ht with | head => exact eval_normLit_atom g x j | tail _ hm => rcases List.mem_map.mp hm with ⟨j', _, rfl⟩; exact eval_normLit_atom g x j')
          (normLit g j) (js.map (normLit g)) rfl _ ha rfl
        have hmem_lit : ∀ j' ∈ j :: js, normLit g j' ∈ normLit g j :: js.map (normLit g) := fun j' hj' => by
          cases hj' with | head => exact List.Mem.head _ | tail _ hm => exact List.Mem.tail _ (List.mem_map.mpr ⟨j', hm, rfl⟩)
        have hrep_eq := hall (normLit g (g.repCoord r)) (hmem_lit _ hrep_in)
        rw [← eval_repLit_eq_norm] at hrep_eq
        exact ⟨fun j' hj' => (hall _ (hmem_lit j' hj')).trans hrep_eq.symm, hrep_eq.symm⟩
      · exact Or.inr hbot

/-- `E = (⋀_{v ∈ B} x_v) ∧ P x_{v_0}` for nonempty neutral block `v_0 :: vs`. -/
def neutGuard {n : Nat} (v0 : Fin n) (vs : List (Fin n)) : CloneTerm n :=
  .meet (meetAll (.var v0) (vs.map .var)) (.invP (.var v0))

theorem leafCount_neutGuard {n : Nat} (v0 : Fin n) (vs : List (Fin n)) :
    leafCount (neutGuard v0 vs) = vs.length + 2 := by
  simp only [neutGuard, leafCount, leafCount_meetAll, sumNat_map]
  change 1 + sumNat (fun _ => 1) vs + 1 = vs.length + 2
  rw [sumNat_const, Nat.one_mul]; omega

theorem eval_neutGuard {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n)) :
    ((∀ v ∈ v0 :: vs, x v = none) → evalTerm (embed x) (neutGuard v0 vs) = .neut) ∧
    ((∃ v ∈ v0 :: vs, x v ≠ none) → evalTerm (embed x) (neutGuard v0 vs) = .bot) := by
  constructor
  · intro hall
    have hm : evalTerm (embed x) (meetAll (.var v0) (vs.map .var)) = .neut := by
      apply evalTerm_meetAll_eq_const
      · simp [evalTerm, embed, hall v0 (List.Mem.head _), embedAtom]
      · intro t ht; rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
        simp [evalTerm, embed, hall v (List.Mem.tail _ hv), embedAtom]
    simp [neutGuard, evalTerm, hm, embed, hall v0 (List.Mem.head _), embedAtom, Mk.invP, Mk.meet_self]
  · intro ⟨v, hv, hne⟩
    have hm := evalTerm_meetAll_le (embed x) (embed x v) (Or.inl (embedAtom_isCarrierAtom (x v)))
      (.var v0) (vs.map .var)
      (by cases hv with | head => exact Or.inl rfl | tail _ hm' => exact Or.inr ⟨.var v, List.mem_map.mpr ⟨v, hm', rfl⟩, rfl⟩)
    cases hxv : x v with
    | none => exact absurd hxv hne
    | some ob =>
        simp only [neutGuard, evalTerm]
        rcases hm with he | hb
        · rw [he]
          simp only [embed, hxv, embedAtom]
          cases hx0 : x v0 with
          | none =>
              simp only [embedAtom, Mk.invP]
              exact Mk.meet_ne_atoms _ _ trivial trivial (fun h => by cases h)
          | some ob0 =>
              simp only [embedAtom, Mk.invP]
              by_cases hc : Mk.atom ob.1 ob.2 = Mk.atom ob0.1 (!ob0.2)
              · -- also x v0 ≠ x v, so meetAll was actually bot!
                have hm0 := evalTerm_meetAll_le (embed x) (embed x v0) (Or.inl (embedAtom_isCarrierAtom (x v0)))
                  (.var v0) (vs.map .var) (Or.inl rfl)
                rw [he] at hm0
                rcases hm0 with he0 | hb0
                · simp only [embed, hxv, hx0, embedAtom] at he0
                  rw [he0] at hc; injection hc with _ hs; cases ob0.2 <;> simp at hs
                · simp [embed, hxv, embedAtom] at hb0
              · exact Mk.meet_ne_atoms _ _ trivial trivial hc
        · rw [hb, Mk.meet_bot_left]

/-- Constructive `∃` for non-matching `Word` against `SameCell`: checks each condition via `List.any`. -/
private theorem classify_word_blocks {k n : Nat} (g : Cell k n) (x : Word k n)
    (hnd : ¬ g.disjointSupport x) :
    (∃ r : Fin g.blocks, evalTerm (embed x) (blockConj g r) = .bot) ∨
    ((∀ r : Fin g.blocks,
        (∀ j ∈ g.blockList r, evalTerm (embed x) (normLit g j) = evalTerm (embed x) (repLit g r)) ∧
        evalTerm (embed x) (blockConj g r) = evalTerm (embed x) (repLit g r)) ∧
      ((∃ r1 r2 : Fin g.blocks, r1 ≠ r2 ∧ ∃ o s1 s2,
          x (g.repCoord r1) = some (o, s1) ∧ x (g.repCoord r2) = some (o, s2)) ∨
       ((∀ r1 r2 : Fin g.blocks, r1 ≠ r2 → ∀ o1 s1 o2 s2,
          x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2) ∧
        ((∃ r1 : Fin g.blocks, x (g.repCoord r1) ≠ none) ∧
         ((∃ r0 : Fin g.blocks, x (g.repCoord r0) = none) ∨
          (∀ r : Fin g.blocks, x (g.repCoord r) ≠ none)))))) := by
  by_cases hbot : (List.finRange g.blocks).any (fun r => decide (evalTerm (embed x) (blockConj g r) = .bot)) = true
  · obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hbot
    exact Or.inl ⟨r, decide_eq_true_iff.mp hr⟩
  · right
    have hall_ok : ∀ r : Fin g.blocks,
        (∀ j ∈ g.blockList r, evalTerm (embed x) (normLit g j) = evalTerm (embed x) (repLit g r)) ∧
        evalTerm (embed x) (blockConj g r) = evalTerm (embed x) (repLit g r) := by
      intro r
      rcases eval_blockConj_cases g x r with h | hb
      · exact h
      · exfalso; exact hbot (List.any_eq_true.mpr ⟨r, List.mem_finRange r, decide_eq_true_iff.mpr hb⟩)
    refine ⟨hall_ok, ?_⟩
    by_cases hmerge : (List.finRange g.blocks).any (fun r1 => (List.finRange g.blocks).any (fun r2 =>
        !decide (r1 = r2) && match x (g.repCoord r1), x (g.repCoord r2) with
          | some (o1, _), some (o2, _) => decide (o1 = o2)
          | _, _ => false)) = true
    · left
      obtain ⟨r1, _, h1⟩ := List.any_eq_true.mp hmerge
      obtain ⟨r2, _, h2⟩ := List.any_eq_true.mp h1
      obtain ⟨hne, hm⟩ := Bool.and_eq_true _ _ |>.mp h2
      cases hx1 : x (g.repCoord r1) with
      | none => rw [hx1] at hm; cases hm
      | some ob1 =>
          cases hx2 : x (g.repCoord r2) with
          | none => rw [hx1, hx2] at hm; cases hm
          | some ob2 =>
              rw [hx1, hx2] at hm
              have ho : ob1.1 = ob2.1 := decide_eq_true_iff.mp hm
              exact ⟨r1, r2, by simpa using hne, ob1.1, ob1.2, ob2.2, hx1, by rw [ho]; exact hx2⟩
    · right
      have hdiff : ∀ r1 r2 : Fin g.blocks, r1 ≠ r2 → ∀ o1 s1 o2 s2,
          x (g.repCoord r1) = some (o1, s1) → x (g.repCoord r2) = some (o2, s2) → o1 ≠ o2 := by
        intro r1 r2 hne o1 s1 o2 s2 hx1 hx2 ho; apply hmerge
        exact List.any_eq_true.mpr ⟨r1, List.mem_finRange r1,
          List.any_eq_true.mpr ⟨r2, List.mem_finRange r2, by simp [hne, hx1, hx2, ho]⟩⟩
      have hex_some : ∃ r1 : Fin g.blocks, x (g.repCoord r1) ≠ none := by
        cases hs : (List.finRange g.blocks).any (fun r => (x (g.repCoord r)).isSome)
        · exfalso; apply hnd; intro j hj
          cases hrj : g.rep j with
          | none => simp [Cell.inB, hrj] at hj
          | some ob =>
              let r : Fin g.blocks := ⟨ob.1.val, g.orbit_lt_blocks j ob.1 ob.2 hrj⟩
              have hxr : x (g.repCoord r) = none := by
                have := List.any_eq_false.mp hs r (List.mem_finRange r)
                cases h : x (g.repCoord r) <;> simp_all
              have hj_in : j ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, r]⟩
              have he := (hall_ok r).1 j hj_in
              rw [repLit, evalTerm, embed, hxr, embedAtom] at he
              exact (eval_normLit_eq_neut_iff g x j).mp he
        · obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hs
          exact ⟨r, by cases h : x (g.repCoord r) <;> simp_all⟩
      refine ⟨hdiff, hex_some, ?_⟩
      cases hn : (List.finRange g.blocks).any (fun r => (x (g.repCoord r)).isNone)
      · right; intro r hxr
        have := List.any_eq_false.mp hn r (List.mem_finRange r); rw [hxr] at this; exact this rfl
      · left; obtain ⟨r, _, hr⟩ := List.any_eq_true.mp hn
        exact ⟨r, by cases h : x (g.repCoord r) <;> simp_all⟩

private theorem exists_neutral_not_none {k n : Nat} (g : Cell k n) (x : Word k n)
    (hnot : ¬ ∀ v : Fin n, g.inB v = true → x v = none) :
    ∃ v ∈ g.neutralList, x v ≠ none := by
  cases ha : g.neutralList.any (fun v => (x v).isSome)
  · exfalso; apply hnot; intro v hv
    have := List.any_eq_false.mp ha v (List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩)
    cases h : x v <;> simp_all
  · obtain ⟨v, hv, hs⟩ := List.any_eq_true.mp ha
    exact ⟨v, hv, by cases h : x v <;> simp_all⟩

/-! ### 2. Theorem T1 Upper Bounds (`b = 1`) -/

def t1GuardEven {k n : Nat} (g : Cell k n) : CloneTerm n :=
  nuTerm (blockConj g ⟨0, g.hblocks_pos⟩)

def t1GuardMixedSingle {k n : Nat} (g : Cell k n) : CloneTerm n :=
  match g.neutralList with
  | [] => t1GuardEven g
  | v0 :: vs =>
      let eT := neutGuard v0 vs
      let y := repLit g ⟨0, g.hblocks_pos⟩
      .meet (.join eT y) (.join eT (.invP y))

def t1GuardMixedMulti {k n : Nat} (g : Cell k n) : CloneTerm n :=
  match g.neutralList with
  | [] => t1GuardEven g
  | v0 :: vs =>
      let eT := neutGuard v0 vs
      let y := repLit g ⟨0, g.hblocks_pos⟩
      let z := blockConj g ⟨0, g.hblocks_pos⟩
      .meet (nuTerm z) (.meet (.join eT y) (.join eT (.invP y)))

private theorem eval_e_join_pair {k n : Nat} (x : Word k n) (eT y : CloneTerm n)
    (he : evalTerm (embed x) eT = .neut ∨ evalTerm (embed x) eT = .bot) :
    (evalTerm (embed x) y = .neut → evalTerm (embed x) (.meet (.join eT y) (.join eT (.invP y))) = .neut) ∧
    (Mk.isNonFixed (evalTerm (embed x) y) → evalTerm (embed x) eT = .neut →
      evalTerm (embed x) (.meet (.join eT y) (.join eT (.invP y))) = .top) ∧
    (Mk.isNonFixed (evalTerm (embed x) y) → evalTerm (embed x) eT = .bot →
      evalTerm (embed x) (.meet (.join eT y) (.join eT (.invP y))) = .bot) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hy; simp only [evalTerm, hy, Mk.invP]
    rcases he with h | h <;> rw [h]
    · simp [Mk.join_self, Mk.meet_self]
    · simp [Mk.join_bot_left, Mk.meet_self]
  · intro hy hen; simp only [evalTerm, hen]
    cases hye : evalTerm (embed x) y with
    | bot | top | neut => rw [hye] at hy; cases hy
    | atom o s =>
        simp only [Mk.invP]
        rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h),
            Mk.join_ne_atoms .neut (.atom o (!s)) trivial trivial (fun h => by cases h), Mk.meet_self]
  · intro hy heb; simp only [evalTerm, heb, Mk.join_bot_left]
    cases hye : evalTerm (embed x) y with
    | bot | top | neut => rw [hye] at hy; cases hy
    | atom o s =>
        simp only [Mk.invP]
        exact Mk.meet_ne_atoms _ _ trivial trivial (fun h => by injection h with _ hs; cases s <;> simp at hs)

theorem t1GuardEven_spec {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) (hh : g.hLen = 0) :
    IsExactGuardFor g (t1GuardEven g) ∧ leafCount (t1GuardEven g) = 2 * n := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm : g.mLen = g.blockSize r0 := g.b1_mLen_eq_blockSize hb
  have hmn : g.hLen + g.mLen = n := g.hLen_add_mLen
  have hleaf : leafCount (t1GuardEven g) = 2 * n := by
    simp only [t1GuardEven, leafCount_nuTerm, leafCount_blockConj]; dsimp only [r0] at hrm; omega
  refine ⟨isExactGuardFor_of_cases ?_ ?_ ?_, hleaf⟩
  · intro x hsc
    obtain ⟨_, hcls, hnf, _⟩ := (sameCell_iff_normLit g x).mp hsc
    have hz := eval_blockConj_spec g x r0 (fun j hj => by rw [eval_repLit_eq_norm]; exact hcls r0 j hj)
    have hnf' := hnf r0; rw [← eval_repLit_eq_norm] at hnf'
    simp only [t1GuardEven, nuTerm, evalTerm]
    change Mk.join (evalTerm (embed x) (blockConj g r0)) (evalTerm (embed x) (blockConj g r0)).invP = .top
    rw [hz]
    exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hnf')
      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf')) (Mk.invP_ne_self_of_nonFixed _ hnf').symm
  · intro x hd
    have hxr : evalTerm (embed x) (repLit g r0) = .neut := by
      simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false r0), embedAtom]
    have hz := eval_blockConj_spec g x r0 (fun j hj => by
      rw [hxr, (eval_normLit_eq_neut_iff g x j).mpr (hd j (g.inBlock_inB_false (List.mem_filter.mp hj).2))])
    simp only [t1GuardEven, nuTerm, evalTerm]
    change Mk.join (evalTerm (embed x) (blockConj g r0)) (evalTerm (embed x) (blockConj g r0)).invP = .neut
    rw [hz, hxr]; simp [Mk.invP, Mk.join_self]
  · intro x hns hnd
    rcases classify_word_blocks g x hnd with ⟨r, hrb⟩ | ⟨hall, hrest⟩
    · have : r = r0 := Fin.ext (by omega); subst this
      simp only [t1GuardEven, nuTerm, evalTerm]
      change Mk.join (evalTerm (embed x) (blockConj g r0)) (evalTerm (embed x) (blockConj g r0)).invP = .bot
      rw [hrb]; simp [Mk.invP, Mk.join_self]
    · exfalso; apply hns; rw [sameCell_iff_normLit]
      have hB : ∀ v, g.inB v = true → x v = none := fun v hv => by
        have hmem : v ∈ g.neutralList := List.mem_filter.mpr ⟨List.mem_finRange v, hv⟩
        have hlen := List.length_pos_of_mem hmem; unfold Cell.hLen at hh; omega
      have huniq : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by omega)
      rcases hrest with ⟨r1, r2, hne, _⟩ | ⟨_, ⟨r1, hr1⟩, hnone | hfull⟩
      · exact absurd ((huniq r1).trans (huniq r2).symm) hne
      · obtain ⟨r0', hr0'⟩ := hnone; rw [huniq r1] at hr1; rw [huniq r0'] at hr0'; exact absurd hr0' hr1
      · refine ⟨hB, fun r j hj => by rw [← eval_repLit_eq_norm]; exact (hall r).1 j hj, fun r => ?_, fun r1 r2 hne => absurd ((huniq r1).trans (huniq r2).symm) hne⟩
        rw [← eval_repLit_eq_norm, repLit, evalTerm, embed]
        cases h : x (g.repCoord r) with | none => exact absurd h (hfull r) | some _ => trivial

theorem t1GuardMixedSingle_spec {k n : Nat} (g : Cell k n) (hb : g.blocks = 1)
    (hh : 1 ≤ g.hLen) (hc : g.blockSize ⟨0, g.hblocks_pos⟩ = 1) :
    IsExactGuardFor g (t1GuardMixedSingle g) ∧ leafCount (t1GuardMixedSingle g) = 2 * n + 2 := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm : g.mLen = g.blockSize r0 := g.b1_mLen_eq_blockSize hb
  have hmn : g.hLen + g.mLen = n := g.hLen_add_mLen
  cases hnl : g.neutralList with
  | nil => simp [Cell.hLen, hnl] at hh
  | cons v0 vs =>
      have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
      have hleaf : leafCount (t1GuardMixedSingle g) = 2 * n + 2 := by
        simp only [t1GuardMixedSingle, hnl, leafCount, repLit, leafCount_neutGuard]; dsimp only [r0] at hrm; omega
      refine ⟨isExactGuardFor_of_cases ?_ ?_ ?_, hleaf⟩
      · intro x hsc
        obtain ⟨hB, _, hnf, _⟩ := (sameCell_iff_normLit g x).mp hsc
        have he := (eval_neutGuard x v0 vs).1 (fun v hv => hB v (List.mem_filter.mp (hnl ▸ hv)).2)
        have hnf' := hnf r0; rw [← eval_repLit_eq_norm] at hnf'
        simp only [t1GuardMixedSingle, hnl]
        exact (eval_e_join_pair x _ _ (Or.inl he)).2.1 hnf' he
      · intro x hd
        have he_or : evalTerm (embed x) (neutGuard v0 vs) = .neut ∨ evalTerm (embed x) (neutGuard v0 vs) = .bot := by
          rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with ha | ⟨v, hv, hxv⟩
          · exact Or.inl ((eval_neutGuard x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (ha w hw)))
          · exact Or.inr ((eval_neutGuard x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩)
        have hy : evalTerm (embed x) (repLit g r0) = .neut := by
          simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false r0), embedAtom]
        simp only [t1GuardMixedSingle, hnl]
        exact (eval_e_join_pair x _ _ he_or).1 hy
      · intro x hns hnd
        have huniq_b : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by omega)
        have huniq_j : ∀ j ∈ g.blockList r0, j = g.repCoord r0 := by
          intro j hj
          have hr_in : g.repCoord r0 ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock r0⟩
          unfold Cell.blockSize at hc
          cases hbl : g.blockList r0 with
          | nil => rw [hbl] at hc; cases hc
          | cons a as =>
              cases as with
              | cons _ _ => rw [hbl] at hc; cases hc
              | nil =>
                  rw [hbl] at hj hr_in
                  cases hj with | tail _ h => cases h | head =>
                  cases hr_in with | tail _ h => cases h | head => rfl
        have hy_nf : Mk.isNonFixed (evalTerm (embed x) (repLit g r0)) := by
          simp only [repLit, evalTerm, embed]
          cases hxr : x (g.repCoord r0) with
          | some _ => trivial
          | none =>
              exfalso; apply hnd; intro j hj
              cases hrj : g.rep j with
              | none => simp [Cell.inB, hrj] at hj
              | some ob =>
                  have r_lt := g.orbit_lt_blocks j ob.1 ob.2 hrj
                  have hj_in : j ∈ g.blockList r0 := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, r0]; omega⟩
                  rw [huniq_j j hj_in]; exact hxr
        have hexB : ∃ v ∈ v0 :: vs, x v ≠ none := by
          rw [← hnl]; apply exists_neutral_not_none; intro hB
          apply hns; rw [sameCell_iff_normLit]
          refine ⟨hB, fun r j hj => by rw [huniq_b r] at hj ⊢; rw [huniq_j j hj],
            fun r => by rw [huniq_b r, ← eval_repLit_eq_norm]; exact hy_nf,
            fun r1 r2 hne => absurd ((huniq_b r1).trans (huniq_b r2).symm) hne⟩
        have heb := (eval_neutGuard x v0 vs).2 hexB
        simp only [t1GuardMixedSingle, hnl]
        exact (eval_e_join_pair x _ _ (Or.inr heb)).2.2 hy_nf heb

theorem t1GuardMixedMulti_spec {k n : Nat} (g : Cell k n) (hb : g.blocks = 1)
    (hh : 1 ≤ g.hLen) :
    IsExactGuardFor g (t1GuardMixedMulti g) ∧ leafCount (t1GuardMixedMulti g) = 2 * n + 4 := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm : g.mLen = g.blockSize r0 := g.b1_mLen_eq_blockSize hb
  have hmn : g.hLen + g.mLen = n := g.hLen_add_mLen
  cases hnl : g.neutralList with
  | nil => simp [Cell.hLen, hnl] at hh
  | cons v0 vs =>
      have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
      have hleaf : leafCount (t1GuardMixedMulti g) = 2 * n + 4 := by
        simp only [t1GuardMixedMulti, hnl, leafCount, leafCount_nuTerm, leafCount_blockConj,
                   repLit, leafCount_neutGuard]; dsimp only [r0] at hrm; omega
      refine ⟨isExactGuardFor_of_cases ?_ ?_ ?_, hleaf⟩
      · intro x hsc
        obtain ⟨hB, hcls, hnf, _⟩ := (sameCell_iff_normLit g x).mp hsc
        have he := (eval_neutGuard x v0 vs).1 (fun v hv => hB v (List.mem_filter.mp (hnl ▸ hv)).2)
        have hz := eval_blockConj_spec g x r0 (fun j hj => by rw [eval_repLit_eq_norm]; exact hcls r0 j hj)
        have hnf' := hnf r0; rw [← eval_repLit_eq_norm] at hnf'
        have hnu : evalTerm (embed x) (nuTerm (blockConj g r0)) = .top := by
          simp only [nuTerm, evalTerm, hz]
          exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hnf')
            (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf')) (Mk.invP_ne_self_of_nonFixed _ hnf').symm
        simp only [t1GuardMixedMulti, hnl, evalTerm]
        change Mk.meet (evalTerm (embed x) (nuTerm (blockConj g r0)))
          (evalTerm (embed x) (.meet (.join (neutGuard v0 vs) (repLit g r0)) (.join (neutGuard v0 vs) (.invP (repLit g r0))))) = .top
        rw [hnu, (eval_e_join_pair x _ _ (Or.inl he)).2.1 hnf' he, Mk.meet_self]
      · intro x hd
        have he_or : evalTerm (embed x) (neutGuard v0 vs) = .neut ∨ evalTerm (embed x) (neutGuard v0 vs) = .bot := by
          rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with ha | ⟨v, hv, hxv⟩
          · exact Or.inl ((eval_neutGuard x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (ha w hw)))
          · exact Or.inr ((eval_neutGuard x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩)
        have hy : evalTerm (embed x) (repLit g r0) = .neut := by
          simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false r0), embedAtom]
        have hz := eval_blockConj_spec g x r0 (fun j hj => by
          rw [hy, (eval_normLit_eq_neut_iff g x j).mpr (hd j (g.inBlock_inB_false (List.mem_filter.mp hj).2))])
        have hnu : evalTerm (embed x) (nuTerm (blockConj g r0)) = .neut := by
          simp only [nuTerm, evalTerm]; rw [hz, hy]; rfl
        simp only [t1GuardMixedMulti, hnl]
        change Mk.meet (evalTerm (embed x) (nuTerm (blockConj g r0)))
          (evalTerm (embed x) (.meet (.join (neutGuard v0 vs) (repLit g r0)) (.join (neutGuard v0 vs) (.invP (repLit g r0))))) = .neut
        rw [hnu, (eval_e_join_pair x _ _ he_or).1 hy, Mk.meet_self]
      · intro x hns hnd
        have huniq_b : ∀ r : Fin g.blocks, r = r0 := fun r => Fin.ext (by omega)
        simp only [t1GuardMixedMulti, hnl]
        rcases classify_word_blocks g x hnd with ⟨r, hrb⟩ | ⟨hall, hrest⟩
        · rw [huniq_b r] at hrb
          change Mk.meet (evalTerm (embed x) (nuTerm (blockConj g r0))) _ = .bot
          rw [show evalTerm (embed x) (nuTerm (blockConj g r0)) = .bot by simp [nuTerm, evalTerm, hrb, Mk.invP, Mk.join_self],
              Mk.meet_bot_left]
        · rcases hrest with ⟨r1, r2, hne, _⟩ | ⟨_, ⟨r1, hr1⟩, hnone | hfull⟩
          · exact absurd ((huniq_b r1).trans (huniq_b r2).symm) hne
          · obtain ⟨r', hr'⟩ := hnone; rw [huniq_b r1] at hr1; rw [huniq_b r'] at hr'; exact absurd hr' hr1
          · have hy_nf : Mk.isNonFixed (evalTerm (embed x) (repLit g r0)) := by
              simp only [repLit, evalTerm, embed]
              cases h : x (g.repCoord r0) with | none => exact absurd h (hfull r0) | some _ => trivial
            have hexB : ∃ v ∈ v0 :: vs, x v ≠ none := by
              rw [← hnl]; apply exists_neutral_not_none; intro hB
              apply hns; rw [sameCell_iff_normLit]
              exact ⟨hB, fun r j hj => by rw [← eval_repLit_eq_norm]; exact (hall r).1 j hj,
                fun r => by rw [huniq_b r, ← eval_repLit_eq_norm]; exact hy_nf,
                fun r1 r2 hne => absurd ((huniq_b r1).trans (huniq_b r2).symm) hne⟩
            have heb := (eval_neutGuard x v0 vs).2 hexB
            change Mk.meet _ (evalTerm (embed x) (.meet (.join (neutGuard v0 vs) (repLit g r0)) (.join (neutGuard v0 vs) (.invP (repLit g r0))))) = .bot
            rw [(eval_e_join_pair x _ _ (Or.inr heb)).2.2 hy_nf heb, Mk.meet_bot_right]

/-! ### 3. `Gamma_*` Construction (`b ≥ 2`, `h = 0` and `h ≥ 1`) -/

/-- Cyclic successor in `Fin b` (for `b ≥ 1`). -/
def cycShift {b : Nat} (hb : 0 < b) (i : Fin b) (d : Nat) : Fin b :=
  ⟨(i.val + d) % b, Nat.mod_lt _ hb⟩

theorem cycShift_succ_eq_zero_or {b : Nat} (hb : 0 < b) (i : Fin b) :
    (cycShift hb i 1).val = (i.val + 1) % b := rfl

private theorem cyclic_transition_fin {b : Nat} (hb : 0 < b) (w : Fin b → Bool)
    (ht : ∃ i, w i = true) (hf : ∃ j, w j = false) :
    ∃ i : Fin b, w i = true ∧ w (cycShift hb i 1) = false := by
  by_cases ha : (List.finRange b).any (fun i => w i && !w (cycShift hb i 1)) = true
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp ha
    exact ⟨i, (Bool.and_eq_true _ _ |>.mp hi).1, by simpa using (Bool.and_eq_true _ _ |>.mp hi).2⟩
  · exfalso
    have hstep : ∀ i : Fin b, w i = true → w (cycShift hb i 1) = true := by
      intro i hi
      cases hn : w (cycShift hb i 1)
      · exact absurd (List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hi, hn]⟩) ha
      · rfl
    have hiter : ∀ (d : Nat) (i : Fin b), w i = true → w (cycShift hb i d) = true := by
      intro d; induction d with
      | zero => intro i hi; simpa [cycShift, Nat.mod_eq_of_lt i.isLt] using hi
      | succ d ih =>
          intro i hi
          have h1 := hstep (cycShift hb i d) (ih i hi)
          have heq : cycShift hb (cycShift hb i d) 1 = cycShift hb i (d + 1) := by
            apply Fin.ext; dsimp [cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rwa [heq] at h1
    obtain ⟨i, hi⟩ := ht; obtain ⟨j, hj⟩ := hf
    have hmod := hiter (b + j.val - i.val) i hi
    have heq : cycShift hb i (b + j.val - i.val) = j := by
      apply Fin.ext; dsimp [cycShift]
      have : i.val + (b + j.val - i.val) = j.val + b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    rw [heq, hj] at hmod; cases hmod

def gammaStarQ {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : CloneTerm n :=
  let nxt := repLit g (cycShift g.hblocks_pos i 1)
  match g.neutralList with
  | [] => nuTerm nxt
  | v0 :: vs => if i.val < 2 then .join (neutGuard v0 vs) nxt else nuTerm nxt

def gammaStarF {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : CloneTerm n :=
  let z := blockConj g i
  .join z (.meet (.invP z) (gammaStarQ g i))

def gammaStar {k n : Nat} (g : Cell k n) : CloneTerm n :=
  let fs := (List.finRange g.blocks).map (gammaStarF g)
  let dxs := (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))
  match fs with
  | [] => gammaStarF g ⟨0, g.hblocks_pos⟩
  | f0 :: fr => meetAll f0 (fr ++ dxs)

theorem gammaStar_leafCount {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) :
    leafCount (gammaStar g) = 4 * g.blocks * g.blocks + 2 * (n - g.blocks) := by
  have hfs_eq : sumNat leafCount ((List.finRange g.blocks).map (gammaStarF g)) = 2 * n + 2 * g.blocks := by
    rw [sumNat_map]
    have hterm : ∀ i : Fin g.blocks, leafCount (gammaStarF g i) = 2 * g.blockSize i + leafCount (gammaStarQ g i) := by
      intro i; simp only [gammaStarF, leafCount, leafCount_blockConj]; omega
    rw [sumNat_congr _ _ _ (fun i _ => hterm i), sumNat_add, sumNat_mul_left, g.sum_blockSize]
    have hq : sumNat (fun i => leafCount (gammaStarQ g i)) (List.finRange g.blocks) = 2 * g.hLen + 2 * g.blocks := by
      cases hnl : g.neutralList with
      | nil =>
          have hh : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
          rw [sumNat_congr _ (fun _ => 2) _ (fun i _ => by simp [gammaStarQ, hnl, leafCount_nuTerm, repLit, leafCount])]
          rw [sumNat_const, List.length_finRange]; omega
      | cons v0 vs =>
          have hh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
          let i0 : Fin g.blocks := ⟨0, by omega⟩
          let i1 : Fin g.blocks := ⟨1, by omega⟩
          rw [sumNat_congr _ (fun i => 2 + (if i = i0 then g.hLen else 0) + (if i = i1 then g.hLen else 0)) _
            (fun i _ => by
              simp only [gammaStarQ, hnl]
              by_cases h0 : i = i0
              · subst h0; simp [i0, i1, leafCount, leafCount_neutGuard, repLit]; omega
              · by_cases h1 : i = i1
                · subst h1; simp [i0, i1, leafCount, leafCount_neutGuard, repLit]; omega
                · have hge : ¬ i.val < 2 := by
                    intro hlt; have : i.val = 0 ∨ i.val = 1 := by omega
                    rcases this with h | h
                    · exact h0 (Fin.ext h)
                    · exact h1 (Fin.ext h)
                  simp [h0, h1, hge, leafCount_nuTerm, repLit, leafCount])]
          rw [sumNat_add, sumNat_add, sumNat_const, List.length_finRange,
              sumNat_ite_eq i0 g.hLen _ (List.nodup_finRange _),
              sumNat_ite_eq i1 g.hLen _ (List.nodup_finRange _),
              if_pos (List.mem_finRange i0), if_pos (List.mem_finRange i1)]; omega
    have hmn := g.hLen_add_mLen; omega
  have hdx_eq : sumNat leafCount ((allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))) =
      4 * (g.blocks * (g.blocks - 1)) := by
    rw [sumNat_map, sumNat_congr _ (fun _ => 8) _ (fun p _ => by simp [leafCount_dxTerm, repLit, leafCount])]
    rw [sumNat_const, allPairs_length, List.length_finRange]
    have := choose_two_mul_two g.blocks; omega
  have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
  have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
  have hbn := g.blocks_le_n
  unfold gammaStar
  cases hfs : (List.finRange g.blocks).map (gammaStarF g) with
  | nil =>
      have := congrArg List.length hfs; simp at this; omega
  | cons f0 fr =>
      rw [leafCount_meetAll, sumNat_append, hdx_eq]
      rw [hfs, sumNat_cons] at hfs_eq
      omega

private theorem gammaStar_meet_mem {k n : Nat} (g : Cell k n) (t : CloneTerm n)
    (f0 : CloneTerm n) (fr : List (CloneTerm n))
    (hfs : (List.finRange g.blocks).map (gammaStarF g) = f0 :: fr) :
    (t ∈ (List.finRange g.blocks).map (gammaStarF g) ∨
     t ∈ (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))) ↔
    (t = f0 ∨ t ∈ fr ++ (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))) := by
  rw [hfs, List.mem_cons, List.mem_append, or_assoc]

theorem gammaStar_exact {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) :
    IsExactGuardFor g (gammaStar g) := by
  let fs := (List.finRange g.blocks).map (gammaStarF g)
  let dxs := (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))
  cases hfs : fs with
  | nil => exfalso; have := congrArg List.length hfs; simp [fs] at this; omega
  | cons f0 fr =>
      have hgs : gammaStar g = meetAll f0 (fr ++ dxs) := by unfold gammaStar; simp [fs, dxs] at hfs ⊢; rw [hfs]
      have hmem_all : ∀ t, (t = f0 ∨ t ∈ fr ++ dxs) ↔ (t ∈ fs ∨ t ∈ dxs) := fun t => by
        rw [hfs, List.mem_cons, List.mem_append, or_assoc]
      have hF_neut : ∀ (x : Word k n) (i : Fin g.blocks), evalTerm (embed x) (blockConj g i) = .neut →
          evalTerm (embed x) (gammaStarF g i) = .neut := by
        intro x i hz; simp [gammaStarF, evalTerm, hz, Mk.invP, Mk.join_meet_absorb]
      have hF_bot : ∀ (x : Word k n) (i : Fin g.blocks), evalTerm (embed x) (blockConj g i) = .bot →
          evalTerm (embed x) (gammaStarF g i) = .bot := by
        intro x i hz; simp [gammaStarF, evalTerm, hz, Mk.invP, Mk.meet_bot_left, Mk.join_self]
      have hQ_eq : ∀ (x : Word k n) (i : Fin g.blocks),
          (∀ v ∈ g.neutralList, x v = none) →
          Mk.isNonFixed (evalTerm (embed x) (repLit g (cycShift g.hblocks_pos i 1))) →
          evalTerm (embed x) (gammaStarQ g i) = .top := by
        intro x i hB hnf
        dsimp only [gammaStarQ]
        cases hnl : g.neutralList with
        | nil =>
            simp only [nuTerm, evalTerm]
            exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hnf)
              (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf)) (Mk.invP_ne_self_of_nonFixed _ hnf).symm
        | cons v0 vs =>
            dsimp only
            by_cases hi : i.val < 2
            · simp only [hi, ite_true, evalTerm]
              have he := (eval_neutGuard x v0 vs).1 (by rw [← hnl]; exact hB)
              rw [he]
              cases hu : evalTerm (embed x) (repLit g (cycShift g.hblocks_pos i 1)) with
              | bot | top | neut => rw [hu] at hnf; cases hnf
              | atom o s => exact Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)
            · simp only [hi, ite_false, nuTerm, evalTerm]
              exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hnf)
                (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hnf)) (Mk.invP_ne_self_of_nonFixed _ hnf).symm
      apply isExactGuardFor_of_cases
      · intro x hsc
        obtain ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normLit g x).mp hsc
        have hBn : ∀ v ∈ g.neutralList, x v = none := fun v hv => hB v (List.mem_filter.mp hv).2
        have htop : ∀ t, t ∈ fs ∨ t ∈ dxs → evalTerm (embed x) t = .top := by
          intro t ht; rcases ht with hf | hd
          · rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
            have hz := eval_blockConj_spec g x i (fun j hj => by rw [eval_repLit_eq_norm]; exact hcls i j hj)
            have hi_nf := hnf i; rw [← eval_repLit_eq_norm] at hi_nf
            have hn_nf := hnf (cycShift g.hblocks_pos i 1); rw [← eval_repLit_eq_norm] at hn_nf
            simp only [gammaStarF, evalTerm, hz, hQ_eq x i hBn hn_nf, Mk.meet_top_right]
            exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hi_nf)
              (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hi_nf)) (Mk.invP_ne_self_of_nonFixed _ hi_nf).symm
          · rcases List.mem_map.mp hd with ⟨p, hp, rfl⟩
            have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise g.blocks) hp
            have h1 := hnf p.1; have h2 := hnf p.2
            rw [← eval_repLit_eq_norm] at h1 h2
            cases hu1 : evalTerm (embed x) (repLit g p.1) with
            | bot | top | neut => rw [hu1] at h1; cases h1
            | atom o1 s1 =>
                cases hu2 : evalTerm (embed x) (repLit g p.2) with
                | bot | top | neut => rw [hu2] at h2; cases h2
                | atom o2 s2 =>
                    rw [eval_repLit_eq_norm] at hu1 hu2
                    have hne := hdiff p.1 p.2 (fun h => by have := congrArg Fin.val h; omega) o1 s1 o2 s2 hu1 hu2
                    rw [← eval_repLit_eq_norm] at hu1 hu2
                    exact ((eval_dxTerm_atoms (embed x) _ _).2.1 o1 s1 o2 s2 hu1 hu2).1 hne
        rw [hgs, evalTerm_meetAll_top]
        exact ⟨htop f0 ((hmem_all f0).mp (Or.inl rfl)), fun t ht => htop t ((hmem_all t).mp (Or.inr ht))⟩
      · intro x hd
        have hn_all : ∀ t, t ∈ fs ∨ t ∈ dxs → evalTerm (embed x) t = .neut := by
          intro t ht; rcases ht with hf | hd'
          · rcases List.mem_map.mp hf with ⟨i, _, rfl⟩
            apply hF_neut
            have hr : evalTerm (embed x) (repLit g i) = .neut := by
              simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false i), embedAtom]
            rw [eval_blockConj_spec g x i (fun j hj => by
              rw [hr, (eval_normLit_eq_neut_iff g x j).mpr (hd j (g.inBlock_inB_false (List.mem_filter.mp hj).2))]), hr]
          · rcases List.mem_map.mp hd' with ⟨p, _, rfl⟩
            exact (eval_dxTerm_atoms (embed x) _ _).1
              (by simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false p.1), embedAtom])
              (by simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false p.2), embedAtom])
        rw [hgs]
        exact evalTerm_meetAll_eq_const (embed x) .neut f0 (fr ++ dxs)
          (hn_all f0 ((hmem_all f0).mp (Or.inl rfl))) (fun t ht => hn_all t ((hmem_all t).mp (Or.inr ht)))
      · intro x hns hnd
        rw [hgs]
        rcases classify_word_blocks g x hnd with ⟨r, hrb⟩ | ⟨hall, hrest⟩
        · exact evalTerm_meetAll_bot (embed x) f0 (fr ++ dxs)
            (by
              have hm : gammaStarF g r = f0 ∨ gammaStarF g r ∈ fr ++ dxs :=
                (hmem_all _).mpr (Or.inl (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))
              rcases hm with h | h
              · exact Or.inl (h ▸ hF_bot x r hrb)
              · exact Or.inr ⟨gammaStarF g r, h, hF_bot x r hrb⟩)
        · rcases hrest with ⟨r1, r2, hne, o, s1, s2, hx1, hx2⟩ | ⟨hdiff, hex_some, hnone | hfull⟩
          · have hdx_bot : ∃ p ∈ allPairs (List.finRange g.blocks),
                evalTerm (embed x) (dxTerm (repLit g p.1) (repLit g p.2)) = .bot := by
              by_cases hlt : r1.val < r2.val
              · exact ⟨(r1, r2), mem_allPairs_of_lt _ (finRange_pairwise _) (List.mem_finRange r1) (List.mem_finRange r2) hlt,
                  ((eval_dxTerm_atoms (embed x) _ _).2.1 o s1 o s2
                    (by simp [repLit, evalTerm, embed, hx1, embedAtom])
                    (by simp [repLit, evalTerm, embed, hx2, embedAtom])).2 rfl⟩
              · have hgt : r2.val < r1.val := by have : r1.val ≠ r2.val := fun h => hne (Fin.ext h); omega
                exact ⟨(r2, r1), mem_allPairs_of_lt _ (finRange_pairwise _) (List.mem_finRange r2) (List.mem_finRange r1) hgt,
                  ((eval_dxTerm_atoms (embed x) _ _).2.1 o s2 o s1
                    (by simp [repLit, evalTerm, embed, hx2, embedAtom])
                    (by simp [repLit, evalTerm, embed, hx1, embedAtom])).2 rfl⟩
            obtain ⟨p, hp, hpb⟩ := hdx_bot
            exact evalTerm_meetAll_bot (embed x) f0 (fr ++ dxs)
              (Or.inr ⟨dxTerm (repLit g p.1) (repLit g p.2), List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩), hpb⟩)
          · obtain ⟨rs, hrs⟩ := hex_some; obtain ⟨rn, hrn⟩ := hnone
            obtain ⟨i, hi_t, hi_f⟩ := cyclic_transition_fin g.hblocks_pos
              (fun r => (x (g.repCoord r)).isSome)
              ⟨rs, by cases h : x (g.repCoord rs) <;> simp_all⟩
              ⟨rn, by rw [hrn]; rfl⟩
            let nxt := cycShift g.hblocks_pos i 1
            have hxn : x (g.repCoord nxt) = none := by
              dsimp only [nxt]; cases h : x (g.repCoord (cycShift g.hblocks_pos i 1)) <;> simp_all
            cases hxi : x (g.repCoord i) with
            | none => rw [hxi] at hi_t; cases hi_t
            | some ob =>
                have hFi : evalTerm (embed x) (gammaStarF g i) = .atom ob.1 ob.2 := by
                  have hzi : evalTerm (embed x) (blockConj g i) = .atom ob.1 ob.2 := by
                    rw [(hall i).2]; simp [repLit, evalTerm, embed, hxi, embedAtom]
                  have hqi : evalTerm (embed x) (gammaStarQ g i) = .neut := by
                    dsimp only [gammaStarQ]
                    have hun : evalTerm (embed x) (repLit g (cycShift g.hblocks_pos i 1)) = .neut := by
                      change evalTerm (embed x) (repLit g nxt) = .neut
                      simp [repLit, evalTerm, embed, hxn, embedAtom]
                    cases hnl : g.neutralList with
                    | nil => simp [nuTerm, evalTerm, hun, Mk.invP, Mk.join_self]
                    | cons v0 vs =>
                        dsimp only
                        by_cases hi : i.val < 2
                        · simp only [hi, ite_true, evalTerm, hun]
                          rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with ha | ⟨v, hv, hxv⟩
                          · rw [(eval_neutGuard x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (ha w hw)), Mk.join_self]
                          · rw [(eval_neutGuard x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩, Mk.join_bot_left]
                        · simp [hi, nuTerm, evalTerm, hun, Mk.invP, Mk.join_self]
                  simp only [gammaStarF, evalTerm, hzi, hqi, Mk.invP]
                  rw [Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h => by cases h), Mk.join_bot_right]
                have hFn : evalTerm (embed x) (gammaStarF g nxt) = .neut :=
                  hF_neut x nxt (by rw [(hall nxt).2]; simp [repLit, evalTerm, embed, hxn, embedAtom])
                have hm1 := (hmem_all (gammaStarF g i)).mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
                have hm2 := (hmem_all (gammaStarF g nxt)).mpr (Or.inl (List.mem_map.mpr ⟨nxt, List.mem_finRange nxt, rfl⟩))
                exact evalTerm_meetAll_bot_of_two_atoms (embed x)
                  (c1 := .atom ob.1 ob.2) (c2 := .neut) trivial trivial (fun h => by cases h)
                  f0 (fr ++ dxs)
                  (by rcases hm1 with h | h; exact Or.inl (h ▸ hFi); exact Or.inr ⟨_, h, hFi⟩)
                  (by rcases hm2 with h | h; exact Or.inl (h ▸ hFn); exact Or.inr ⟨_, h, hFn⟩)
          · have hexB : ∃ v ∈ g.neutralList, x v ≠ none := by
              apply exists_neutral_not_none; intro hB; apply hns; rw [sameCell_iff_normLit]
              refine ⟨hB, fun r j hj => by rw [← eval_repLit_eq_norm]; exact (hall r).1 j hj,
                fun r => by rw [← eval_repLit_eq_norm, repLit, evalTerm, embed]; cases h : x (g.repCoord r); exact absurd h (hfull r); trivial,
                fun r1 r2 hne o1 s1 o2 s2 h1 h2 => ?_⟩
              rw [← eval_repLit_eq_norm, repLit, evalTerm, embed] at h1 h2
              exact hdiff r1 r2 hne o1 s1 o2 s2 (embedAtom_inj h1) (embedAtom_inj h2)
            cases hnl : g.neutralList with
            | nil => rw [hnl] at hexB; obtain ⟨_, hm, _⟩ := hexB; cases hm
            | cons v0 vs =>
                rw [hnl] at hexB
                have heb := (eval_neutGuard x v0 vs).2 hexB
                let i0 : Fin g.blocks := ⟨0, by omega⟩
                let i1 : Fin g.blocks := ⟨1, by omega⟩
                have hFi_eq : ∀ i : Fin g.blocks, i.val < 2 →
                    evalTerm (embed x) (gammaStarF g i) = embedAtom (x (g.repCoord i)) := by
                  intro i hi
                  have hzi : evalTerm (embed x) (blockConj g i) = embedAtom (x (g.repCoord i)) := (hall i).2
                  let nxt := cycShift g.hblocks_pos i 1
                  have hne_i : i ≠ nxt := by
                    intro h; have hv := congrArg Fin.val h; dsimp [nxt, cycShift] at hv
                    by_cases h' : i.val + 1 < g.blocks
                    · rw [Nat.mod_eq_of_lt h'] at hv; omega
                    · have heq : i.val + 1 = g.blocks := by omega
                      rw [heq, Nat.mod_self] at hv; omega
                  have hqi : evalTerm (embed x) (gammaStarQ g i) = embedAtom (x (g.repCoord nxt)) := by
                    simp [gammaStarQ, hnl, hi, evalTerm, heb, Mk.join_bot_left, repLit, embed, nxt]
                  simp only [gammaStarF, evalTerm, hzi, hqi]
                  cases hx1 : x (g.repCoord i) with
                  | none => exact absurd hx1 (hfull i)
                  | some ob1 =>
                      cases hx2 : x (g.repCoord nxt) with
                      | none => exact absurd hx2 (hfull nxt)
                      | some ob2 =>
                          have ho := hdiff i nxt hne_i ob1.1 ob1.2 ob2.1 ob2.2 hx1 hx2
                          simp only [embedAtom, Mk.invP]
                          rw [Mk.meet_ne_atoms (.atom ob1.1 (!ob1.2)) (.atom ob2.1 ob2.2) trivial trivial
                              (fun h => ho (by injection h)), Mk.join_bot_right]
                have hF0 := hFi_eq i0 (by dsimp [i0]; omega)
                have hF1 := hFi_eq i1 (by dsimp [i1]; omega)
                cases hx0 : x (g.repCoord i0) with
                | none => exact absurd hx0 (hfull i0)
                | some ob0 =>
                    cases hx1 : x (g.repCoord i1) with
                    | none => exact absurd hx1 (hfull i1)
                    | some ob1 =>
                        have ho := hdiff i0 i1 (fun h => by have := congrArg Fin.val h; simp [i0, i1] at this)
                          ob0.1 ob0.2 ob1.1 ob1.2 hx0 hx1
                        rw [hx0, embedAtom] at hF0; rw [hx1, embedAtom] at hF1
                        have hm0 := (hmem_all (gammaStarF g i0)).mpr (Or.inl (List.mem_map.mpr ⟨i0, List.mem_finRange i0, rfl⟩))
                        have hm1 := (hmem_all (gammaStarF g i1)).mpr (Or.inl (List.mem_map.mpr ⟨i1, List.mem_finRange i1, rfl⟩))
                        exact evalTerm_meetAll_bot_of_two_atoms (embed x)
                          (c1 := .atom ob0.1 ob0.2) (c2 := .atom ob1.1 ob1.2) trivial trivial
                          (fun h => ho (by injection h)) f0 (fr ++ dxs)
                          (by rcases hm0 with h | h; exact Or.inl (h ▸ hF0); exact Or.inr ⟨_, h, hF0⟩)
                          (by rcases hm1 with h | h; exact Or.inl (h ▸ hF1); exact Or.inr ⟨_, h, hF1⟩)

theorem gammaStar_savings_pos {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    r24LeafCount g = leafCount (gammaStar g) + 6 * (g.mLen - g.blocks) + 2 * g.hLen + 2 := by
  rw [r24LeafCount_formula, gammaStar_leafCount g hb]
  have h0 : g.hLen ≠ 0 := by omega
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  simp only [h0, ite_false]; omega

theorem gammaStar_savings_zero {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) (hh : g.hLen = 0) :
    r24LeafCount g = leafCount (gammaStar g) + 6 * (g.mLen - g.blocks) := by
  rw [r24LeafCount_formula, gammaStar_leafCount g hb]
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  simp only [hh, ite_true]; omega

/-! ### 4. Theorem T4: `AdmissibleE` and `gammaEmb` (`b ≥ 3`, `3 ≤ q ≤ b`) -/

/-- Semantic `(P0)`–`(P1)` behaviour for a `q`-tuple of selector terms `(E_0, ..., E_{q-1})`. -/
def SelectorBehaviour {n : Nat} (inB : Fin n → Bool) (q : Nat) (E : Fin q → CloneTerm n) : Prop :=
  3 ≤ q ∧
  (∀ (k : Nat) (x : Word k n), (∀ v, inB v = true → x v = none) →
    ∀ r : Fin q, evalTerm (embed x) (E r) = .neut) ∧
  (∀ (k : Nat) (x : Word k n), (∃ v, inB v = true ∧ x v ≠ none) →
    (∃ r : Fin q, Mk.isNonFixed (evalTerm (embed x) (E r)) ∧
      ∀ s : Fin q, s ≠ r → evalTerm (embed x) (E s) = .bot) ∨
    ((∀ r : Fin q, evalTerm (embed x) (E r) = .neut ∨ evalTerm (embed x) (E r) = .bot) ∧
      2 ≤ (List.finRange q).countP (fun r => decide (evalTerm (embed x) (E r) = .bot))))

/-- Syntactic predicate: nonempty conjunction of signed literals drawn exclusively from `B`. -/
inductive BConj {n : Nat} (inB : Fin n → Bool) : CloneTerm n → Prop where
  | lit (v : Fin n) (f : Bool) : inB v = true → BConj inB (litTerm v f)
  | meet {x y : CloneTerm n} : BConj inB x → BConj inB y → BConj inB (.meet x y)

/-- Syntactically admissible `q`-tuple of nonempty `B`-literal conjunctions satisfying `(P0)`–`(P1)`. -/
def AdmissibleE {n : Nat} (inB : Fin n → Bool) (q : Nat) (E : Fin q → CloneTerm n) : Prop :=
  SelectorBehaviour inB q E ∧ ∀ r : Fin q, BConj inB (E r)

/-- Normalize an unordered pair of `Fin b` so `fst.val < snd.val`. -/
def ordPair {b : Nat} (p r : Fin b) : Fin b × Fin b :=
  if p.val < r.val then (p, r) else (r, p)

private def sPair {b : Nat} (hb : 3 ≤ b) (i : Fin b) : Fin b × Fin b :=
  if h4 : b = 4 then
    match i.val with
    | 0 => (⟨1, by omega⟩, ⟨3, by omega⟩)
    | 1 => (⟨0, by omega⟩, ⟨2, by omega⟩)
    | 2 => (⟨3, by omega⟩, ⟨1, by omega⟩)
    | _ => (⟨2, by omega⟩, ⟨0, by omega⟩)
  else
    (cycShift (by omega) i 1, cycShift (by omega) i 2)

private def fPair {b : Nat} (hb : 3 ≤ b) (i : Fin b) : Fin b × Fin b :=
  if h4 : b = 4 then
    (cycShift (by omega) i 2, cycShift (by omega) i 3)
  else
    (cycShift (by omega) i 1, cycShift (by omega) i 2)

private def cFactor {n : Nat} (ua uc ud uf : CloneTerm n) : CloneTerm n :=
  .join ua (.meet (.invP uc) (.join ud uf))

private def cQuad1 {b : Nat} (hb : 3 ≤ b) (q : Nat) : Fin b × Fin b × Fin b × Fin b :=
  let a := ⟨(q - 2) % b, Nat.mod_lt _ (by omega)⟩
  let c := ⟨q % b, Nat.mod_lt _ (by omega)⟩
  let d := ⟨(q - 3) % b, Nat.mod_lt _ (by omega)⟩
  let f := ⟨(q - 1) % b, Nat.mod_lt _ (by omega)⟩
  (a, c, d, f)

private def cQuad2 {b : Nat} (hb : 3 ≤ b) (q : Nat) : Fin b × Fin b × Fin b × Fin b :=
  let a := ⟨(q - 1) % b, Nat.mod_lt _ (by omega)⟩
  let c := ⟨(q + 1) % b, Nat.mod_lt _ (by omega)⟩
  let d := ⟨q % b, Nat.mod_lt _ (by omega)⟩
  let f := ⟨(q + 2) % b, Nat.mod_lt _ (by omega)⟩
  (a, c, d, f)

private def allOrderedDistinct {b : Nat} : List (Fin b × Fin b) :=
  (allPairs (List.finRange b)).flatMap (fun p => [(p.1, p.2), (p.2, p.1)])

private def gammaEmbFactors {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (E : Fin q → CloneTerm n) : List (CloneTerm n) :=
  let b := g.blocks
  let useC1 : Bool := decide (5 ≤ b ∧ (q < b ∨ b % 2 = 0))
  let useC2 : Bool := decide (5 ≤ b ∧ b % 2 = 0)
  let q1 := cQuad1 hb q
  let q2 := cQuad2 hb q
  let repPP : List (Fin b × Fin b) :=
    (List.finRange b).map (fun i => let pr := fPair hb i; ordPair pr.1 pr.2) ++
    (if useC1 then [ordPair q1.2.2.1 q1.2.2.2] else []) ++
    (if useC2 then [ordPair q2.2.2.1 q2.2.2.2] else [])
  let repPM : List (Fin b × Fin b) :=
    (List.finRange b).map (sPair hb) ++
    (if useC1 then [(q1.1, q1.2.1)] else []) ++
    (if useC2 then [(q2.1, q2.2.1)] else [])
  let fs := (List.finRange b).map fun i =>
    let z := blockConj g i; let pr := fPair hb i
    CloneTerm.join z (.meet (.invP z) (.join (repLit g pr.1) (repLit g pr.2)))
  let ss := (List.finRange b).map fun i =>
    let pr := sPair hb i
    let qi := if hi : i.val < q then CloneTerm.join (E ⟨i.val, hi⟩) (repLit g i) else nuTerm (repLit g i)
    CloneTerm.join (repLit g pr.1) (.meet (.invP (repLit g pr.2)) qi)
  let cs :=
    (if useC1 then [cFactor (repLit g q1.1) (repLit g q1.2.1) (repLit g q1.2.2.1) (repLit g q1.2.2.2)] else []) ++
    (if useC2 then [cFactor (repLit g q2.1) (repLit g q2.2.1) (repLit g q2.2.2.1) (repLit g q2.2.2.2)] else [])
  let remPP := ((allPairs (List.finRange b)).filter (fun p => !memDecList p repPP)).map
    (fun p => CloneTerm.join (repLit g p.1) (repLit g p.2))
  let remPM := (allOrderedDistinct.filter (fun p => !memDecList p repPM)).map
    (fun p => CloneTerm.join (repLit g p.1) (.invP (repLit g p.2)))
  let remMM := (allPairs (List.finRange b)).map
    (fun p => CloneTerm.join (.invP (repLit g p.1)) (.invP (repLit g p.2)))
  fs ++ ss ++ cs ++ remPP ++ remPM ++ remMM

/-- Embedded guard `Γ_emb(b, q)` for `b ≥ 3`, `3 ≤ q ≤ b`. -/
def gammaEmb {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (E : Fin q → CloneTerm n) : CloneTerm n :=
  match gammaEmbFactors g hb E with
  | [] => repLit g ⟨0, g.hblocks_pos⟩
  | t0 :: ts => meetAll t0 ts

private theorem fin_add_mod_inj {b d : Nat} (hb : 0 < b) (i j : Fin b)
    (h : (i.val + d) % b = (j.val + d) % b) : i = j := by
  apply Fin.ext
  have hi := i.isLt; have hj := j.isLt
  have h1 : (i.val + d + (b - d % b)) % b = (j.val + d + (b - d % b)) % b := by
    rw [Nat.add_mod, Nat.add_mod (j.val + d), h]
  have hd : d % b < b := Nat.mod_lt d hb
  have h2 : (d + (b - d % b)) % b = 0 := by
    rw [Nat.add_mod]
    by_cases h0 : d % b = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by omega : b - d % b < b)]
      have : d % b + (b - d % b) = b := by omega
      rw [this, Nat.mod_self]
  have simp_m : ∀ x : Nat, x < b → (x + d + (b - d % b)) % b = x := by
    intro x hx; rw [Nat.add_assoc, Nat.add_mod, h2, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  rwa [simp_m i.val hi, simp_m j.val hj] at h1

private theorem cyc_diff {b : Nat} (hb : 0 < b) (x y : Fin b) :
    ((y.val + b - x.val) % b) = 0 ↔ x = y := by
  have hx := x.isLt; have hy := y.isLt
  constructor
  · intro h; apply Fin.ext
    by_cases hle : x.val ≤ y.val
    · have : y.val + b - x.val = (y.val - x.val) + b := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h; subst h; simp

private theorem ordPair_comm {b : Nat} {x y : Fin b} (hne : x ≠ y) : ordPair x y = ordPair y x := by
  unfold ordPair
  have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
  by_cases h : x.val < y.val
  · simp [h, show ¬ y.val < x.val by omega]
  · simp [h, show y.val < x.val by omega]

private theorem ordPair_mem_allPairs {b : Nat} {x y : Fin b} (hne : x ≠ y) :
    ordPair x y ∈ allPairs (List.finRange b) := by
  unfold ordPair
  have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
  by_cases h : x.val < y.val
  · simp only [h, ite_true]
    exact mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange x) (List.mem_finRange y) h
  · simp only [h, ite_false]
    exact mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange y) (List.mem_finRange x) (by omega)

private theorem cyc_add_ne_add {b : Nat} (hb : 0 < b) (x d1 d2 : Nat)
    (hd1 : d1 < b) (hd2 : d2 < b) (hne : d1 ≠ d2) :
    (x + d1) % b ≠ (x + d2) % b := by
  intro heq
  let f1 : Fin b := ⟨d1, hd1⟩
  let f2 : Fin b := ⟨d2, hd2⟩
  have h' : (f1.val + x) % b = (f2.val + x) % b := by rw [Nat.add_comm d1 x, Nat.add_comm d2 x]; exact heq
  exact hne (congrArg Fin.val (fin_add_mod_inj hb f1 f2 h'))

private theorem cyc_ordPair_inj {b : Nat} (hb : 3 ≤ b) {x y : Nat}
    (hx : x < b) (hy : y < b)
    (h : ordPair (⟨x % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨(x + 1) % b, Nat.mod_lt _ (by omega)⟩ =
         ordPair (⟨y % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨(y + 1) % b, Nat.mod_lt _ (by omega)⟩) :
    x = y := by
  have hor : (x = y ∧ (x + 1) % b = (y + 1) % b) ∨ (x = (y + 1) % b ∧ (x + 1) % b = y) := by
    unfold ordPair at h
    split at h <;> split at h <;> simp only [Prod.mk.injEq, Fin.mk.injEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
    · exact Or.inl h
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  rcases hor with ⟨he, _⟩ | ⟨h1, h2⟩
  · exact he
  · exfalso
    have h3 : (y + 2) % b = y % b := by
      calc (y + 2) % b = ((y + 1) % b + 1 % b) % b := by rw [show y + 2 = (y + 1) + 1 by omega, Nat.add_mod]
        _ = (x + 1) % b := by rw [← h1, Nat.mod_eq_of_lt (show 1 < b by omega)]
        _ = y := h2
        _ = y % b := (Nat.mod_eq_of_lt hy).symm
    exact cyc_add_ne_add (by omega) y 2 0 (by omega) (by omega) (by omega) h3

private theorem allOrderedDistinct_spec {b : Nat} :
    (allOrderedDistinct (b := b)).length = 2 * choose b 2 ∧
    (allOrderedDistinct (b := b)).Nodup ∧
    ∀ p : Fin b × Fin b, p ∈ allOrderedDistinct ↔ p.1 ≠ p.2 := by
  have hgen : ∀ l : List (Fin b × Fin b), l.Nodup → (∀ p ∈ l, p.1.val < p.2.val) →
      (l.flatMap (fun p => [(p.1, p.2), (p.2, p.1)])).length = 2 * l.length ∧
      (l.flatMap (fun p => [(p.1, p.2), (p.2, p.1)])).Nodup := by
    intro l; induction l with
    | nil => intro _ _; exact ⟨rfl, List.Pairwise.nil⟩
    | cons a as ih =>
        intro hnd hlt
        rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
        have ⟨hlen, hnd'⟩ := ih hnas (fun p hp => hlt p (List.Mem.tail _ hp))
        have halt := hlt a (List.Mem.head _)
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, hlen]
        refine ⟨by omega, ?_⟩
        refine List.pairwise_append.mpr ⟨?_, hnd', ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun y hy heq => ?_, List.pairwise_singleton _ _⟩
          cases hy with
          | tail _ h => cases h
          | head =>
              have := congrArg (fun p : Fin b × Fin b => p.1.val) heq; dsimp at this; omega
        · intro x hx y hy heq; subst heq
          rcases List.mem_flatMap.mp hy with ⟨p, hp, hxp⟩
          have hplt := hlt p (List.Mem.tail _ hp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hxp
          rcases hx with rfl | rfl <;> rcases hxp with h1 | h1
          · exact hna p hp h1
          · have := congrArg (fun z : Fin b × Fin b => z.1.val) h1
            have := congrArg (fun z : Fin b × Fin b => z.2.val) h1
            dsimp at *; omega
          · have := congrArg (fun z : Fin b × Fin b => z.1.val) h1
            have := congrArg (fun z : Fin b × Fin b => z.2.val) h1
            dsimp at *; omega
          · have : a = p := Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
            exact hna p hp this
  have ⟨hl, hn⟩ := hgen (allPairs (List.finRange b))
    (allPairs_nodup_of_pairwise _ (finRange_pairwise b))
    (fun p hp => allPairs_lt_of_pairwise _ (finRange_pairwise b) hp)
  rw [allPairs_length, List.length_finRange] at hl
  refine ⟨hl, hn, fun p => ⟨fun hm => ?_, fun hne => ?_⟩⟩
  · rcases List.mem_flatMap.mp hm with ⟨q, hq, hpq⟩
    have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hq
    intro heq
    cases hpq with
    | head => rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
    | tail _ h2 => cases h2 with | tail _ h3 => cases h3 | head => simp [heq] at *; omega
  · have hv : p.1.val ≠ p.2.val := fun h => hne (Fin.ext h)
    by_cases hlt : p.1.val < p.2.val
    · exact List.mem_flatMap.mpr ⟨(p.1, p.2), mem_allPairs_of_lt _ (finRange_pairwise b)
        (List.mem_finRange _) (List.mem_finRange _) hlt, List.Mem.head _⟩
    · exact List.mem_flatMap.mpr ⟨(p.2, p.1), mem_allPairs_of_lt _ (finRange_pairwise b)
        (List.mem_finRange _) (List.mem_finRange _) (by omega), List.Mem.tail _ (List.Mem.head _)⟩

private theorem sPair_distinct {b : Nat} (hb : 3 ≤ b) (i : Fin b) :
    (sPair hb i).1 ≠ i ∧ (sPair hb i).2 ≠ i ∧ (sPair hb i).1 ≠ (sPair hb i).2 := by
  unfold sPair; by_cases h4 : b = 4
  · subst h4; rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 => simp only [dite_true]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have hv' := congrArg (fun z : Fin 4 => z.val) h <;> dsimp at hv' <;> omega
    | _ + 4 => omega
  · simp only [h4, dite_false]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hv := congrArg Fin.val h; dsimp [cycShift] at hv
      have h1 := cyc_add_ne_add (by omega : 0 < b) i.val 1 0 (by omega) (by omega) (by omega)
      exact h1 (by rw [hv, Nat.add_zero, Nat.mod_eq_of_lt i.isLt])
    · intro h; have hv := congrArg Fin.val h; dsimp [cycShift] at hv
      have h1 := cyc_add_ne_add (by omega : 0 < b) i.val 2 0 (by omega) (by omega) (by omega)
      exact h1 (by rw [hv, Nat.add_zero, Nat.mod_eq_of_lt i.isLt])
    · intro h; have hv := congrArg Fin.val h; dsimp [cycShift] at hv
      exact cyc_add_ne_add (by omega) i.val 1 2 (by omega) (by omega) (by omega) hv

private theorem sPair_fst_inj {b : Nat} (hb : 3 ≤ b) {i j : Fin b}
    (h : (sPair hb i).1 = (sPair hb j).1) : i = j := by
  unfold sPair at h; by_cases h4 : b = 4
  · subst h4; rcases i with ⟨vi, hvi⟩; rcases j with ⟨vj, hvj⟩
    match vi, vj with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => simp at h
    | _ + 4, _ | _, _ + 4 => omega
  · simp only [h4, dite_false, cycShift, Fin.mk.injEq] at h
    exact fin_add_mod_inj (by omega) i j h

private theorem fPair_distinct {b : Nat} (hb : 3 ≤ b) (i : Fin b) :
    (fPair hb i).1 ≠ i ∧ (fPair hb i).2 ≠ i ∧ (fPair hb i).1 ≠ (fPair hb i).2 := by
  unfold fPair; by_cases h4 : b = 4
  · subst h4; rcases i with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 => refine ⟨?_, ?_, ?_⟩ <;> (intro h; have hv' := congrArg (fun z : Fin 4 => z.val) h; dsimp [cycShift] at hv'; omega)
    | _ + 4 => omega
  · simp only [h4, dite_false]
    exact sPair_distinct hb i |> fun h => by unfold sPair at h; simp [h4] at h; exact h

private theorem mod_diff_dist {b : Nat} (hb : 0 < b) (x d : Nat) (hd : d < b) :
    ((x + d) % b + b - x % b) % b = d := by
  have hx := Nat.mod_lt x hb
  have h1 : (x + d) % b = (x % b + d) % b := by rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
  rw [h1]
  by_cases hlt : x % b + d < b
  · rw [Nat.mod_eq_of_lt hlt, show x % b + d + b - x % b = d + b by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hmod : (x % b + d) % b = x % b + d - b := by
      have h2 : x % b + d = (x % b + d - b) + b := by omega
      have hlt' : x % b + d - b < b := by omega
      calc (x % b + d) % b = ((x % b + d - b) + b) % b := congrArg (· % b) h2
        _ = (x % b + d - b) % b := Nat.add_mod_right _ _
        _ = x % b + d - b := Nat.mod_eq_of_lt hlt'
    have hsub : x % b + d - b + b - x % b = d := by omega
    rw [hmod, hsub, Nat.mod_eq_of_lt hd]

private theorem undir_dist2_ne_dist1 {b : Nat} (hb : 5 ≤ b) (x y : Nat) :
    ordPair (⟨x % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨(x + 2) % b, Nat.mod_lt _ (by omega)⟩ ≠
    ordPair (⟨y % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨(y + 1) % b, Nat.mod_lt _ (by omega)⟩ := by
  intro heq
  have hor : (x % b = y % b ∧ (x + 2) % b = (y + 1) % b) ∨ (x % b = (y + 1) % b ∧ (x + 2) % b = y % b) := by
    unfold ordPair at heq; split at heq <;> split at heq <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    · exact Or.inl heq
    · exact Or.inr ⟨heq.1, heq.2⟩
    · exact Or.inr ⟨heq.2, heq.1⟩
    · exact Or.inl ⟨heq.2, heq.1⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := mod_diff_dist (by omega : 0 < b) x 2 (by omega)
    rw [h1, h2, mod_diff_dist (by omega : 0 < b) y 1 (by omega)] at this; omega
  · have := mod_diff_dist (by omega : 0 < b) x 2 (by omega)
    have hy := Nat.mod_lt y (by omega : 0 < b)
    have hstep : (y % b + b - (y + 1) % b) % b = b - 1 := by
      rw [show (y + 1) % b = (y % b + 1) % b by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < b)]]
      by_cases hlt : y % b + 1 < b
      · rw [Nat.mod_eq_of_lt hlt, show y % b + b - (y % b + 1) = b - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · have hye : y % b = b - 1 := by omega
        rw [hye, show b - 1 + 1 = b by omega, Nat.mod_self, show b - 1 + b - 0 = (b - 1) + b by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, hstep] at this; omega

private def indNat (b : Bool) : Nat := if b then 1 else 0

/-- **Theorem T4 (Part 1a — Exact leaf count of `gammaEmb`)**. -/
theorem gammaEmb_leafCount {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n) :
    leafCount (gammaEmb g hb E) =
      4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) +
      sumNat (fun r => leafCount (E r)) (List.finRange q) - q := by
  let b := g.blocks
  let useC1 : Bool := decide (5 ≤ b ∧ (q < b ∨ b % 2 = 0))
  let useC2 : Bool := decide (5 ≤ b ∧ b % 2 = 0)
  let c1n := indNat useC1
  let c2n := indNat useC2
  let q1 := cQuad1 hb q
  let q2 := cQuad2 hb q
  let repPP : List (Fin b × Fin b) :=
    (List.finRange b).map (fun i => let pr := fPair hb i; ordPair pr.1 pr.2) ++
    (if useC1 then [ordPair q1.2.2.1 q1.2.2.2] else []) ++
    (if useC2 then [ordPair q2.2.2.1 q2.2.2.2] else [])
  let repPM : List (Fin b × Fin b) :=
    (List.finRange b).map (sPair hb) ++
    (if useC1 then [(q1.1, q1.2.1)] else []) ++
    (if useC2 then [(q2.1, q2.2.1)] else [])
  have hrepPP_len : repPP.length = b + c1n + c2n := by
    simp only [repPP, c1n, c2n, indNat, List.length_append, List.length_map, List.length_finRange]
    cases useC1 <;> cases useC2 <;> simp
  have hrepPM_len : repPM.length = b + c1n + c2n := by
    simp only [repPM, c1n, c2n, indNat, List.length_append, List.length_map, List.length_finRange]
    cases useC1 <;> cases useC2 <;> simp
  have hf_base_nd : ((List.finRange b).map (fun i => let pr := fPair hb i; ordPair pr.1 pr.2)).Nodup := by
    apply nodup_map_of_inj _ _ _ (List.nodup_finRange b)
    intro i j heq
    have hd : ∀ (d : Nat),
        ordPair (cycShift (by omega) i d) (cycShift (by omega) i (d + 1)) =
        ordPair (cycShift (by omega) j d) (cycShift (by omega) j (d + 1)) → i = j := by
      intro d h
      let xi : Fin b := cycShift (by omega) i d
      let xj : Fin b := cycShift (by omega) j d
      have h1 : cycShift (by omega) i (d + 1) = ⟨(xi.val + 1) % b, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [xi, cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
      have h2 : cycShift (by omega) j (d + 1) = ⟨(xj.val + 1) % b, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [xj, cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [h1, h2] at h
      have hxi : xi = ⟨xi.val % b, Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt xi.isLt).symm
      have hxj : xj = ⟨xj.val % b, Nat.mod_lt _ (by omega)⟩ := Fin.ext (Nat.mod_eq_of_lt xj.isLt).symm
      have he := cyc_ordPair_inj hb xi.isLt xj.isLt (by rw [← hxi, ← hxj]; exact h)
      exact fin_add_mod_inj (by omega) i j he
    dsimp only [fPair] at heq; by_cases h4 : g.blocks = 4
    · rw [dif_pos h4, dif_pos h4] at heq; exact hd 2 heq
    · rw [dif_neg h4, dif_neg h4] at heq; exact hd 1 heq
  have hrepPP_nd : repPP.Nodup := by
    have hnot_in_base : ∀ (hb5 : 5 ≤ b) (x : Nat) (i : Fin b),
        ordPair (⟨x % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨(x + 2) % b, Nat.mod_lt _ (by omega)⟩ ≠
        ordPair (fPair hb i).1 (fPair hb i).2 := by
      intro hb5 x i; dsimp only [fPair]; rw [dif_neg (show g.blocks ≠ 4 by omega)]
      exact undir_dist2_ne_dist1 hb5 x (i.val + 1)
    have hq1_eq : ordPair q1.2.2.1 q1.2.2.2 =
        ordPair (⟨(q - 3) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨((q - 3) + 2) % b, Nat.mod_lt _ (by omega)⟩ := by
      apply congrArg (ordPair q1.2.2.1)
      apply Fin.ext; dsimp [q1, cQuad1]; rw [show q - 3 + 2 = q - 1 by omega]
    have hq2_eq : ordPair q2.2.2.1 q2.2.2.2 =
        ordPair (⟨q % b, Nat.mod_lt _ (by omega)⟩ : Fin b) ⟨(q + 2) % b, Nat.mod_lt _ (by omega)⟩ := rfl
    unfold repPP; rw [List.append_assoc]
    refine List.pairwise_append.mpr ⟨hf_base_nd, ?_, ?_⟩
    · cases hc1 : useC1 <;> cases hc2 : useC2 <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.append_nil, List.nil_append]
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
      · exact List.pairwise_singleton _ _
      · refine List.pairwise_cons.mpr ⟨fun y hy heq => ?_, List.pairwise_singleton _ _⟩
        cases hy with
        | tail _ h => cases h
        | head =>
            have hb5 : 5 ≤ b := (decide_eq_true_iff.mp hc2).1
            have hb6 : 6 ≤ b := by have := (decide_eq_true_iff.mp hc2).2; omega
            rw [hq1_eq, hq2_eq] at heq
            have hq3' : q - 3 < b := by omega
            unfold ordPair at heq; split at heq <;> split at heq <;> simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
            · have := cyc_add_ne_add (by omega : 0 < b) (q - 3) 0 3 (by omega) (by omega) (by omega)
              apply this; simpa [show q - 3 + 3 = q by omega] using heq.1
            · have := cyc_add_ne_add (by omega : 0 < b) (q - 3) 0 5 (by omega) (by omega) (by omega)
              apply this; simpa [show q - 3 + 5 = q + 2 by omega] using heq.1
            · have := cyc_add_ne_add (by omega : 0 < b) (q - 3) 0 5 (by omega) (by omega) (by omega)
              apply this; simpa [show q - 3 + 5 = q + 2 by omega] using heq.2
            · have := cyc_add_ne_add (by omega : 0 < b) (q - 3) 0 3 (by omega) (by omega) (by omega)
              apply this; simpa [show q - 3 + 3 = q by omega] using heq.2
    · intro x hx y hy heq; subst heq
      rcases List.mem_map.mp hx with ⟨i, _, hi⟩
      rw [List.mem_append] at hy
      rcases hy with hy1 | hy2
      · cases hc1 : useC1 with
        | false => simp [hc1] at hy1
        | true =>
            have hb5 := (decide_eq_true_iff.mp hc1).1
            simp only [hc1, ite_true, List.mem_singleton] at hy1; subst hy1
            exact hnot_in_base hb5 (q - 3) i (hq1_eq.symm.trans hi.symm)
      · cases hc2 : useC2 with
        | false => simp [hc2] at hy2
        | true =>
            have hb5 := (decide_eq_true_iff.mp hc2).1
            simp only [hc2, ite_true, List.mem_singleton] at hy2; subst hy2
            exact hnot_in_base hb5 q i (hq2_eq.symm.trans hi.symm)
  have hrepPP_sub : ∀ p ∈ repPP, p ∈ allPairs (List.finRange b) := by
    intro p hp; simp only [repPP, List.mem_append] at hp
    rcases hp with (h1 | h2) | h3
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
      exact ordPair_mem_allPairs (fPair_distinct hb i).2.2
    · cases hc1 : useC1 with
      | false => simp [hc1] at h2
      | true =>
          simp only [hc1, ite_true, List.mem_singleton] at h2; subst h2
          exact ordPair_mem_allPairs (fun h => by
            have := congrArg Fin.val h; dsimp [q1, cQuad1] at this
            exact cyc_add_ne_add (by omega : 0 < b) (q - 3) 0 2 (by omega) (by omega) (by omega)
              (by simpa [show q - 3 + 2 = q - 1 by omega] using this))
    · cases hc2 : useC2 with
      | false => simp [hc2] at h3
      | true =>
          simp only [hc2, ite_true, List.mem_singleton] at h3; subst h3
          exact ordPair_mem_allPairs (fun h => by
            have := congrArg Fin.val h; dsimp [q2, cQuad2] at this
            exact cyc_add_ne_add (by omega : 0 < b) q 0 2 (by omega) (by omega) (by omega) (by simpa using this))
  have hrepPM_nd : repPM.Nodup := by
    have hs_nd : ((List.finRange b).map (sPair hb)).Nodup :=
      nodup_map_of_inj (sPair hb) (fun _ _ h => sPair_fst_inj hb (congrArg Prod.fst h)) _ (List.nodup_finRange b)
    have hnot_base : ∀ (hb5 : 5 ≤ b) (x : Nat) (i : Fin b),
        (⟨x % b, Nat.mod_lt _ (by omega)⟩, ⟨(x + 2) % b, Nat.mod_lt _ (by omega)⟩) ≠ sPair hb i := by
      intro hb5 x i h; dsimp only [sPair] at h; rw [dif_neg (show b ≠ 4 by omega)] at h
      simp only [cycShift, Prod.mk.injEq, Fin.mk.injEq] at h
      have hm := mod_diff_dist (by omega : 0 < b) x 2 (by omega)
      rw [show x + 2 = x + 2 from rfl, h.1, h.2, mod_diff_dist (by omega : 0 < b) (i.val + 1) 1 (by omega)] at hm; omega
    unfold repPM; rw [List.append_assoc]
    refine List.pairwise_append.mpr ⟨hs_nd, ?_, ?_⟩
    · cases hc1 : useC1 <;> cases hc2 : useC2 <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.append_nil, List.nil_append]
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
      · exact List.pairwise_singleton _ _
      · refine List.pairwise_cons.mpr ⟨fun y hy heq => ?_, List.pairwise_singleton _ _⟩
        cases hy with
        | tail _ h => cases h
        | head =>
            simp only [q1, q2, cQuad1, cQuad2, Prod.mk.injEq, Fin.mk.injEq] at heq
            exact cyc_add_ne_add (by omega : 0 < b) (q - 2) 0 1 (by omega) (by omega) (by omega)
              (by simpa [show q - 2 + 1 = q - 1 by omega] using heq.1)
    · intro x hx y hy heq; subst heq
      rcases List.mem_map.mp hx with ⟨i, _, hi⟩
      rw [List.mem_append] at hy
      rcases hy with hy1 | hy2
      · cases hc1 : useC1 with
        | false => simp [hc1] at hy1
        | true =>
            have hb5 := (decide_eq_true_iff.mp hc1).1
            simp only [hc1, ite_true, List.mem_singleton] at hy1; subst hy1
            exact hnot_base hb5 (q - 2) i (by simpa [q1, cQuad1, show q - 2 + 2 = q by omega] using hi.symm)
      · cases hc2 : useC2 with
        | false => simp [hc2] at hy2
        | true =>
            have hb5 := (decide_eq_true_iff.mp hc2).1
            simp only [hc2, ite_true, List.mem_singleton] at hy2; subst hy2
            exact hnot_base hb5 (q - 1) i (by simpa [q2, cQuad2, show q - 1 + 2 = q + 1 by omega] using hi.symm)
  have hrepPM_sub : ∀ p ∈ repPM, p ∈ allOrderedDistinct := by
    intro p hp; rw [allOrderedDistinct_spec.2.2]
    simp only [repPM, List.mem_append] at hp
    rcases hp with (h1 | h2) | h3
    · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; exact (sPair_distinct hb i).2.2
    · cases hc1 : useC1 with
      | false => simp [hc1] at h2
      | true =>
          simp only [hc1, ite_true, List.mem_singleton] at h2; subst h2
          intro h; have := congrArg Fin.val h; dsimp [q1, cQuad1] at this
          exact cyc_add_ne_add (by omega : 0 < b) (q - 2) 0 2 (by omega) (by omega) (by omega)
            (by simpa [show q - 2 + 2 = q by omega] using this)
    · cases hc2 : useC2 with
      | false => simp [hc2] at h3
      | true =>
          simp only [hc2, ite_true, List.mem_singleton] at h3; subst h3
          intro h; have := congrArg Fin.val h; dsimp [q2, cQuad2] at this
          exact cyc_add_ne_add (by omega : 0 < b) (q - 1) 0 2 (by omega) (by omega) (by omega)
            (by simpa [show q - 1 + 2 = q + 1 by omega] using this)
  have hremPP_len : ((allPairs (List.finRange b)).filter (fun p => !memDecList p repPP)).length =
      choose b 2 - (b + c1n + c2n) := by
    have hsp := countP_add_not (fun p => memDecList p repPP) (allPairs (List.finRange b))
    rw [← length_filter_eq_countP, ← length_filter_eq_countP,
        length_filter_memDecList repPP hrepPP_nd _ (allPairs_nodup_of_pairwise _ (finRange_pairwise b)) hrepPP_sub,
        allPairs_length, List.length_finRange, hrepPP_len] at hsp
    omega
  have hremPM_len : (allOrderedDistinct.filter (fun p => !memDecList p repPM)).length =
      2 * choose b 2 - (b + c1n + c2n) := by
    have hsp := countP_add_not (fun p => memDecList p repPM) (allOrderedDistinct (b := b))
    rw [← length_filter_eq_countP, ← length_filter_eq_countP,
        length_filter_memDecList repPM hrepPM_nd _ allOrderedDistinct_spec.2.1 hrepPM_sub,
        allOrderedDistinct_spec.1, hrepPM_len] at hsp
    omega
  have hsum_ss : sumNat (fun i : Fin b =>
      leafCount (CloneTerm.join (repLit g (sPair hb i).1)
        (.meet (.invP (repLit g (sPair hb i).2))
          (if hi : i.val < q then CloneTerm.join (E ⟨i.val, hi⟩) (repLit g i) else nuTerm (repLit g i)))))
      (List.finRange b) + q =
      4 * b + sumNat (fun r => leafCount (E r)) (List.finRange q) := by
    have hgen : ∀ (m : Nat) (hm : m ≤ b) (l : List (Fin b)),
        l = (List.finRange b).take m →
        sumNat (fun i : Fin b => if hi : i.val < q then leafCount (E ⟨i.val, hi⟩) + 3 else 4) (List.finRange b) + q =
        4 * b + sumNat (fun r => leafCount (E r)) (List.finRange q) := by
      intro _ _ _ _
      have h1 : sumNat (fun i : Fin b => if hi : i.val < q then leafCount (E ⟨i.val, hi⟩) + 3 else 4) (List.finRange b) +
          sumNat (fun i : Fin b => if i.val < q then 1 else 0) (List.finRange b) =
          sumNat (fun _ : Fin b => 4) (List.finRange b) +
          sumNat (fun i : Fin b => if hi : i.val < q then leafCount (E ⟨i.val, hi⟩) else 0) (List.finRange b) := by
        rw [← sumNat_add, ← sumNat_add]; apply sumNat_congr; intro i _
        by_cases hi : i.val < q <;> simp [hi] <;> omega
      have hcast : ∀ f : Fin q → Nat,
          sumNat (fun i : Fin b => if hi : i.val < q then f ⟨i.val, hi⟩ else 0) (List.finRange b) =
          sumNat f (List.finRange q) := by
        intro f
        have hsum_eq : ∀ (r : Nat) (hr : r ≤ b),
            sumNat (fun i : Fin b => if i.val < r then (if hq : i.val < q then f ⟨i.val, hq⟩ else 0) else 0) (List.finRange b) =
            sumNat (fun j : Nat => if hq : j < q then f ⟨j, hq⟩ else 0) (List.range r) := by
          intro r; induction r with
          | zero => intro _; simp [sumNat_const, sumNat]
          | succ r ih =>
              intro hr
              rw [List.range_succ, sumNat_append, sumNat_cons, sumNat_nil]
              simp only [Nat.add_zero]
              rw [← ih (by omega)]
              have hstep := sumNat_add
                (fun i : Fin b => if i.val < r then (if hq : i.val < q then f ⟨i.val, hq⟩ else 0) else 0)
                (fun i : Fin b => if i = ⟨r, hr⟩ then (if hq : r < q then f ⟨r, hq⟩ else 0) else 0)
                (List.finRange b)
              rw [sumNat_ite_eq ⟨r, hr⟩ _ _ (List.nodup_finRange b), if_pos (List.mem_finRange _)] at hstep
              rw [← hstep]; apply sumNat_congr; intro i _
              by_cases hlt : i.val < r
              · have hne : i ≠ ⟨r, hr⟩ := fun h => by have := congrArg (fun z : Fin b => z.val) h; dsimp at this; omega
                have hlt' : i.val < r + 1 := by omega
                simp [hlt, hlt', hne]
              · by_cases he : i.val = r
                · have hie : i = ⟨r, hr⟩ := Fin.ext he
                  subst hie; simp
                · have hne : i ≠ ⟨r, hr⟩ := fun h => he (congrArg Fin.val h)
                  have hlt' : ¬ i.val < r + 1 := by omega
                  simp [hlt, hlt', hne]
        have hq_range : sumNat (fun j : Nat => if hq : j < q then f ⟨j, hq⟩ else 0) (List.range q) =
            sumNat f (List.finRange q) := by
          have hrf : ∀ m : Nat, (List.finRange m).map Fin.val = List.range m := fun m => by
            induction m with
            | zero => rfl
            | succ m ih =>
                rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map,
                    show (Fin.val ∘ @Fin.castSucc m) = Fin.val from rfl, ih, List.range_succ]; rfl
          rw [← hrf q, sumNat_map]; apply sumNat_congr; intro i _; simp [i.isLt]
        rw [← hq_range, ← hsum_eq q hqb]
        apply sumNat_congr; intro i _; by_cases hi : i.val < q <;> simp [hi]
      have hones : sumNat (fun i : Fin b => if i.val < q then 1 else 0) (List.finRange b) = q := by
        simpa [sumNat_const, List.length_finRange] using hcast (fun _ => 1)
      rw [hones, hcast (fun r => leafCount (E r)), sumNat_const, List.length_finRange] at h1
      exact h1
    rw [← hgen 0 (Nat.zero_le _) [] rfl]; congr 1
    apply sumNat_congr; intro i _
    by_cases hi : i.val < q <;> simp [hi, leafCount, leafCount_nuTerm, repLit] <;> omega
  have hfac_ne : gammaEmbFactors g hb E ≠ [] := by
    unfold gammaEmbFactors; intro h
    have := List.append_eq_nil_iff.mp h
    have h1 := List.append_eq_nil_iff.mp this.1
    have h2 := List.append_eq_nil_iff.mp h1.1
    have h3 := List.append_eq_nil_iff.mp h2.1
    have h4 := List.append_eq_nil_iff.mp h3.1
    have hl := congrArg List.length h4.1; simp at hl; omega
  have hsum_fac : sumNat leafCount (gammaEmbFactors g hb E) + q =
      4 * b * b + 2 * (g.mLen - b) + sumNat (fun r => leafCount (E r)) (List.finRange q) := by
    unfold gammaEmbFactors
    simp only [sumNat_append, sumNat_map]
    have hfs : sumNat (fun i : Fin b => leafCount (CloneTerm.join (blockConj g i)
        (.meet (.invP (blockConj g i)) (.join (repLit g (fPair hb i).1) (repLit g (fPair hb i).2)))))
        (List.finRange b) = 2 * g.mLen + 2 * b := by
      rw [sumNat_congr _ (fun i => 2 * g.blockSize i + 2) _ (fun i _ => by simp [leafCount, leafCount_blockConj, repLit]; omega)]
      rw [sumNat_add, sumNat_mul_left, g.sum_blockSize, sumNat_const, List.length_finRange]
    have hcs : sumNat leafCount (if useC1 then [cFactor (repLit g q1.1) (repLit g q1.2.1) (repLit g q1.2.2.1) (repLit g q1.2.2.2)] else []) +
        sumNat leafCount (if useC2 then [cFactor (repLit g q2.1) (repLit g q2.2.1) (repLit g q2.2.2.1) (repLit g q2.2.2.2)] else []) =
        4 * c1n + 4 * c2n := by
      dsimp only [c1n, c2n, indNat]; cases useC1 <;> cases useC2 <;> simp [cFactor, leafCount, repLit, sumNat]
    have hrpp : sumNat (fun p : Fin b × Fin b => leafCount (CloneTerm.join (repLit g p.1) (repLit g p.2)))
        ((allPairs (List.finRange b)).filter (fun p => !memDecList p repPP)) =
        2 * (choose b 2 - (b + c1n + c2n)) := by
      simp only [leafCount, repLit]; rw [sumNat_const, hremPP_len]
    have hrpm : sumNat (fun p : Fin b × Fin b => leafCount (CloneTerm.join (repLit g p.1) (.invP (repLit g p.2))))
        (allOrderedDistinct.filter (fun p => !memDecList p repPM)) =
        2 * (2 * choose b 2 - (b + c1n + c2n)) := by
      simp only [leafCount, repLit]; rw [sumNat_const, hremPM_len]
    have hrmm : sumNat (fun p : Fin b × Fin b => leafCount (CloneTerm.join (.invP (repLit g p.1)) (.invP (repLit g p.2))))
        (allPairs (List.finRange b)) = 2 * choose b 2 := by
      simp only [leafCount, repLit]; rw [sumNat_const, allPairs_length, List.length_finRange]
    have hch := choose_two_mul_two b
    have hch_ge : b + c1n + c2n ≤ choose b 2 := by
      have : b = 3 ∨ b = 4 ∨ 5 ≤ b := by omega
      rcases this with h3 | h4 | h5
      · rw [h3]; simp [c1n, c2n, useC1, useC2, indNat, choose, h3]
      · rw [h4]; simp [c1n, c2n, useC1, useC2, indNat, choose, h4]
      · have h5' : 5 * (b - 1) ≤ b * (b - 1) := Nat.mul_le_mul_right (b - 1) h5
        have : c1n ≤ 1 := by dsimp [c1n, indNat]; split <;> omega
        have : c2n ≤ 1 := by dsimp [c2n, indNat]; split <;> omega
        have hb6 : 2 * (b + 2) ≤ b * (b - 1) := by
          have : b = 5 ∨ 6 ≤ b := by omega
          rcases this with h5e | h6
          · rw [h5e]; omega
          · have := Nat.mul_le_mul_left b (show 5 ≤ b - 1 by omega); omega
        omega
    have hmul : b * (b - 1) + b = b * b := by
      calc b * (b - 1) + b = b * (b - 1) + b * 1 := by simp
        _ = b * ((b - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = b * b := by rw [Nat.sub_add_cancel g.hblocks_pos]
    have h4 : 4 * b * b = 4 * (b * b) := Nat.mul_assoc _ _ _
    have hbm : b ≤ g.mLen := g.blocks_le_mLen
    change sumNat _ _ +
      sumNat (fun i : Fin b => leafCount (CloneTerm.join (repLit g (sPair hb i).1)
        (.meet (.invP (repLit g (sPair hb i).2))
          (if hi : i.val < q then CloneTerm.join (E ⟨i.val, hi⟩) (repLit g i) else nuTerm (repLit g i)))))
        (List.finRange b) +
      (sumNat _ _ + sumNat _ _) + sumNat _ _ + sumNat _ _ + sumNat _ _ + q = _
    rw [hfs, hcs, hrpp, hrpm, hrmm]
    omega
  cases h : gammaEmbFactors g hb E with
  | nil => exact absurd h hfac_ne
  | cons t0 ts =>
      unfold gammaEmb; rw [h, leafCount_meetAll]
      rw [h, sumNat_cons] at hsum_fac
      dsimp only [b] at hsum_fac; omega

/-- Core firing lemma on `{0, 1}^b` for proper nonempty support in `gammaEmb`. -/
private theorem gammaEmb_firing {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n)
    (x : Word k n)
    (hE : (∀ r : Fin q, evalTerm (embed x) (E r) = .neut) ∨
          (∃ r : Fin q, Mk.isNonFixed (evalTerm (embed x) (E r)) ∧ ∀ s : Fin q, s ≠ r → evalTerm (embed x) (E s) = .bot) ∨
          (∀ r : Fin q, evalTerm (embed x) (E r) = .neut ∨ evalTerm (embed x) (E r) = .bot))
    (w : Fin g.blocks → Bool) (h1 : ∃ i, w i = true) (h0 : ∃ j, w j = false) :
    let b := g.blocks
    let useC1 : Bool := decide (5 ≤ b ∧ (q < b ∨ b % 2 = 0))
    let useC2 : Bool := decide (5 ≤ b ∧ b % 2 = 0)
    (∃ i : Fin b, w i = true ∧ w (fPair hb i).1 = false ∧ w (fPair hb i).2 = false) ∨
    (∃ i : Fin b, w i = false ∧ w (sPair hb i).1 = true ∧ w (sPair hb i).2 = true ∧
      ∀ hi : i.val < q, evalTerm (embed x) (E ⟨i.val, hi⟩) = .neut ∨ evalTerm (embed x) (E ⟨i.val, hi⟩) = .bot) ∨
    (∃ i : Fin b, ∃ hi : i.val < q, w i = true ∧ w (sPair hb i).1 = true ∧
      evalTerm (embed x) (E ⟨i.val, hi⟩) = .bot) ∨
    (useC1 = true ∧ let q1 := cQuad1 hb q; w q1.1 = true ∧ w q1.2.1 = true ∧ w q1.2.2.1 = false ∧ w q1.2.2.2 = false) ∨
    (useC2 = true ∧ let q2 := cQuad2 hb q; w q2.1 = true ∧ w q2.2.1 = true ∧ w q2.2.2.1 = false ∧ w q2.2.2.2 = false) := by
  let b := g.blocks
  have hnb : ∀ r : Fin q, evalTerm (embed x) (E r) = .neut ∨ evalTerm (embed x) (E r) = .bot ∨
      Mk.isNonFixed (evalTerm (embed x) (E r)) := fun r => by
    rcases hE with ha | ⟨r0, hnf, hbot⟩ | hb'
    · exact Or.inl (ha r)
    · by_cases hr : r = r0
      · subst hr; exact Or.inr (Or.inr hnf)
      · exact Or.inr (Or.inl (hbot r hr))
    · rcases hb' r with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have huniq_nf : ∀ r1 r2 : Fin q, r1 ≠ r2 → Mk.isNonFixed (evalTerm (embed x) (E r1)) →
      evalTerm (embed x) (E r2) = .bot := by
    intro r1 r2 hne hnf
    rcases hE with ha | ⟨r0, _, hbot⟩ | hb'
    · rw [ha r1] at hnf; cases hnf
    · by_cases hr : r1 = r0
      · subst hr; exact hbot r2 hne.symm
      · rw [hbot r1 hr] at hnf; cases hnf
    · rcases hb' r1 with h | h <;> rw [h] at hnf <;> cases hnf
  have hcheck_r2a : ∀ i : Fin b, w i = false → w (sPair hb i).1 = true → w (sPair hb i).2 = true →
      (∃ i' : Fin b, w i' = false ∧ w (sPair hb i').1 = true ∧ w (sPair hb i').2 = true ∧
        ∀ hi : i'.val < q, evalTerm (embed x) (E ⟨i'.val, hi⟩) = .neut ∨ evalTerm (embed x) (E ⟨i'.val, hi⟩) = .bot) ∨
      (∃ hi : i.val < q, Mk.isNonFixed (evalTerm (embed x) (E ⟨i.val, hi⟩))) := by
    intro i wi w1 w2
    by_cases hi : i.val < q
    · rcases hnb ⟨i.val, hi⟩ with h | h | hnf
      · exact Or.inl ⟨i, wi, w1, w2, fun _ => Or.inl h⟩
      · exact Or.inl ⟨i, wi, w1, w2, fun _ => Or.inr h⟩
      · exact Or.inr ⟨hi, hnf⟩
    · exact Or.inl ⟨i, wi, w1, w2, fun h' => absurd h' hi⟩
  -- Case split on `b = 3`, `b = 4`, `b ≥ 5`
  have hcases : g.blocks = 3 ∨ g.blocks = 4 ∨ 5 ≤ g.blocks := by omega
  rcases hcases with hb3 | hb4 | hb5
  · -- b = 3, q = 3
    let f0 : Fin g.blocks := ⟨0, by omega⟩
    let f1 : Fin g.blocks := ⟨1, by omega⟩
    let f2 : Fin g.blocks := ⟨2, by omega⟩
    have hf3 : fPair hb f0 = (f1, f2) ∧ fPair hb f1 = (f2, f0) ∧ fPair hb f2 = (f0, f1) := by
      refine ⟨?_, ?_, ?_⟩ <;> (apply Prod.ext <;> apply Fin.ext <;> simp [fPair, cycShift, hb3, f0, f1, f2])
    have hs3 : sPair hb f0 = (f1, f2) ∧ sPair hb f1 = (f2, f0) ∧ sPair hb f2 = (f0, f1) := by
      refine ⟨?_, ?_, ?_⟩ <;> (apply Prod.ext <;> apply Fin.ext <;> simp [sPair, cycShift, hb3, f0, f1, f2])
    have hfin3 : ∀ i : Fin g.blocks, i = f0 ∨ i = f1 ∨ i = f2 := fun i => by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have ht2 : ∀ (fa fb fc : Fin b), sPair hb fa = (fb, fc) → (sPair hb fb).1 = fc → fa ≠ fb →
        w fa = false → w fb = true → w fc = true →
        (∃ i : Fin b, w i = true ∧ w (fPair hb i).1 = false ∧ w (fPair hb i).2 = false) ∨
        (∃ i : Fin b, w i = false ∧ w (sPair hb i).1 = true ∧ w (sPair hb i).2 = true ∧
          ∀ hi : i.val < q, evalTerm (embed x) (E ⟨i.val, hi⟩) = .neut ∨ evalTerm (embed x) (E ⟨i.val, hi⟩) = .bot) ∨
        (∃ i : Fin b, ∃ hi : i.val < q, w i = true ∧ w (sPair hb i).1 = true ∧
          evalTerm (embed x) (E ⟨i.val, hi⟩) = .bot) ∨
        (decide (5 ≤ b ∧ (q < b ∨ b % 2 = 0)) = true ∧ let q1 := cQuad1 hb q; w q1.1 = true ∧ w q1.2.1 = true ∧ w q1.2.2.1 = false ∧ w q1.2.2.2 = false) ∨
        (decide (5 ≤ b ∧ b % 2 = 0) = true ∧ let q2 := cQuad2 hb q; w q2.1 = true ∧ w q2.2.1 = true ∧ w q2.2.2.1 = false ∧ w q2.2.2.2 = false) := by
      intro fa fb fc hsa hsb hne wa wb wc
      rcases hcheck_r2a fa wa (by rw [hsa]; exact wb) (by rw [hsa]; exact wc) with hr | ⟨hia, hnf⟩
      · exact Or.inr (Or.inl hr)
      · refine Or.inr (Or.inr (Or.inl ⟨fb, by have := fb.isLt; omega, wb, by rw [hsb]; exact wc, ?_⟩))
        exact huniq_nf ⟨fa.val, hia⟩ ⟨fb.val, by have := fb.isLt; omega⟩
          (fun h => hne (Fin.ext (congrArg (fun z : Fin q => z.val) h))) hnf
    cases h_0 : w f0 <;> cases h_1 : w f1 <;> cases h_2 : w f2
    · obtain ⟨i, hi⟩ := h1; rcases hfin3 i with rfl | rfl | rfl <;> simp_all
    · exact Or.inl ⟨f2, h_2, by rw [hf3.2.2]; exact ⟨h_0, h_1⟩⟩
    · exact Or.inl ⟨f1, h_1, by rw [hf3.2.1]; exact ⟨h_2, h_0⟩⟩
    · exact ht2 f0 f1 f2 hs3.1 (by rw [hs3.2.1]) (fun h => by have := congrArg (fun z : Fin b => z.val) h; simp [f0, f1] at this) h_0 h_1 h_2
    · exact Or.inl ⟨f0, h_0, by rw [hf3.1]; exact ⟨h_1, h_2⟩⟩
    · exact ht2 f1 f2 f0 hs3.2.1 (by rw [hs3.2.2]) (fun h => by have := congrArg (fun z : Fin b => z.val) h; simp [f1, f2] at this) h_1 h_2 h_0
    · exact ht2 f2 f0 f1 hs3.2.2 (by rw [hs3.1]) (fun h => by have := congrArg (fun z : Fin b => z.val) h; simp [f2, f0] at this) h_2 h_0 h_1
    · obtain ⟨i, hi⟩ := h0; rcases hfin3 i with rfl | rfl | rfl <;> simp_all
  · -- b = 4, q ∈ {3, 4}
    let f0 : Fin g.blocks := ⟨0, by omega⟩; let f1 : Fin g.blocks := ⟨1, by omega⟩
    let f2 : Fin g.blocks := ⟨2, by omega⟩; let f3 : Fin g.blocks := ⟨3, by omega⟩
    have hfin4 : ∀ i : Fin g.blocks, i = f0 ∨ i = f1 ∨ i = f2 ∨ i = f3 := fun i => by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    have hf4 : fPair hb f0 = (f2, f3) ∧ fPair hb f1 = (f3, f0) ∧ fPair hb f2 = (f0, f1) ∧ fPair hb f3 = (f1, f2) := by
      simp [fPair, hb4, cycShift, f0, f1, f2, f3]
    have hs4 : sPair hb f0 = (f1, f3) ∧ sPair hb f1 = (f0, f2) ∧ sPair hb f2 = (f3, f1) ∧ sPair hb f3 = (f2, f0) := by
      simp [sPair, hb4, f0, f1, f2, f3]
    cases h_0 : w f0 <;> cases h_1 : w f1 <;> cases h_2 : w f2 <;> cases h_3 : w f3
    · obtain ⟨i, hi⟩ := h1; rcases hfin4 i with rfl | rfl | rfl | rfl <;> simp_all
    · exact Or.inl ⟨f3, h_3, by rw [hf4.2.2.2]; exact ⟨h_1, h_2⟩⟩
    · exact Or.inl ⟨f2, h_2, by rw [hf4.2.2.1]; exact ⟨h_0, h_1⟩⟩
    · exact Or.inl ⟨f2, h_2, by rw [hf4.2.2.1]; exact ⟨h_0, h_1⟩⟩
    · exact Or.inl ⟨f1, h_1, by rw [hf4.2.1]; exact ⟨h_3, h_0⟩⟩
    · rcases hcheck_r2a f0 h_0 (by rw [hs4.1]; exact h_1) (by rw [hs4.1]; exact h_3) with hr | ⟨hi0, hnf0⟩
      · exact Or.inr (Or.inl hr)
      · refine Or.inr (Or.inl ⟨f2, h_2, by rw [hs4.2.2.1]; exact h_3, by rw [hs4.2.2.1]; exact h_1, fun hi2 => ?_⟩)
        exact Or.inr (huniq_nf ⟨0, hi0⟩ ⟨2, hi2⟩ (fun h => by simp at h) hnf0)
    · exact Or.inl ⟨f1, h_1, by rw [hf4.2.1]; exact ⟨h_3, h_0⟩⟩
    · rcases hcheck_r2a f0 h_0 (by rw [hs4.1]; exact h_1) (by rw [hs4.1]; exact h_3) with hr | ⟨hi0, hnf0⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl ⟨f2, by dsimp [f2]; omega, h_2, by rw [hs4.2.2.1]; exact h_3,
          huniq_nf ⟨0, hi0⟩ ⟨2, by omega⟩ (fun h => by simp at h) hnf0⟩))
    · exact Or.inl ⟨f0, h_0, by rw [hf4.1]; exact ⟨h_2, h_3⟩⟩
    · exact Or.inl ⟨f3, h_3, by rw [hf4.2.2.2]; exact ⟨h_1, h_2⟩⟩
    · rcases hcheck_r2a f1 h_1 (by rw [hs4.2.1]; exact h_0) (by rw [hs4.2.1]; exact h_2) with hr | ⟨hi1, hnf1⟩
      · exact Or.inr (Or.inl hr)
      · refine Or.inr (Or.inl ⟨f3, h_3, by rw [hs4.2.2.2]; exact h_2, by rw [hs4.2.2.2]; exact h_0, fun hi3 => ?_⟩)
        exact Or.inr (huniq_nf ⟨1, hi1⟩ ⟨3, hi3⟩ (fun h => by simp at h) hnf1)
    · rcases hcheck_r2a f1 h_1 (by rw [hs4.2.1]; exact h_0) (by rw [hs4.2.1]; exact h_2) with hr | ⟨hi1, hnf1⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl ⟨f2, by dsimp [f2]; omega, h_2, by rw [hs4.2.2.1]; exact h_3,
          huniq_nf ⟨1, hi1⟩ ⟨2, by omega⟩ (fun h => by simp at h) hnf1⟩))
    · exact Or.inl ⟨f0, h_0, by rw [hf4.1]; exact ⟨h_2, h_3⟩⟩
    · rcases hcheck_r2a f2 h_2 (by rw [hs4.2.2.1]; exact h_3) (by rw [hs4.2.2.1]; exact h_1) with hr | ⟨hi2, hnf2⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl ⟨f0, by dsimp [f0]; omega, h_0, by rw [hs4.1]; exact h_1,
          huniq_nf ⟨2, hi2⟩ ⟨0, by omega⟩ (fun h => by simp at h) hnf2⟩))
    · rcases hcheck_r2a f3 h_3 (by rw [hs4.2.2.2]; exact h_2) (by rw [hs4.2.2.2]; exact h_0) with hr | ⟨hi3, hnf3⟩
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl ⟨f1, by dsimp [f1]; omega, h_1, by rw [hs4.2.1]; exact h_0,
          huniq_nf ⟨3, hi3⟩ ⟨1, by omega⟩ (fun h => by simp at h) hnf3⟩))
    · obtain ⟨i, hi⟩ := h0; rcases hfin4 i with rfl | rfl | rfl | rfl <;> simp_all
  · -- b ≥ 5, 3 ≤ q ≤ b
    have hne4 : g.blocks ≠ 4 := by omega
    have hfp5 : ∀ i : Fin g.blocks, fPair hb i = (cycShift g.hblocks_pos i 1, cycShift g.hblocks_pos i 2) := fun i => by
      simp [fPair, hne4]
    have hsp5 : ∀ i : Fin g.blocks, sPair hb i = (cycShift g.hblocks_pos i 1, cycShift g.hblocks_pos i 2) := fun i => by
      simp [sPair, hne4]
    by_cases hr1 : (List.finRange g.blocks).any (fun i =>
        w i && !w (cycShift g.hblocks_pos i 1) && !w (cycShift g.hblocks_pos i 2)) = true
    · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hr1
      obtain ⟨h12, h3'⟩ := Bool.and_eq_true _ _ |>.mp hi
      obtain ⟨h1', h2'⟩ := Bool.and_eq_true _ _ |>.mp h12
      exact Or.inl ⟨i, h1', by rw [hfp5]; simpa using h2', by rw [hfp5]; simpa using h3'⟩
    · have hno100 : ∀ i : Fin g.blocks, w i = true → w (cycShift g.hblocks_pos i 1) = false →
          w (cycShift g.hblocks_pos i 2) = true := by
        intro i hi h1'
        cases h2' : w (cycShift g.hblocks_pos i 2)
        · exact absurd (List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hi, h1', h2']⟩) hr1
        · rfl
      have hno00 : ∀ i : Fin g.blocks, w i = false → w (cycShift g.hblocks_pos i 1) = true := by
        intro i hi
        cases h1' : w (cycShift g.hblocks_pos i 1)
        · exfalso
          obtain ⟨j, hj⟩ := h1
          obtain ⟨u, hu1, hu2⟩ := cyclic_transition_fin g.hblocks_pos
            (fun z => !(!w z && !w (cycShift g.hblocks_pos z 1)))
            ⟨j, by simp [hj]⟩
            ⟨i, by simp [hi, h1']⟩
          have hu2' : w (cycShift g.hblocks_pos u 1) = false ∧ w (cycShift g.hblocks_pos (cycShift g.hblocks_pos u 1) 1) = false := by
            cases ha : w (cycShift g.hblocks_pos u 1) <;>
            cases hb' : w (cycShift g.hblocks_pos (cycShift g.hblocks_pos u 1) 1) <;> simp_all
          have hu1' : w u = true := by
            cases ha : w u
            · simp [ha, hu2'.1] at hu1
            · rfl
          have hsh : cycShift g.hblocks_pos (cycShift g.hblocks_pos u 1) 1 = cycShift g.hblocks_pos u 2 := by
            apply Fin.ext; dsimp [cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
          rw [hsh] at hu2'
          have := hno100 u hu1' hu2'.1; rw [hu2'.2] at this; cases this
        · rfl
      by_cases h011 : (List.finRange g.blocks).any (fun i =>
          !w i && w (cycShift g.hblocks_pos i 1) && w (cycShift g.hblocks_pos i 2)) = true
      · obtain ⟨i0, _, hi0⟩ := List.any_eq_true.mp h011
        obtain ⟨h12, h2'⟩ := Bool.and_eq_true _ _ |>.mp hi0
        obtain ⟨h0', h1'⟩ := Bool.and_eq_true _ _ |>.mp h12
        have wi0 : w i0 = false := by simpa using h0'
        rcases hcheck_r2a i0 wi0 (by rw [hsp5]; exact h1') (by rw [hsp5]; exact h2') with hr | ⟨hi0q, hnf0⟩
        · exact Or.inr (Or.inl hr)
        · by_cases hlt : i0.val + 1 < q
          · let i1 := cycShift g.hblocks_pos i0 1
            have hi1v : i1.val = i0.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hi12 : cycShift g.hblocks_pos i1 1 = cycShift g.hblocks_pos i0 2 := by
              apply Fin.ext; dsimp [i1, cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
            exact Or.inr (Or.inr (Or.inl ⟨i1, by omega, h1', by rw [hsp5, hi12]; exact h2',
              huniq_nf ⟨i0.val, hi0q⟩ ⟨i1.val, by omega⟩ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega) hnf0⟩))
          · have hi0_eq : i0.val = q - 1 := by omega
            by_cases hqeq : q = g.blocks
            · let z0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
              have hi1_eq : cycShift g.hblocks_pos i0 1 = z0 := by
                apply Fin.ext; dsimp [cycShift, z0]; rw [show i0.val + 1 = g.blocks by omega, Nat.mod_self]
              have hi2_eq : cycShift g.hblocks_pos z0 1 = cycShift g.hblocks_pos i0 2 := by
                apply Fin.ext; simp [z0, cycShift]; rw [show i0.val + 2 = 1 + g.blocks by omega, Nat.add_mod_right]
              rw [hi1_eq] at h1'
              exact Or.inr (Or.inr (Or.inl ⟨z0, by omega, h1', by rw [hsp5, hi2_eq]; exact h2',
                huniq_nf ⟨i0.val, hi0q⟩ ⟨0, by omega⟩ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega) hnf0⟩))
            · have hqlt : q < g.blocks := by omega
              let fm2 : Fin g.blocks := ⟨q - 2, by omega⟩
              let fm3 : Fin g.blocks := ⟨q - 3, by omega⟩
              let fm1 : Fin g.blocks := ⟨q - 1, by omega⟩
              let fq : Fin g.blocks := ⟨q, by omega⟩
              have hfm1_eq : fm1 = i0 := Fin.ext hi0_eq.symm
              have hfm2_s : cycShift g.hblocks_pos fm2 1 = fm1 := by
                apply Fin.ext; simp [fm2, fm1, cycShift, show q - 2 + 1 = q - 1 by omega, Nat.mod_eq_of_lt (show q - 1 < g.blocks by omega)]
              have hfm3_s : cycShift g.hblocks_pos fm3 1 = fm2 := by
                apply Fin.ext; simp [fm3, fm2, cycShift, show q - 3 + 1 = q - 2 by omega, Nat.mod_eq_of_lt (show q - 2 < g.blocks by omega)]
              have hfm1_s : cycShift g.hblocks_pos fm1 1 = fq := by
                apply Fin.ext; simp [fm1, fq, cycShift, show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt hqlt]
              have wm1 : w fm1 = false := by rw [hfm1_eq]; exact wi0
              have wq : w fq = true := by rw [← hfm1_s, hfm1_eq]; exact h1'
              have wm2 : w fm2 = true := by
                cases h : w fm2
                · have := hno00 fm2 h; rw [hfm2_s, wm1] at this; cases this
                · rfl
              cases wm3 : w fm3
              · right; right; right; left
                refine ⟨by simp [hb5, hqlt], ?_⟩
                simp only [cQuad1, Nat.mod_eq_of_lt (show q - 2 < g.blocks by omega),
                           Nat.mod_eq_of_lt hqlt,
                           Nat.mod_eq_of_lt (show q - 3 < g.blocks by omega),
                           Nat.mod_eq_of_lt (show q - 1 < g.blocks by omega)]
                exact ⟨wm2, wq, wm3, wm1⟩
              · exact Or.inr (Or.inr (Or.inl ⟨fm3, by dsimp [fm3]; omega, wm3, by rw [hsp5, hfm3_s]; exact wm2,
                  huniq_nf ⟨i0.val, hi0q⟩ ⟨q - 3, by omega⟩ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega) hnf0⟩))
      · have hno11 : ∀ i : Fin g.blocks, w i = true → w (cycShift g.hblocks_pos i 1) = false := by
          intro i hi
          cases h1' : w (cycShift g.hblocks_pos i 1)
          · rfl
          · exfalso
            obtain ⟨j, hj, hjn⟩ := cyclic_transition_fin g.hblocks_pos w h1 h0
            obtain ⟨u, hu1, hu2⟩ := cyclic_transition_fin g.hblocks_pos
              (fun z => !(w z && w (cycShift g.hblocks_pos z 1)))
              ⟨j, by simp [hjn]⟩
              ⟨i, by simp [hi, h1']⟩
            have hu2' : w (cycShift g.hblocks_pos u 1) = true ∧ w (cycShift g.hblocks_pos (cycShift g.hblocks_pos u 1) 1) = true := by
              cases ha : w (cycShift g.hblocks_pos u 1) <;>
              cases hb' : w (cycShift g.hblocks_pos (cycShift g.hblocks_pos u 1) 1) <;> simp_all
            have hu1' : w u = false := by
              cases ha : w u
              · rfl
              · simp [ha, hu2'.1] at hu1
            have hsh : cycShift g.hblocks_pos (cycShift g.hblocks_pos u 1) 1 = cycShift g.hblocks_pos u 2 := by
              apply Fin.ext; dsimp [cycShift]; rw [Nat.mod_add_mod, Nat.add_assoc]
            rw [hsh] at hu2'
            exact h011 (List.any_eq_true.mpr ⟨u, List.mem_finRange u, by simp [hu1', hu2'.1, hu2'.2]⟩)
        have halt : ∀ m : Nat, w ⟨(m + 1) % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ =
            !(w ⟨m % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩) := by
          intro m
          let fm : Fin g.blocks := ⟨m % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩
          have hsh : cycShift g.hblocks_pos fm 1 = ⟨(m + 1) % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ := by
            apply Fin.ext; simp [fm, cycShift, Nat.add_mod, Nat.mod_mod]
          rw [← hsh]
          cases h : w fm
          · rw [hno00 fm h]; rfl
          · rw [hno11 fm h]; rfl
        have hpar : ∀ m : Nat, w ⟨m % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ =
            xor (decide (m % 2 = 1)) (w ⟨0, g.hblocks_pos⟩) := by
          intro m; induction m with
          | zero => simp
          | succ m ih =>
              rw [halt m, ih]
              cases h0' : w ⟨0, g.hblocks_pos⟩
              · by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega
              · by_cases hm : m % 2 = 1 <;> simp [hm] <;> omega
        have heven : g.blocks % 2 = 0 := by
          have hp := hpar g.blocks
          have hm : (⟨g.blocks % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ : Fin g.blocks) = ⟨0, g.hblocks_pos⟩ :=
            Fin.ext (Nat.mod_self _)
          rw [hm] at hp
          cases h0' : w ⟨0, g.hblocks_pos⟩ <;> simp [h0'] at hp <;> omega
        have hstep4 : ∀ m : Nat, w ⟨m % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ = false →
            w ⟨(m + 1) % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ = true ∧
            w ⟨(m + 2) % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ = false ∧
            w ⟨(m + 3) % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩ = true := by
          intro m hm
          have s1 := halt m; rw [hm] at s1
          have s2 := halt (m + 1); rw [s1] at s2
          have s3 := halt (m + 2); rw [s2] at s3
          exact ⟨s1, s2, s3⟩
        cases hq3w : w ⟨(q - 3) % g.blocks, Nat.mod_lt _ g.hblocks_pos⟩
        · have ⟨s1, s2, s3⟩ := hstep4 (q - 3) hq3w
          right; right; right; left
          refine ⟨by simp [hb5, heven], ?_⟩
          simp only [cQuad1]
          rw [show q - 3 + 1 = q - 2 by omega] at s1
          rw [show q - 3 + 2 = q - 1 by omega] at s2
          rw [show q - 3 + 3 = q by omega] at s3
          exact ⟨s1, s3, hq3w, s2⟩
        · have s1 := halt (q - 3); rw [hq3w] at s1
          have s2 := halt (q - 3 + 1); rw [s1] at s2
          have s3 := halt (q - 3 + 2); rw [s2] at s3
          have s4 := halt (q - 3 + 3); rw [s3] at s4
          have s5 := halt (q - 3 + 4); rw [s4] at s5
          right; right; right; right
          refine ⟨by simp [hb5, heven], ?_⟩
          simp only [cQuad2]
          rw [show q - 3 + 2 = q - 1 by omega] at s2
          rw [show q - 3 + 3 = q by omega] at s3
          rw [show q - 3 + 4 = q + 1 by omega] at s4
          rw [show q - 3 + 5 = q + 2 by omega] at s5
          exact ⟨s2, s4, s3, s5⟩

/-- **Theorem T4 (Part 1b — Semantic exactness of `gammaEmb`)**. -/
theorem gammaEmb_exact_semantic {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n)
    (hE : SelectorBehaviour g.inB q E) :
    IsExactGuardFor g (gammaEmb g hb E) := by
  let b := g.blocks
  let useC1 : Bool := decide (5 ≤ b ∧ (q < b ∨ b % 2 = 0))
  let useC2 : Bool := decide (5 ≤ b ∧ b % 2 = 0)
  let q1 := cQuad1 hb q
  let q2 := cQuad2 hb q
  let facs := gammaEmbFactors g hb E
  have hfac_ne : facs ≠ [] := by
    unfold facs gammaEmbFactors; intro h
    have := List.append_eq_nil_iff.mp h
    have h1 := List.append_eq_nil_iff.mp this.1
    have h2 := List.append_eq_nil_iff.mp h1.1
    have h3 := List.append_eq_nil_iff.mp h2.1
    have h4 := List.append_eq_nil_iff.mp h3.1
    have hl := congrArg List.length h4.1; simp at hl; omega
  have hmem_F : ∀ i : Fin b,
      CloneTerm.join (blockConj g i) (.meet (.invP (blockConj g i)) (.join (repLit g (fPair hb i).1) (repLit g (fPair hb i).2))) ∈ facs := fun i => by
    unfold facs gammaEmbFactors; simp only [List.mem_append]; left; left; left; left; left
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hmem_S : ∀ i : Fin b,
      CloneTerm.join (repLit g (sPair hb i).1) (.meet (.invP (repLit g (sPair hb i).2))
        (if hi : i.val < q then CloneTerm.join (E ⟨i.val, hi⟩) (repLit g i) else nuTerm (repLit g i))) ∈ facs := fun i => by
    unfold facs gammaEmbFactors; simp only [List.mem_append]; left; left; left; left; right
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hmem_C1 : useC1 = true →
      cFactor (repLit g q1.1) (repLit g q1.2.1) (repLit g q1.2.2.1) (repLit g q1.2.2.2) ∈ facs := fun hc => by
    unfold facs gammaEmbFactors; simp only [List.mem_append]; left; left; left; right; left
    rw [show decide (5 ≤ g.blocks ∧ (q < g.blocks ∨ g.blocks % 2 = 0)) = true from hc]; exact List.Mem.head _
  have hmem_C2 : useC2 = true →
      cFactor (repLit g q2.1) (repLit g q2.2.1) (repLit g q2.2.2.1) (repLit g q2.2.2.2) ∈ facs := fun hc => by
    unfold facs gammaEmbFactors; simp only [List.mem_append]; left; left; left; right; right
    rw [show decide (5 ≤ g.blocks ∧ g.blocks % 2 = 0) = true from hc]; exact List.Mem.head _
  have hmem_MM : ∀ p r : Fin b, p.val < r.val →
      CloneTerm.join (.invP (repLit g p)) (.invP (repLit g r)) ∈ facs := fun p r hlt => by
    unfold facs gammaEmbFactors; simp only [List.mem_append]; right
    exact List.mem_map.mpr ⟨(p, r), mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange p) (List.mem_finRange r) hlt, rfl⟩
  have hpm_cover : ∀ (x : Word k n) (p r : Fin b), p ≠ r →
      evalTerm (embed x) (repLit g p) = Mk.invP (evalTerm (embed x) (repLit g r)) →
      ∃ t ∈ facs, evalTerm (embed x) t = evalTerm (embed x) (repLit g p) := by
    intro x p r hne heq
    let repPM : List (Fin b × Fin b) :=
      (List.finRange b).map (sPair hb) ++
      (if useC1 then [(q1.1, q1.2.1)] else []) ++
      (if useC2 then [(q2.1, q2.2.1)] else [])
    cases hm : memDecList (p, r) repPM with
    | false =>
        refine ⟨CloneTerm.join (repLit g p) (.invP (repLit g r)), ?_, ?_⟩
        · unfold facs gammaEmbFactors; simp only [List.mem_append]; left; right
          exact List.mem_map.mpr ⟨(p, r), List.mem_filter.mpr ⟨allOrderedDistinct_spec.2.2 (p, r) |>.mpr hne,
            by rw [show memDecList (p, r) _ = false from hm]; rfl⟩, rfl⟩
        · simp [evalTerm, heq, Mk.join_self]
    | true =>
        have hin := (memDecList_eq_true (p, r) repPM).mp hm
        simp only [repPM, List.mem_append] at hin
        rcases hin with (hs | hc1) | hc2
        · rcases List.mem_map.mp hs with ⟨i, _, hi⟩
          have h1 := congrArg Prod.fst hi; have h2 := congrArg Prod.snd hi; dsimp at h1 h2
          refine ⟨_, hmem_S i, ?_⟩
          simp only [evalTerm, h1, h2, heq, Mk.join_meet_absorb]
        · cases hu1 : useC1 with
          | false => simp [hu1] at hc1
          | true =>
              simp only [hu1, ite_true, List.mem_singleton] at hc1
              have h1 := congrArg Prod.fst hc1; have h2 := congrArg Prod.snd hc1; dsimp at h1 h2
              refine ⟨_, hmem_C1 hu1, ?_⟩
              simp only [cFactor, evalTerm, ← h1, ← h2, heq, Mk.join_meet_absorb]
        · cases hu2 : useC2 with
          | false => simp [hu2] at hc2
          | true =>
              simp only [hu2, ite_true, List.mem_singleton] at hc2
              have h1 := congrArg Prod.fst hc2; have h2 := congrArg Prod.snd hc2; dsimp at h1 h2
              refine ⟨_, hmem_C2 hu2, ?_⟩
              simp only [cFactor, evalTerm, ← h1, ← h2, heq, Mk.join_meet_absorb]
  have hopp_bot : ∀ (x : Word k n) (p r : Fin b) (o : Fin k) (s : Bool), p ≠ r →
      evalTerm (embed x) (repLit g p) = .atom o s →
      evalTerm (embed x) (repLit g r) = .atom o (!s) →
      ∀ t0 ts, facs = t0 :: ts → evalTerm (embed x) (meetAll t0 ts) = .bot := by
    intro x p r o s hne hp hr t0 ts hf
    obtain ⟨t1, hm1, hv1⟩ := hpm_cover x p r hne (by simp [hp, hr, Mk.invP])
    obtain ⟨t2, hm2, hv2⟩ := hpm_cover x r p hne.symm (by simp [hp, hr, Mk.invP])
    rw [hp] at hv1; rw [hr] at hv2; rw [hf] at hm1 hm2
    exact evalTerm_meetAll_bot_of_two_atoms (embed x)
      (c1 := .atom o s) (c2 := .atom o (!s)) trivial trivial
      (fun h => by injection h with _ hs; cases s <;> simp at hs) t0 ts
      (by cases hm1 with | head => exact Or.inl hv1 | tail _ hm => exact Or.inr ⟨t1, hm, hv1⟩)
      (by cases hm2 with | head => exact Or.inl hv2 | tail _ hm => exact Or.inr ⟨t2, hm, hv2⟩)
  cases hf : facs with
  | nil => exact absurd hf hfac_ne
  | cons t0 ts =>
      have hge : gammaEmb g hb E = meetAll t0 ts := by
        unfold gammaEmb
        have hf' : gammaEmbFactors g hb E = t0 :: ts := hf
        rw [hf']
      have hbot_mem : ∀ (x : Word k n), (∃ t ∈ facs, evalTerm (embed x) t = .bot) → evalTerm (embed x) (meetAll t0 ts) = .bot := by
        intro x ⟨t, hm, htb⟩; rw [hf] at hm
        exact evalTerm_meetAll_bot (embed x) t0 ts (by cases hm with | head => exact Or.inl htb | tail _ h => exact Or.inr ⟨t, h, htb⟩)
      have htwo_mem : ∀ (x : Word k n) (c1 c2 : Mk k), Mk.isCarrierAtom c1 → Mk.isCarrierAtom c2 → c1 ≠ c2 →
          (∃ t ∈ facs, evalTerm (embed x) t = c1) → (∃ t ∈ facs, evalTerm (embed x) t = c2) →
          evalTerm (embed x) (meetAll t0 ts) = .bot := by
        intro x c1 c2 hc1 hc2 hne ⟨t1, hm1, hv1⟩ ⟨t2, hm2, hv2⟩; rw [hf] at hm1 hm2
        exact evalTerm_meetAll_bot_of_two_atoms (embed x) hc1 hc2 hne t0 ts
          (by cases hm1 with | head => exact Or.inl hv1 | tail _ h => exact Or.inr ⟨t1, h, hv1⟩)
          (by cases hm2 with | head => exact Or.inl hv2 | tail _ h => exact Or.inr ⟨t2, h, hv2⟩)
      apply isExactGuardFor_of_cases
      · intro x hsc; rw [hge, evalTerm_meetAll_top]
        obtain ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normLit g x).mp hsc
        have hEn := hE.2.1 k x hB
        have hpair_top : ∀ p r : Fin b, p ≠ r → ∀ f1 f2 : Bool,
            Mk.join (Mk.invPBool f1 (evalTerm (embed x) (repLit g p)))
                    (Mk.invPBool f2 (evalTerm (embed x) (repLit g r))) = .top := by
          intro p r hne f1 f2
          have h1 := hnf p; have h2 := hnf r; rw [← eval_repLit_eq_norm] at h1 h2
          cases hu1 : evalTerm (embed x) (repLit g p) with
          | bot | top | neut => rw [hu1] at h1; cases h1
          | atom o1 s1 => cases hu2 : evalTerm (embed x) (repLit g r) with
            | bot | top | neut => rw [hu2] at h2; cases h2
            | atom o2 s2 =>
                rw [eval_repLit_eq_norm] at hu1 hu2
                have ho := hdiff p r hne o1 s1 o2 s2 hu1 hu2
                simp only [Mk.invPBool_atom]
                exact Mk.join_ne_atoms _ _ trivial trivial (fun h => ho (by injection h))
        have hall_top : ∀ t ∈ facs, evalTerm (embed x) t = .top := by
          intro t ht; unfold facs gammaEmbFactors at ht; simp only [List.mem_append] at ht
          rcases ht with ((((h1 | h2) | (hc1 | hc2)) | h3) | h4) | h5
          · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩
            have hz := eval_blockConj_spec g x i (fun j hj => by rw [eval_repLit_eq_norm]; exact hcls i j hj)
            have hi := hnf i; rw [← eval_repLit_eq_norm] at hi
            have hp := hpair_top _ _ (fPair_distinct hb i).2.2 false false
            simp only [Mk.invPBool, Bool.false_eq_true, ite_false] at hp
            simp only [evalTerm, hz, hp, Mk.meet_top_right]
            exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hi)
              (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hi)) (Mk.invP_ne_self_of_nonFixed _ hi).symm
          · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩
            have hqi : evalTerm (embed x) (if hi : i.val < q then CloneTerm.join (E ⟨i.val, hi⟩) (repLit g i) else nuTerm (repLit g i)) = .top := by
              have hi' := hnf i; rw [← eval_repLit_eq_norm] at hi'
              split
              · simp only [evalTerm, hEn _]
                exact Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed hi')
                  (fun h => by rw [← h] at hi'; cases hi')
              · simp only [nuTerm, evalTerm]
                exact Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed hi')
                  (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hi')) (Mk.invP_ne_self_of_nonFixed _ hi').symm
            have hp := hpair_top _ _ (sPair_distinct hb i).2.2 false true
            simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at hp
            simp only [evalTerm, hqi, Mk.meet_top_right]; exact hp
          · split at hc1
            · cases hc1 with
              | tail _ h => cases h
              | head =>
                  have hne_ac : q1.1 ≠ q1.2.1 := fun h =>
                    cyc_add_ne_add (by omega : 0 < b) (q - 2) 0 2 (by omega) (by omega) (by omega)
                      (by simpa [q1, cQuad1, show q - 2 + 2 = q by omega] using congrArg Fin.val h)
                  have hne_df : q1.2.2.1 ≠ q1.2.2.2 := fun h =>
                    cyc_add_ne_add (by omega : 0 < b) (q - 3) 0 2 (by omega) (by omega) (by omega)
                      (by simpa [q1, cQuad1, show q - 3 + 2 = q - 1 by omega] using congrArg Fin.val h)
                  have hp1 := hpair_top _ _ hne_df false false
                  have hp2 := hpair_top _ _ hne_ac false true
                  simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at hp1 hp2
                  change Mk.join _ (Mk.meet _ (Mk.join _ _)) = .top
                  dsimp only [q1] at hp1 hp2
                  rw [hp1, Mk.meet_top_right]; exact hp2
            · cases hc1
          · split at hc2
            · cases hc2 with
              | tail _ h => cases h
              | head =>
                  have hne_ac : q2.1 ≠ q2.2.1 := fun h =>
                    cyc_add_ne_add (by omega : 0 < b) (q - 1) 0 2 (by omega) (by omega) (by omega)
                      (by simpa [q2, cQuad2, show q - 1 + 2 = q + 1 by omega] using congrArg Fin.val h)
                  have hne_df : q2.2.2.1 ≠ q2.2.2.2 := fun h =>
                    cyc_add_ne_add (by omega : 0 < b) q 0 2 (by omega) (by omega) (by omega)
                      (by simpa [q2, cQuad2] using congrArg Fin.val h)
                  have hp1 := hpair_top _ _ hne_df false false
                  have hp2 := hpair_top _ _ hne_ac false true
                  simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at hp1 hp2
                  change Mk.join _ (Mk.meet _ (Mk.join _ _)) = .top
                  dsimp only [q2] at hp1 hp2
                  rw [hp1, Mk.meet_top_right]; exact hp2
            · cases hc2
          · rcases List.mem_map.mp h3 with ⟨p, hp, rfl⟩
            have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) (List.mem_filter.mp hp).1
            simpa [evalTerm, Mk.invPBool] using hpair_top p.1 p.2 (fun h => by have := congrArg Fin.val h; omega) false false
          · rcases List.mem_map.mp h4 with ⟨p, hp, rfl⟩
            have hne := allOrderedDistinct_spec.2.2 p |>.mp (List.mem_filter.mp hp).1
            simpa [evalTerm, Mk.invPBool] using hpair_top p.1 p.2 hne false true
          · rcases List.mem_map.mp h5 with ⟨p, hp, rfl⟩
            have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hp
            simpa [evalTerm, Mk.invPBool] using hpair_top p.1 p.2 (fun h => by have := congrArg Fin.val h; omega) true true
        exact ⟨hall_top t0 (by rw [hf]; exact List.Mem.head _), fun t ht => hall_top t (by rw [hf]; exact List.Mem.tail _ ht)⟩
      · intro x hd; rw [hge]
        have hu_n : ∀ i : Fin b, evalTerm (embed x) (repLit g i) = .neut := fun i => by
          simp [repLit, evalTerm, embed, hd _ (g.repCoord_inB_false i), embedAtom]
        have hz_n : ∀ i : Fin b, evalTerm (embed x) (blockConj g i) = .neut := fun i => by
          rw [eval_blockConj_spec g x i (fun j hj => by
            rw [hu_n i, (eval_normLit_eq_neut_iff g x j).mpr (hd j (g.inBlock_inB_false (List.mem_filter.mp hj).2))]), hu_n i]
        have hall_n : ∀ t ∈ facs, evalTerm (embed x) t = .neut := by
          intro t ht; unfold facs gammaEmbFactors at ht; simp only [List.mem_append] at ht
          rcases ht with ((((h1 | h2) | (hc1 | hc2)) | h3) | h4) | h5
          · rcases List.mem_map.mp h1 with ⟨i, _, rfl⟩; simp [evalTerm, hz_n i, Mk.invP, Mk.join_meet_absorb]
          · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩; simp [evalTerm, hu_n, Mk.invP, Mk.join_meet_absorb]
          · split at hc1
            · cases hc1 with | tail _ h => cases h | head => simp [cFactor, evalTerm, hu_n, Mk.invP, Mk.join_meet_absorb]
            · cases hc1
          · split at hc2
            · cases hc2 with | tail _ h => cases h | head => simp [cFactor, evalTerm, hu_n, Mk.invP, Mk.join_meet_absorb]
            · cases hc2
          · rcases List.mem_map.mp h3 with ⟨p, _, rfl⟩; simp [evalTerm, hu_n, Mk.join_self]
          · rcases List.mem_map.mp h4 with ⟨p, _, rfl⟩; simp [evalTerm, hu_n, Mk.invP, Mk.join_self]
          · rcases List.mem_map.mp h5 with ⟨p, _, rfl⟩; simp [evalTerm, hu_n, Mk.invP, Mk.join_self]
        exact evalTerm_meetAll_eq_const (embed x) .neut t0 ts
          (hall_n t0 (by rw [hf]; exact List.Mem.head _)) (fun t ht => hall_n t (by rw [hf]; exact List.Mem.tail _ ht))
      · intro x hns hnd; rw [hge]
        rcases classify_word_blocks g x hnd with ⟨r, hrb⟩ | ⟨hall, hrest⟩
        · exact hbot_mem x ⟨_, hmem_F r, by simp [evalTerm, hrb, Mk.invP, Mk.meet_bot_left, Mk.join_self]⟩
        · rcases hrest with ⟨p, r, hne, o, sp, sr, hxp, hxr⟩ | ⟨hdiff, hex_some, hnone | hfull⟩
          · have hup : evalTerm (embed x) (repLit g p) = .atom o sp := by simp [repLit, evalTerm, embed, hxp, embedAtom]
            have hur : evalTerm (embed x) (repLit g r) = .atom o sr := by simp [repLit, evalTerm, embed, hxr, embedAtom]
            by_cases hsp : sp = sr
            · subst hsp
              have hmm_ex : ∃ t ∈ facs, evalTerm (embed x) t = .atom o (!sp) := by
                have hv : p.val ≠ r.val := fun h => hne (Fin.ext h)
                by_cases hlt : p.val < r.val
                · exact ⟨_, hmem_MM p r hlt, by simp [evalTerm, hup, hur, Mk.invP, Mk.join_self]⟩
                · exact ⟨_, hmem_MM r p (by omega), by simp [evalTerm, hup, hur, Mk.invP, Mk.join_self]⟩
              let op := ordPair p r
              let repPP : List (Fin b × Fin b) :=
                (List.finRange b).map (fun i => let pr := fPair hb i; ordPair pr.1 pr.2) ++
                (if useC1 then [ordPair q1.2.2.1 q1.2.2.2] else []) ++
                (if useC2 then [ordPair q2.2.2.1 q2.2.2.2] else [])
              cases hpp : memDecList op repPP with
              | false =>
                  have hop_val : evalTerm (embed x) (CloneTerm.join (repLit g op.1) (repLit g op.2)) = .atom o sp := by
                    dsimp only [op, ordPair]; split <;> simp [evalTerm, hup, hur, Mk.join_self]
                  refine htwo_mem x (.atom o sp) (.atom o (!sp)) trivial trivial
                    (fun h => by injection h with _ hs; cases sp <;> simp at hs) ⟨_, ?_, hop_val⟩ hmm_ex
                  unfold facs gammaEmbFactors; simp only [List.mem_append]; left; left; right
                  exact List.mem_map.mpr ⟨op, List.mem_filter.mpr ⟨ordPair_mem_allPairs hne,
                    by rw [show memDecList op _ = false from hpp]; rfl⟩, rfl⟩
              | true =>
                  have hin := (memDecList_eq_true op repPP).mp hpp
                  simp only [repPP, List.mem_append] at hin
                  have hinner_join : ∀ a c' : Fin b, ordPair a c' = op →
                      Mk.join (evalTerm (embed x) (repLit g a)) (evalTerm (embed x) (repLit g c')) = .atom o sp := by
                    intro a c' heq
                    unfold ordPair at heq
                    dsimp only [op, ordPair] at heq
                    split at heq <;> split at heq <;> simp only [Prod.mk.injEq] at heq <;>
                      simp [heq.1, heq.2, hup, hur, Mk.join_self]
                  rcases hin with (hf' | hc1) | hc2
                  · rcases List.mem_map.mp hf' with ⟨i, _, hi⟩
                    have hzi : evalTerm (embed x) (blockConj g i) = evalTerm (embed x) (repLit g i) := (hall i).2
                    by_cases hio : evalTerm (embed x) (repLit g i) = .atom o (!sp)
                    · have hip : p ≠ i := by
                        intro h; subst h; rw [hup] at hio; injection hio with _ hs; cases sp <;> simp at hs
                      exact hopp_bot x p i o sp hip hup hio t0 ts hf
                    · have hne_pi : Mk.invP (evalTerm (embed x) (repLit g i)) ≠ .atom o sp := fun h => hio (by
                        have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this)
                      have hia : Mk.isCarrierAtom (evalTerm (embed x) (repLit g i)) := embedAtom_isCarrierAtom _
                      have hpia : Mk.isCarrierAtom (Mk.invP (evalTerm (embed x) (repLit g i))) := (Mk.isCarrierAtom_invP_iff _).mpr hia
                      have hFi_val : evalTerm (embed x) (CloneTerm.join (blockConj g i) (.meet (.invP (blockConj g i)) (.join (repLit g (fPair hb i).1) (repLit g (fPair hb i).2)))) = evalTerm (embed x) (repLit g i) := by
                        simp only [evalTerm, hzi, hinner_join _ _ hi]
                        rw [Mk.meet_ne_atoms _ (.atom o sp) hpia trivial hne_pi, Mk.join_bot_right]
                      exact htwo_mem x (evalTerm (embed x) (repLit g i)) (.atom o (!sp)) hia trivial hio ⟨_, hmem_F i, hFi_val⟩ hmm_ex
                  · cases hu1 : useC1 with
                    | false => simp [hu1] at hc1
                    | true =>
                        simp only [hu1, ite_true, List.mem_singleton] at hc1
                        by_cases hco : evalTerm (embed x) (repLit g q1.2.1) = .atom o (!sp)
                        · exact hopp_bot x p q1.2.1 o sp (fun h => by subst h; rw [hup] at hco; injection hco with _ hs; cases sp <;> simp at hs) hup hco t0 ts hf
                        · by_cases hao : evalTerm (embed x) (repLit g q1.1) = .atom o (!sp)
                          · exact hopp_bot x p q1.1 o sp (fun h => by subst h; rw [hup] at hao; injection hao with _ hs; cases sp <;> simp at hs) hup hao t0 ts hf
                          · have hca : Mk.isCarrierAtom (evalTerm (embed x) (repLit g q1.2.1)) := embedAtom_isCarrierAtom _
                            have hpca := (Mk.isCarrierAtom_invP_iff _).mpr hca
                            have hne_pc : Mk.invP (evalTerm (embed x) (repLit g q1.2.1)) ≠ .atom o sp := fun h => hco (by
                              have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this)
                            have hcv : evalTerm (embed x) (cFactor (repLit g q1.1) (repLit g q1.2.1) (repLit g q1.2.2.1) (repLit g q1.2.2.2)) = evalTerm (embed x) (repLit g q1.1) := by
                              simp only [cFactor, evalTerm, hinner_join _ _ hc1.symm]
                              rw [Mk.meet_ne_atoms _ (.atom o sp) hpca trivial hne_pc, Mk.join_bot_right]
                            exact htwo_mem x (evalTerm (embed x) (repLit g q1.1)) (.atom o (!sp)) (embedAtom_isCarrierAtom _) trivial hao ⟨_, hmem_C1 hu1, hcv⟩ hmm_ex
                  · cases hu2 : useC2 with
                    | false => simp [hu2] at hc2
                    | true =>
                        simp only [hu2, ite_true, List.mem_singleton] at hc2
                        by_cases hco : evalTerm (embed x) (repLit g q2.2.1) = .atom o (!sp)
                        · exact hopp_bot x p q2.2.1 o sp (fun h => by subst h; rw [hup] at hco; injection hco with _ hs; cases sp <;> simp at hs) hup hco t0 ts hf
                        · by_cases hao : evalTerm (embed x) (repLit g q2.1) = .atom o (!sp)
                          · exact hopp_bot x p q2.1 o sp (fun h => by subst h; rw [hup] at hao; injection hao with _ hs; cases sp <;> simp at hs) hup hao t0 ts hf
                          · have hca : Mk.isCarrierAtom (evalTerm (embed x) (repLit g q2.2.1)) := embedAtom_isCarrierAtom _
                            have hpca := (Mk.isCarrierAtom_invP_iff _).mpr hca
                            have hne_pc : Mk.invP (evalTerm (embed x) (repLit g q2.2.1)) ≠ .atom o sp := fun h => hco (by
                              have := congrArg Mk.invP h; rw [Mk.invP_invP] at this; exact this)
                            have hcv : evalTerm (embed x) (cFactor (repLit g q2.1) (repLit g q2.2.1) (repLit g q2.2.2.1) (repLit g q2.2.2.2)) = evalTerm (embed x) (repLit g q2.1) := by
                              simp only [cFactor, evalTerm, hinner_join _ _ hc2.symm]
                              rw [Mk.meet_ne_atoms _ (.atom o sp) hpca trivial hne_pc, Mk.join_bot_right]
                            exact htwo_mem x (evalTerm (embed x) (repLit g q2.1)) (.atom o (!sp)) (embedAtom_isCarrierAtom _) trivial hao ⟨_, hmem_C2 hu2, hcv⟩ hmm_ex
            · have hsr : sr = !sp := by cases sp <;> cases sr <;> simp_all
              rw [hsr] at hur; exact hopp_bot x p r o sp hne hup hur t0 ts hf
          · -- Proper nonempty support
            obtain ⟨rs, hrs⟩ := hex_some; obtain ⟨rn, hrn⟩ := hnone
            let w : Fin b → Bool := fun i => (x (g.repCoord i)).isSome
            have hFn : ∃ t ∈ facs, evalTerm (embed x) t = .neut := by
              refine ⟨_, hmem_F rn, ?_⟩
              have hzn : evalTerm (embed x) (blockConj g rn) = .neut := by
                rw [(hall rn).2]; simp [repLit, evalTerm, embed, hrn, embedAtom]
              simp [evalTerm, hzn, Mk.invP, Mk.join_meet_absorb]
            have hE_disj : (∀ r : Fin q, evalTerm (embed x) (E r) = .neut) ∨
                (∃ r : Fin q, Mk.isNonFixed (evalTerm (embed x) (E r)) ∧ ∀ s : Fin q, s ≠ r → evalTerm (embed x) (E s) = .bot) ∨
                (∀ r : Fin q, evalTerm (embed x) (E r) = .neut ∨ evalTerm (embed x) (E r) = .bot) := by
              by_cases hBall : ∀ v, g.inB v = true → x v = none
              · exact Or.inl (hE.2.1 k x hBall)
              · obtain ⟨v, hv, hxv⟩ := exists_neutral_not_none g x hBall
                rcases hE.2.2 k x ⟨v, (List.mem_filter.mp hv).2, hxv⟩ with h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h.1)
            have hfire := gammaEmb_firing g hb hq3 hqb E (x := x) hE_disj w
              ⟨rs, by cases h : x (g.repCoord rs) <;> simp_all [w]⟩ ⟨rn, by simp [w, hrn]⟩
            have hhit_nf : ∀ i : Fin b, w i = true → ∀ t ∈ facs,
                evalTerm (embed x) t = evalTerm (embed x) (repLit g i) →
                evalTerm (embed x) (meetAll t0 ts) = .bot := by
              intro i wi t ht htv
              cases hxi : x (g.repCoord i) with
              | none => simp [w, hxi] at wi
              | some ob =>
                  rw [repLit, evalTerm, embed, hxi, embedAtom] at htv
                  exact htwo_mem x (.atom ob.1 ob.2) .neut trivial trivial (fun h => by cases h) ⟨t, ht, htv⟩ hFn
            have hw_false : ∀ i : Fin b, w i = false → evalTerm (embed x) (repLit g i) = .neut := fun i hwi => by
              cases h : x (g.repCoord i) with
              | none => simp only [repLit, evalTerm, embed, h, embedAtom]
              | some _ => simp only [w, h, Option.isSome_some, Bool.true_eq_false] at hwi
            rcases hfire with ⟨i, wi, w1, w2⟩ | ⟨i, wi, w1, w2, hEi⟩ | ⟨i, hi, wi, w1, hEb⟩ | ⟨hc1, wa, wc, wd, wf⟩ | ⟨hc2, wa, wc, wd, wf⟩
            · refine hhit_nf i wi _ (hmem_F i) ?_
              have hzi := (hall i).2
              have hn1 := hw_false _ w1; have hn2 := hw_false _ w2
              cases hxi : x (g.repCoord i) with
              | none => simp only [w, hxi, Option.isSome_none, Bool.false_eq_true] at wi
              | some ob =>
                  simp only [evalTerm, hzi, hn1, hn2, Mk.join_self]
                  simp only [repLit, evalTerm, embed, hxi, embedAtom, Mk.invP]
                  rw [Mk.meet_ne_atoms (.atom ob.1 (!ob.2)) .neut trivial trivial (fun h => by cases h), Mk.join_bot_right]
            · refine hhit_nf (sPair hb i).1 w1 _ (hmem_S i) ?_
              have hni := hw_false _ wi
              have hqi : evalTerm (embed x) (if hi : i.val < q then CloneTerm.join (E ⟨i.val, hi⟩) (repLit g i) else nuTerm (repLit g i)) = .neut := by
                by_cases hi : i.val < q
                · simp only [hi, dite_true, evalTerm, hni]
                  rcases hEi hi with h | h <;> simp only [h, Mk.join_self, Mk.join_bot_left]
                · simp only [hi, dite_false, nuTerm, evalTerm, hni, Mk.invP, Mk.join_self]
              cases hx2 : x (g.repCoord (sPair hb i).2) with
              | none => simp only [w, hx2, Option.isSome_none, Bool.false_eq_true] at w2
              | some ob2 =>
                  simp only [evalTerm, hqi]
                  have h2v : Mk.invP (evalTerm (embed x) (repLit g (sPair hb i).2)) = .atom ob2.1 (!ob2.2) := by
                    simp only [repLit, evalTerm, embed, hx2, embedAtom, Mk.invP]
                  rw [h2v, Mk.meet_ne_atoms (.atom ob2.1 (!ob2.2)) .neut trivial trivial (fun h => by cases h), Mk.join_bot_right]
            · refine hhit_nf (sPair hb i).1 w1 _ (hmem_S i) ?_
              simp only [evalTerm, hi, dite_true, hEb, Mk.join_bot_left]
              cases hxi : x (g.repCoord i) with
              | none => simp only [w, hxi, Option.isSome_none, Bool.false_eq_true] at wi
              | some obi =>
                  cases hx2 : x (g.repCoord (sPair hb i).2) with
                  | none =>
                      simp only [repLit, evalTerm, embed, hxi, hx2, embedAtom, Mk.invP]
                      rw [Mk.meet_ne_atoms .neut (.atom obi.1 obi.2) trivial trivial (fun h => by cases h), Mk.join_bot_right]
                  | some ob2 =>
                      have ho := hdiff _ i (sPair_distinct hb i).2.1 ob2.1 ob2.2 obi.1 obi.2 hx2 hxi
                      simp only [repLit, evalTerm, embed, hxi, hx2, embedAtom, Mk.invP]
                      rw [Mk.meet_ne_atoms (.atom ob2.1 (!ob2.2)) (.atom obi.1 obi.2) trivial trivial
                        (fun h => ho (by injection h)), Mk.join_bot_right]
            · refine hhit_nf q1.1 wa _ (hmem_C1 hc1) ?_
              have hnd' := hw_false _ wd; have hnf' := hw_false _ wf
              cases hxc : x (g.repCoord q1.2.1) with
              | none => exact absurd (by simpa [w, hxc, q1] using wc) Bool.false_ne_true
              | some obc =>
                  dsimp only [cFactor, evalTerm]
                  rw [show evalTerm (embed x) (repLit g q1.2.2.1) = .neut from hnd',
                      show evalTerm (embed x) (repLit g q1.2.2.2) = .neut from hnf', Mk.join_self]
                  have hcv : Mk.invP (evalTerm (embed x) (repLit g q1.2.1)) = .atom obc.1 (!obc.2) := by
                    simp only [repLit, evalTerm, embed, hxc, embedAtom, Mk.invP]
                  rw [hcv, Mk.meet_ne_atoms (.atom obc.1 (!obc.2)) .neut trivial trivial (fun h => by cases h), Mk.join_bot_right]
            · refine hhit_nf q2.1 wa _ (hmem_C2 hc2) ?_
              have hnd' := hw_false _ wd; have hnf' := hw_false _ wf
              cases hxc : x (g.repCoord q2.2.1) with
              | none => exact absurd (by simpa [w, hxc, q2] using wc) Bool.false_ne_true
              | some obc =>
                  dsimp only [cFactor, evalTerm]
                  rw [show evalTerm (embed x) (repLit g q2.2.2.1) = .neut from hnd',
                      show evalTerm (embed x) (repLit g q2.2.2.2) = .neut from hnf', Mk.join_self]
                  have hcv : Mk.invP (evalTerm (embed x) (repLit g q2.2.1)) = .atom obc.1 (!obc.2) := by
                    simp only [repLit, evalTerm, embed, hxc, embedAtom, Mk.invP]
                  rw [hcv, Mk.meet_ne_atoms (.atom obc.1 (!obc.2)) .neut trivial trivial (fun h => by cases h), Mk.join_bot_right]
          · -- Full support, distinct orbits, x|_B ≠ e^h
            have hexB : ∃ v, g.inB v = true ∧ x v ≠ none := by
              obtain ⟨v, hv, hxv⟩ := exists_neutral_not_none g x fun hB => by
                apply hns; rw [sameCell_iff_normLit]
                refine ⟨hB, fun r j hj => by rw [← eval_repLit_eq_norm]; exact (hall r).1 j hj,
                  fun r => by rw [← eval_repLit_eq_norm, repLit, evalTerm, embed]; cases h : x (g.repCoord r); exact absurd h (hfull r); trivial,
                  fun r1 r2 hne o1 s1 o2 s2 h1 h2 => ?_⟩
                rw [← eval_repLit_eq_norm, repLit, evalTerm, embed] at h1 h2
                exact hdiff r1 r2 hne o1 s1 o2 s2 (embedAtom_inj h1) (embedAtom_inj h2)
              exact ⟨v, (List.mem_filter.mp hv).2, hxv⟩
            have htwo_bot : ∃ r1 r2 : Fin q, r1 ≠ r2 ∧
                evalTerm (embed x) (E r1) = .bot ∧ evalTerm (embed x) (E r2) = .bot := by
              rcases hE.2.2 k x hexB with ⟨r0, _, hbot⟩ | ⟨_, hcnt⟩
              · by_cases h0 : r0.val = 0
                · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fun h => by simp at h,
                    hbot _ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega),
                    hbot _ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega)⟩
                · by_cases h1 : r0.val = 1
                  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fun h => by simp at h,
                      hbot _ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega),
                      hbot _ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega)⟩
                  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simp at h,
                      hbot _ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega),
                      hbot _ (fun h => by have := congrArg (fun z : Fin q => z.val) h; dsimp at this; omega)⟩
              · obtain ⟨r1, _, hr1⟩ := (countP_pos_iff_exists _ _).mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) hcnt)
                have hr1' := decide_eq_true_iff.mp hr1
                have hpos2 : 0 < (List.finRange q).countP (fun r => decide (evalTerm (embed x) (E r) = .bot) && !decide (r = r1)) := by
                  have hle := countP_le_of_imp
                    (fun r : Fin q => decide (evalTerm (embed x) (E r) = .bot))
                    (fun r => (decide (evalTerm (embed x) (E r) = .bot) && !decide (r = r1)) || decide (r = r1))
                    (List.finRange q) (fun r _ hr => by by_cases h : r = r1 <;> simp [h, hr])
                  have hor := countP_or_add_and
                    (fun r : Fin q => decide (evalTerm (embed x) (E r) = .bot) && !decide (r = r1))
                    (fun r => decide (r = r1)) (List.finRange q)
                  rw [countP_eq_beq r1 _ (List.nodup_finRange q), if_pos (List.mem_finRange r1)] at hor
                  omega
                obtain ⟨r2, _, hr2⟩ := (countP_pos_iff_exists _ _).mp hpos2
                obtain ⟨hb2, hne⟩ := Bool.and_eq_true _ _ |>.mp hr2
                exact ⟨r1, r2, Ne.symm (by simpa using hne), hr1', decide_eq_true_iff.mp hb2⟩
            obtain ⟨r1, r2, hne, hb1, hb2⟩ := htwo_bot
            let i1 : Fin b := ⟨r1.val, by omega⟩
            let i2 : Fin b := ⟨r2.val, by omega⟩
            have hs_val : ∀ (r : Fin q), evalTerm (embed x) (E r) = .bot →
                ∃ t ∈ facs, evalTerm (embed x) t = evalTerm (embed x) (repLit g (sPair hb ⟨r.val, by omega⟩).1) := by
              intro r hbr; refine ⟨_, hmem_S ⟨r.val, by omega⟩, ?_⟩
              simp only [evalTerm, r.isLt, dite_true, hbr, Mk.join_bot_left]
              cases hxr : x (g.repCoord ⟨r.val, by omega⟩) with
              | none => exact absurd hxr (hfull _)
              | some obr =>
                  cases hx2 : x (g.repCoord (sPair hb ⟨r.val, by omega⟩).2) with
                  | none => exact absurd hx2 (hfull _)
                  | some ob2 =>
                      have ho := hdiff _ ⟨r.val, by omega⟩ (sPair_distinct hb _).2.1 ob2.1 ob2.2 obr.1 obr.2 hx2 hxr
                      simp only [repLit, evalTerm, embed, hxr, hx2, embedAtom, Mk.invP]
                      rw [Mk.meet_ne_atoms (.atom ob2.1 (!ob2.2)) (.atom obr.1 obr.2) trivial trivial
                        (fun h => ho (by injection h)), Mk.join_bot_right]
            have hne_s : (sPair hb i1).1 ≠ (sPair hb i2).1 := fun h => hne (Fin.ext (congrArg (fun z : Fin b => z.val) (sPair_fst_inj hb h)))
            cases hx1 : x (g.repCoord (sPair hb i1).1) with
            | none => exact absurd hx1 (hfull _)
            | some ob1 =>
                cases hx2 : x (g.repCoord (sPair hb i2).1) with
                | none => exact absurd hx2 (hfull _)
                | some ob2 =>
                    have ho := hdiff _ _ hne_s ob1.1 ob1.2 ob2.1 ob2.2 hx1 hx2
                    exact htwo_mem x (evalTerm (embed x) (repLit g (sPair hb i1).1))
                      (evalTerm (embed x) (repLit g (sPair hb i2).1))
                      (embedAtom_isCarrierAtom _) (embedAtom_isCarrierAtom _)
                      (fun h => by simp only [repLit, evalTerm, embed, hx1, hx2, embedAtom] at h; exact ho (by injection h))
                      (hs_val r1 hb1) (hs_val r2 hb2)

/-- **Theorem T4 (Part 1b — Syntactic exactness of `gammaEmb` for `AdmissibleE`)**. -/
theorem gammaEmb_exact {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n)
    (hE : AdmissibleE g.inB q E) :
    IsExactGuardFor g (gammaEmb g hb E) :=
  gammaEmb_exact_semantic g hb hq3 hqb E hE.1

/-! ### 5. Five Explicit `AdmissibleE` Families (Theorem T4 Part 2) -/

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) : ∀ r : Fin 3, P r
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2


private theorem meet_pair_eq_atom {k : Nat} {a b : Mk k} {o : Fin k} {s : Bool}
    (ha : Mk.isCarrierAtom a ∨ a = .bot) (hb : Mk.isCarrierAtom b ∨ b = .bot)
    (h : Mk.meet a b = .atom o s) : a = .atom o s ∧ b = .atom o s := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · by_cases he : a = b
      · rw [he, Mk.meet_self] at h; exact ⟨he.trans h, h⟩
      · rw [Mk.meet_ne_atoms a b ha hb he] at h; cases h
    · rw [Mk.meet_bot_right] at h; cases h
  · rw [Mk.meet_bot_left] at h; cases h

private theorem meet_atom_or_bot {k : Nat} {a b : Mk k}
    (ha : Mk.isCarrierAtom a ∨ a = .bot) (hb : Mk.isCarrierAtom b ∨ b = .bot) :
    Mk.isCarrierAtom (Mk.meet a b) ∨ Mk.meet a b = .bot := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · by_cases he : a = b
      · left; rw [he, Mk.meet_self]; exact hb
      · right; exact Mk.meet_ne_atoms a b ha hb he
    · right; exact Mk.meet_bot_right a
  · right; exact Mk.meet_bot_left b

private theorem meet_eq_neut_iff {k : Nat} {a b : Mk k}
    (ha : Mk.isCarrierAtom a ∨ a = .bot) (hb : Mk.isCarrierAtom b ∨ b = .bot) :
    Mk.meet a b = .neut ↔ a = .neut ∧ b = .neut := by
  constructor
  · intro h; rcases ha with ha | rfl
    · rcases hb with hb | rfl
      · by_cases he : a = b
        · rw [he, Mk.meet_self] at h; exact ⟨he.trans h, h⟩
        · rw [Mk.meet_ne_atoms a b ha hb he] at h; cases h
      · rw [Mk.meet_bot_right] at h; cases h
    · rw [Mk.meet_bot_left] at h; cases h
  · intro ⟨h1, h2⟩; rw [h1, h2]; rfl

def lconj {n : Nat} : List (Fin n × Bool) → CloneTerm n → CloneTerm n
  | [], acc => acc
  | (v, f) :: rest, acc => lconj rest (.meet acc (litTerm v f))

theorem lconj_spec {k n : Nat} (x : Word k n) :
    (l : List (Fin n × Bool)) → (acc : CloneTerm n) →
    (Mk.isCarrierAtom (evalTerm (embed x) acc) ∨ evalTerm (embed x) acc = .bot) →
    (Mk.isCarrierAtom (evalTerm (embed x) (lconj l acc)) ∨ evalTerm (embed x) (lconj l acc) = .bot) ∧
    (∀ c, Mk.isCarrierAtom c → (evalTerm (embed x) (lconj l acc) = c ↔
      evalTerm (embed x) acc = c ∧ ∀ p ∈ l, Mk.invPBool p.2 (embed x p.1) = c))
  | [], acc, ha => ⟨ha, fun _ _ => ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun ⟨h, _⟩ => h⟩⟩
  | (v, f) :: rest, acc, ha => by
      have hv : Mk.isCarrierAtom (Mk.invPBool f (embed x v)) := by
        rw [embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
      have hm := meet_atom_or_bot ha (Or.inl hv)
      obtain ⟨ih1, ih2⟩ := lconj_spec x rest (.meet acc (litTerm v f)) (by simpa [evalTerm, evalTerm_litTerm] using hm)
      refine ⟨ih1, fun c hc => ?_⟩
      rw [lconj, ih2 c hc, evalTerm, evalTerm_litTerm]
      constructor
      · intro ⟨he, hall⟩
        have hab : evalTerm (embed x) acc = c ∧ Mk.invPBool f (embed x v) = c := by
          cases c with
          | bot | top => cases hc
          | neut => exact (meet_eq_neut_iff ha (Or.inl hv)).mp he
          | atom o s => exact meet_pair_eq_atom ha (Or.inl hv) he
        exact ⟨hab.1, fun p hp => by cases hp with | head => exact hab.2 | tail _ hm' => exact hall p hm'⟩
      · intro ⟨ha', hall⟩
        exact ⟨by rw [ha', hall (v, f) (List.Mem.head _), Mk.meet_self], fun p hp => hall p (List.Mem.tail _ hp)⟩

theorem lconj_leafCount {n : Nat} :
    (l : List (Fin n × Bool)) → (acc : CloneTerm n) →
    leafCount (lconj l acc) = leafCount acc + l.length
  | [], acc => by simp [lconj]
  | (v, f) :: rest, acc => by
      rw [lconj, lconj_leafCount rest, leafCount, leafCount_litTerm, List.length_cons]; omega

theorem lconj_bconj {n : Nat} (inB : Fin n → Bool) :
    (l : List (Fin n × Bool)) → (acc : CloneTerm n) →
    BConj inB acc → (∀ p ∈ l, inB p.1 = true) → BConj inB (lconj l acc)
  | [], _, hacc, _ => hacc
  | (v, f) :: rest, acc, hacc, hall =>
      lconj_bconj inB rest (.meet acc (litTerm v f))
        (.meet hacc (.lit v f (hall (v, f) (List.Mem.head _))))
        (fun p hp => hall p (List.Mem.tail _ hp))

/-- Generic admissibility proof for any `q`-tuple built from `lconj` of `B`-literals. -/
private theorem admissibleE_of_litLists {n q : Nat} (inB : Fin n → Bool) (hq : 3 ≤ q)
    (specs : Fin q → (Fin n × Bool) × List (Fin n × Bool))
    (hinB : ∀ r, inB (specs r).1.1 = true ∧ ∀ p ∈ (specs r).2, inB p.1 = true)
    (hconflict : ∀ (r1 r2 : Fin q), r1 ≠ r2 →
      (∃ v, ((v, false) = (specs r1).1 ∨ (v, false) ∈ (specs r1).2) ∧
            ((v, true) = (specs r1).1 ∨ (v, true) ∈ (specs r1).2)) ∨
      (∃ v, ((v, false) = (specs r1).1 ∨ (v, false) ∈ (specs r1).2) ∧
            ((v, true) = (specs r2).1 ∨ (v, true) ∈ (specs r2).2) ∧
            ∃ w, ((w, false) = (specs r1).1 ∨ (w, false) ∈ (specs r1).2) ∧
                 ((w, false) = (specs r2).1 ∨ (w, false) ∈ (specs r2).2)) ∨
      (∃ v, ((v, true) = (specs r1).1 ∨ (v, true) ∈ (specs r1).2) ∧
            ((v, false) = (specs r2).1 ∨ (v, false) ∈ (specs r2).2) ∧
            ∃ w, ((w, false) = (specs r1).1 ∨ (w, false) ∈ (specs r1).2) ∧
                 ((w, false) = (specs r2).1 ∨ (w, false) ∈ (specs r2).2)) ∨
      (∃ v, ((v, false) = (specs r1).1 ∨ (v, false) ∈ (specs r1).2) ∧
            ((v, false) = (specs r2).1 ∨ (v, false) ∈ (specs r2).2) ∧
            (∃ w, ((w, false) = (specs r2).1 ∨ (w, false) ∈ (specs r2).2) ∧
                  ((w, true) = (specs r2).1 ∨ (w, true) ∈ (specs r2).2))))
    (hcover : ∀ v : Fin n, inB v = true →
      ∃ r1 r2 : Fin q, r1 ≠ r2 ∧
        (∃ f1, (v, f1) = (specs r1).1 ∨ (v, f1) ∈ (specs r1).2) ∧
        (∃ f2, (v, f2) = (specs r2).1 ∨ (v, f2) ∈ (specs r2).2)) :
    let E : Fin q → CloneTerm n := fun r => lconj (specs r).2 (litTerm (specs r).1.1 (specs r).1.2)
    AdmissibleE inB q E ∧
    sumNat (fun r => leafCount (E r)) (List.finRange q) = sumNat (fun r => 1 + (specs r).2.length) (List.finRange q) := by
  intro E
  have hmem_eval : ∀ (k : Nat) (x : Word k n) (r : Fin q),
      (Mk.isCarrierAtom (evalTerm (embed x) (E r)) ∨ evalTerm (embed x) (E r) = .bot) ∧
      (∀ c, Mk.isCarrierAtom c → (evalTerm (embed x) (E r) = c ↔
        ∀ p, (p = (specs r).1 ∨ p ∈ (specs r).2) → Mk.invPBool p.2 (embed x p.1) = c)) := by
    intro k x r
    have hhd : Mk.isCarrierAtom (evalTerm (embed x) (litTerm (specs r).1.1 (specs r).1.2)) := by
      rw [evalTerm_litTerm, embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
    obtain ⟨h1, h2⟩ := lconj_spec x (specs r).2 (litTerm (specs r).1.1 (specs r).1.2) (Or.inl hhd)
    refine ⟨h1, fun c hc => ?_⟩
    rw [show E r = _ from rfl, h2 c hc, evalTerm_litTerm]
    exact ⟨fun ⟨a, b⟩ p hp => by rcases hp with rfl | hm; exact a; exact b p hm,
           fun h => ⟨h _ (Or.inl rfl), fun p hp => h p (Or.inr hp)⟩⟩
  have hleaf : sumNat (fun r => leafCount (E r)) (List.finRange q) =
      sumNat (fun r => 1 + (specs r).2.length) (List.finRange q) := by
    apply sumNat_congr; intro r _; simp [E, lconj_leafCount, leafCount_litTerm]
  refine ⟨⟨⟨hq, ?_, ?_⟩, fun r => lconj_bconj inB (specs r).2 (litTerm (specs r).1.1 (specs r).1.2)
    (.lit _ _ (hinB r).1) (hinB r).2⟩, hleaf⟩
  · intro k x hB r
    rw [(hmem_eval k x r).2 .neut trivial]
    intro p hp
    have hpB : inB p.1 = true := by rcases hp with rfl | hm; exact (hinB r).1; exact (hinB r).2 p hm
    simp [embed, hB p.1 hpB, embedAtom, Mk.invPBool_neut]
  · intro k x ⟨v, hvB, hxv⟩
    have hno_both : ∀ (r1 r2 : Fin q), r1 ≠ r2 →
        Mk.isNonFixed (evalTerm (embed x) (E r1)) →
        Mk.isCarrierAtom (evalTerm (embed x) (E r2)) → False := by
      intro r1 r2 hne h1 h2
      have ha1 := Mk.isCarrierAtom_of_nonFixed h1
      have a1 := (hmem_eval k x r1).2 _ ha1 |>.mp rfl
      have a2 := (hmem_eval k x r2).2 _ h2 |>.mp rfl
      have hself_contra : ∀ r : Fin q, Mk.isNonFixed (evalTerm (embed x) (E r)) →
          ∀ u, ((u, false) = (specs r).1 ∨ (u, false) ∈ (specs r).2) →
               ((u, true) = (specs r).1 ∨ (u, true) ∈ (specs r).2) → False := by
        intro r hnf u hf ht
        have ar := (hmem_eval k x r).2 _ (Mk.isCarrierAtom_of_nonFixed hnf) |>.mp rfl
        have e1 := ar (u, false) hf; have e2 := ar (u, true) ht
        simp [Mk.invPBool] at e1 e2; rw [e1] at e2
        exact Mk.invP_ne_self_of_nonFixed _ hnf e2
      have hself_neut : ∀ r : Fin q, Mk.isCarrierAtom (evalTerm (embed x) (E r)) →
          ∀ u, ((u, false) = (specs r).1 ∨ (u, false) ∈ (specs r).2) →
               ((u, true) = (specs r).1 ∨ (u, true) ∈ (specs r).2) →
               evalTerm (embed x) (E r) = .neut := by
        intro r ha u hf ht
        cases he : evalTerm (embed x) (E r) with
        | bot | top => rw [he] at ha; cases ha
        | neut => rfl
        | atom _ _ => exfalso; exact hself_contra r (by rw [he]; trivial) u hf ht
      rcases hconflict r1 r2 hne with ⟨u, hf, ht⟩ | ⟨u, h1f, h2t, w, h1w, h2w⟩ | ⟨u, h1t, h2f, w, h1w, h2w⟩ | ⟨u, h1f, h2f, w, hwf, hwt⟩
      · exact hself_contra r1 h1 u hf ht
      · have e1 := a1 (u, false) h1f; have e2 := a2 (u, true) h2t
        have e3 := a1 (w, false) h1w; have e4 := a2 (w, false) h2w
        simp [Mk.invPBool] at e1 e2 e3 e4; rw [e1] at e2; rw [e3] at e4; rw [← e4] at e2
        exact Mk.invP_ne_self_of_nonFixed _ h1 e2
      · have e1 := a1 (u, true) h1t; have e2 := a2 (u, false) h2f
        have e3 := a1 (w, false) h1w; have e4 := a2 (w, false) h2w
        simp [Mk.invPBool] at e1 e2 e3 e4; rw [e2] at e1; rw [e3] at e4; rw [← e4] at e1
        exact Mk.invP_ne_self_of_nonFixed _ h1 e1
      · have hn2 := hself_neut r2 h2 w hwf hwt
        have e1 := a1 (u, false) h1f; have e2 := a2 (u, false) h2f
        simp [Mk.invPBool] at e1 e2; rw [e1, hn2] at e2; rw [e2] at h1; exact h1
    by_cases hnf : (List.finRange q).any (fun r => (evalTerm (embed x) (E r)).isNonFixedBool) = true
    · left; obtain ⟨r0, _, hr0⟩ := List.any_eq_true.mp hnf
      have hr0' := (Mk.isNonFixed_iff_bool _).mpr hr0
      refine ⟨r0, hr0', fun s hs => ?_⟩
      rcases (hmem_eval k x s).1 with ha | hb
      · exact absurd ha (fun ha' => hno_both r0 s hs.symm hr0' ha')
      · exact hb
    · right
      have hnb : ∀ r : Fin q, evalTerm (embed x) (E r) = .neut ∨ evalTerm (embed x) (E r) = .bot := by
        intro r
        have hf := List.any_eq_false.mp (Bool.eq_false_iff.mpr hnf) r (List.mem_finRange r)
        rcases (hmem_eval k x r).1 with ha | hb
        · cases he : evalTerm (embed x) (E r) with
          | bot => exact Or.inr rfl
          | top => rw [he] at ha; cases ha
          | neut => exact Or.inl rfl
          | atom _ _ => rw [he] at hf; exact absurd rfl hf
        · exact Or.inr hb
      refine ⟨hnb, ?_⟩
      obtain ⟨r1, r2, hne, ⟨f1, hm1⟩, ⟨f2, hm2⟩⟩ := hcover v hvB
      have hbot_of : ∀ (r : Fin q) (f : Bool), ((v, f) = (specs r).1 ∨ (v, f) ∈ (specs r).2) →
          evalTerm (embed x) (E r) = .bot := by
        intro r f hm
        rcases hnb r with hn | hb
        · exfalso
          have e := ((hmem_eval k x r).2 .neut trivial |>.mp hn) (v, f) hm
          simp only [embed] at e; rw [← embedAtom_invPBool] at e
          cases hx : x v with
          | none => exact hxv hx
          | some ob => cases f <;> simp [hx, invPRAtomBool, invPRAtom, embedAtom] at e
        · exact hb
      have hb1 := hbot_of r1 f1 hm1; have hb2 := hbot_of r2 f2 hm2
      have hle := countP_le_of_imp (fun r : Fin q => decide (r = r1) || decide (r = r2))
        (fun r => decide (evalTerm (embed x) (E r) = .bot)) (List.finRange q)
        (fun r _ hr => by rcases Bool.or_eq_true _ _ |>.mp hr with h | h <;> rw [decide_eq_true_iff.mp h] <;> simp [hb1, hb2])
      have hor := countP_or_add_and (fun r : Fin q => decide (r = r1)) (fun r => decide (r = r2)) (List.finRange q)
      have hand0 : (List.finRange q).countP (fun r => decide (r = r1) && decide (r = r2)) = 0 := by
        rw [countP_eq_zero_iff]; intro r _; by_cases h : r = r1 <;> simp [h, hne]
      rw [countP_eq_beq r1 _ (List.nodup_finRange q), countP_eq_beq r2 _ (List.nodup_finRange q),
          if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)] at hor
      omega

theorem mem_inB_of_neutralList {k n : Nat} (g : Cell k n) (v : Fin n) :
    v ∈ g.neutralList ↔ g.inB v = true := by
  simp [Cell.neutralList, List.mem_finRange]

/-- Explicit 3-admissible family for `h = 2` (`s_E = 6`). -/
theorem exists_admissibleE_h2 {k n : Nat} (g : Cell k n) (hh : g.hLen = 2) :
    ∃ E : Fin 3 → CloneTerm n, AdmissibleE g.inB 3 E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange 3) = 6 := by
  cases h : g.neutralList with
  | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
  | cons v0 r1 => cases r1 with
    | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
    | cons v1 r2 => cases r2 with
      | cons _ _ => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
      | nil =>
          have hmem : ∀ v, g.inB v = true ↔ v = v0 ∨ v = v1 := fun v => by
            rw [← mem_inB_of_neutralList g, h]; simp
          have h0 := (hmem v0).mpr (by simp); have h1 := (hmem v1).mpr (by simp)
          let specs : Fin 3 → (Fin n × Bool) × List (Fin n × Bool)
            | ⟨0, _⟩ => ((v0, false), [(v1, false)])
            | ⟨1, _⟩ => ((v0, false), [(v1, true)])
            | ⟨2, _⟩ => ((v0, false), [(v0, true)])
          have ⟨ha, hl⟩ := admissibleE_of_litLists g.inB (Nat.le_refl 3) specs
            (fin3_all (by simp [specs, h0, h1]) (by simp [specs, h0, h1]) (by simp [specs, h0, h1]))
            (fun r1 r2 hne => by
              revert hne; rcases r1 with ⟨a, ha⟩; rcases r2 with ⟨b, hb⟩
              match a, b with
              | 0, 0 | 1, 1 | 2, 2 => intro hne; exact absurd rfl hne
              | 0, 1 => intro _; exact Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩)
              | 0, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v0, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
              | 1, 0 => intro _; exact Or.inr (Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
              | 1, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v0, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
              | 2, 0 => intro _; exact Or.inl ⟨v0, by simp [specs], by simp [specs]⟩
              | 2, 1 => intro _; exact Or.inl ⟨v0, by simp [specs], by simp [specs]⟩)
            (fun v hv => by
              rcases (hmem v).mp hv with rfl | rfl
              · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
              · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨true, by simp [specs]⟩⟩)
          exact ⟨_, ha, by simpa [specs, List.finRange, sumNat] using hl⟩

/-- Explicit 3-admissible family for `h = 3` (`s_E = 8`). -/
theorem exists_admissibleE_h3 {k n : Nat} (g : Cell k n) (hh : g.hLen = 3) :
    ∃ E : Fin 3 → CloneTerm n, AdmissibleE g.inB 3 E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange 3) = 8 := by
  cases h : g.neutralList with
  | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
  | cons v0 r1 => cases r1 with
    | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
    | cons v1 r2 => cases r2 with
      | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
      | cons v2 r3 => cases r3 with
        | cons _ _ => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
        | nil =>
            have hmem : ∀ v, g.inB v = true ↔ v = v0 ∨ v = v1 ∨ v = v2 := fun v => by
              rw [← mem_inB_of_neutralList g, h]; simp
            have h0 := (hmem v0).mpr (by simp); have h1 := (hmem v1).mpr (by simp); have h2 := (hmem v2).mpr (by simp)
            let specs : Fin 3 → (Fin n × Bool) × List (Fin n × Bool)
              | ⟨0, _⟩ => ((v0, false), [(v1, false)])
              | ⟨1, _⟩ => ((v0, false), [(v1, true), (v2, false)])
              | ⟨2, _⟩ => ((v0, false), [(v0, true), (v2, false)])
            have ⟨ha, hl⟩ := admissibleE_of_litLists g.inB (Nat.le_refl 3) specs
              (fin3_all (by simp [specs, h0, h1, h2]) (by simp [specs, h0, h1, h2]) (by simp [specs, h0, h1, h2]))
              (fun r1 r2 hne => by
                revert hne; rcases r1 with ⟨a, ha⟩; rcases r2 with ⟨b, hb⟩
                match a, b with
                | 0, 0 | 1, 1 | 2, 2 => intro hne; exact absurd rfl hne
                | 0, 1 => intro _; exact Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩)
                | 0, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v0, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
                | 1, 0 => intro _; exact Or.inr (Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
                | 1, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v0, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
                | 2, 0 => intro _; exact Or.inl ⟨v0, by simp [specs], by simp [specs]⟩
                | 2, 1 => intro _; exact Or.inl ⟨v0, by simp [specs], by simp [specs]⟩)
              (fun v hv => by
                rcases (hmem v).mp hv with rfl | rfl | rfl
                · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
                · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨true, by simp [specs]⟩⟩
                · exact ⟨1, 2, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩)
            exact ⟨_, ha, by simpa [specs, List.finRange, sumNat] using hl⟩

/-- Explicit 3-admissible family for `h = 4` (`s_E = 9`). -/
theorem exists_admissibleE_h4 {k n : Nat} (g : Cell k n) (hh : g.hLen = 4) :
    ∃ E : Fin 3 → CloneTerm n, AdmissibleE g.inB 3 E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange 3) = 9 := by
  cases h : g.neutralList with
  | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
  | cons v0 r1 => cases r1 with
    | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
    | cons v1 r2 => cases r2 with
      | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
      | cons v2 r3 => cases r3 with
        | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
        | cons v3 r4 => cases r4 with
          | cons _ _ => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
          | nil =>
              have hmem : ∀ v, g.inB v = true ↔ v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 := fun v => by
                rw [← mem_inB_of_neutralList g, h]; simp
              have h0 := (hmem v0).mpr (by simp); have h1 := (hmem v1).mpr (by simp)
              have h2 := (hmem v2).mpr (by simp); have h3 := (hmem v3).mpr (by simp)
              let specs : Fin 3 → (Fin n × Bool) × List (Fin n × Bool)
                | ⟨0, _⟩ => ((v0, false), [(v1, false), (v2, false)])
                | ⟨1, _⟩ => ((v0, false), [(v1, true), (v3, false)])
                | ⟨2, _⟩ => ((v2, false), [(v2, true), (v3, false)])
              have ⟨ha, hl⟩ := admissibleE_of_litLists g.inB (Nat.le_refl 3) specs
                (fin3_all (by simp [specs, h0, h1, h2, h3]) (by simp [specs, h0, h1, h2, h3]) (by simp [specs, h0, h1, h2, h3]))
                (fun r1 r2 hne => by
                  revert hne; rcases r1 with ⟨a, ha⟩; rcases r2 with ⟨b, hb⟩
                  match a, b with
                  | 0, 0 | 1, 1 | 2, 2 => intro hne; exact absurd rfl hne
                  | 0, 1 => intro _; exact Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩)
                  | 0, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v2, by simp [specs], by simp [specs], v2, by simp [specs], by simp [specs]⟩))
                  | 1, 0 => intro _; exact Or.inr (Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
                  | 1, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v3, by simp [specs], by simp [specs], v2, by simp [specs], by simp [specs]⟩))
                  | 2, 0 => intro _; exact Or.inl ⟨v2, by simp [specs], by simp [specs]⟩
                  | 2, 1 => intro _; exact Or.inl ⟨v2, by simp [specs], by simp [specs]⟩)
                (fun v hv => by
                  rcases (hmem v).mp hv with rfl | rfl | rfl | rfl
                  · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
                  · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨true, by simp [specs]⟩⟩
                  · exact ⟨0, 2, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
                  · exact ⟨1, 2, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩)
              exact ⟨_, ha, by simpa [specs, List.finRange, sumNat] using hl⟩

/-- Explicit 3-admissible family for `h = 5` (`s_E = 11`). -/
theorem exists_admissibleE_h5 {k n : Nat} (g : Cell k n) (hh : g.hLen = 5) :
    ∃ E : Fin 3 → CloneTerm n, AdmissibleE g.inB 3 E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange 3) = 11 := by
  cases h : g.neutralList with
  | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
  | cons v0 r1 => cases r1 with
    | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
    | cons v1 r2 => cases r2 with
      | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
      | cons v2 r3 => cases r3 with
        | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
        | cons v3 r4 => cases r4 with
          | nil => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
          | cons v4 r5 => cases r5 with
            | cons _ _ => unfold Cell.hLen at hh; rw [h] at hh; simp at hh
            | nil =>
                have hmem : ∀ v, g.inB v = true ↔ v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3 ∨ v = v4 := fun v => by
                  rw [← mem_inB_of_neutralList g, h]; simp
                have h0 := (hmem v0).mpr (by simp); have h1 := (hmem v1).mpr (by simp)
                have h2 := (hmem v2).mpr (by simp); have h3 := (hmem v3).mpr (by simp)
                have h4 := (hmem v4).mpr (by simp)
                let specs : Fin 3 → (Fin n × Bool) × List (Fin n × Bool)
                  | ⟨0, _⟩ => ((v0, false), [(v1, false), (v2, false), (v3, false)])
                  | ⟨1, _⟩ => ((v0, false), [(v1, true), (v4, false)])
                  | ⟨2, _⟩ => ((v2, false), [(v2, true), (v3, false), (v4, false)])
                have ⟨ha, hl⟩ := admissibleE_of_litLists g.inB (Nat.le_refl 3) specs
                  (fin3_all (by simp [specs, h0, h1, h2, h3, h4]) (by simp [specs, h0, h1, h2, h3, h4]) (by simp [specs, h0, h1, h2, h3, h4]))
                  (fun r1 r2 hne => by
                    revert hne; rcases r1 with ⟨a, ha⟩; rcases r2 with ⟨b, hb⟩
                    match a, b with
                    | 0, 0 | 1, 1 | 2, 2 => intro hne; exact absurd rfl hne
                    | 0, 1 => intro _; exact Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩)
                    | 0, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v2, by simp [specs], by simp [specs], v2, by simp [specs], by simp [specs]⟩))
                    | 1, 0 => intro _; exact Or.inr (Or.inr (Or.inl ⟨v1, by simp [specs], by simp [specs], v0, by simp [specs], by simp [specs]⟩))
                    | 1, 2 => intro _; exact Or.inr (Or.inr (Or.inr ⟨v4, by simp [specs], by simp [specs], v2, by simp [specs], by simp [specs]⟩))
                    | 2, 0 => intro _; exact Or.inl ⟨v2, by simp [specs], by simp [specs]⟩
                    | 2, 1 => intro _; exact Or.inl ⟨v2, by simp [specs], by simp [specs]⟩)
                  (fun v hv => by
                    rcases (hmem v).mp hv with rfl | rfl | rfl | rfl | rfl
                    · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
                    · exact ⟨0, 1, by decide, ⟨false, by simp [specs]⟩, ⟨true, by simp [specs]⟩⟩
                    · exact ⟨0, 2, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
                    · exact ⟨0, 2, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩
                    · exact ⟨1, 2, by decide, ⟨false, by simp [specs]⟩, ⟨false, by simp [specs]⟩⟩)
                exact ⟨_, ha, by simpa [specs, List.finRange, sumNat] using hl⟩

/-- General `q`-admissible family for any `q ≥ 3` and `h ≥ q * (q - 1)` (`s_E = 2h`). -/
theorem exists_admissibleE_general {k n q : Nat} (g : Cell k n)
    (hq : 3 ≤ q) (hh : q * (q - 1) ≤ g.hLen) :
    ∃ E : Fin q → CloneTerm n, AdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = 2 * g.hLen := by
  let pairs := allPairs (List.finRange q)
  have hp_len : 2 * pairs.length = q * (q - 1) := by
    simp only [pairs, allPairs_length, List.length_finRange]; exact choose_two_mul_two q
  have hp_pos : 0 < pairs.length := by
    have : 6 ≤ q * (q - 1) := Nat.mul_le_mul hq (show 2 ≤ q - 1 by omega); omega
  let h := g.neutralList.length
  have hh' : 2 * pairs.length ≤ h := by dsimp [h]; unfold Cell.hLen at hh; omega
  let pairIdx (t : Fin h) : Fin pairs.length :=
    if hlt : t.val < 2 * pairs.length then
      ⟨t.val / 2, nat_div_lt_of_lt_mul (by omega) hlt⟩
    else ⟨0, hp_pos⟩
  let isDist (t : Fin h) : Bool := decide (t.val < 2 * pairs.length ∧ t.val % 2 = 0)
  let rawList (r : Fin q) : List (Fin n × Bool) :=
    (List.finRange h).flatMap fun t =>
      let pr := pairs[(pairIdx t).val]'(pairIdx t).isLt
      let v := g.neutralList[t.val]'t.isLt
      if pr.1 = r then [(v, false)]
      else if pr.2 = r then [(v, isDist t)]
      else []
  have hmem_raw : ∀ (r : Fin q) (t : Fin h),
      let pr := pairs[(pairIdx t).val]'(pairIdx t).isLt
      let v := g.neutralList[t.val]'t.isLt
      (pr.1 = r → (v, false) ∈ rawList r) ∧
      (pr.2 = r → (v, isDist t) ∈ rawList r) := by
    intro r t; dsimp only
    have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise q) (List.getElem_mem (pairIdx t).isLt)
    have hne : pairs[(pairIdx t).val].1 ≠ pairs[(pairIdx t).val].2 := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e)
    constructor
    · intro h1; exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, by simp [h1]⟩
    · intro h2
      have hne' : pairs[(pairIdx t).val].1 ≠ r := fun h1 => hne (h1.trans h2.symm)
      exact List.mem_flatMap.mpr ⟨t, List.mem_finRange t, by simp [h2, hne']⟩
  have hraw_ne : ∀ r : Fin q, rawList r ≠ [] := by
    intro r
    let s : Fin q := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hrs : r ≠ s := fun e => by have := congrArg Fin.val e; dsimp [s] at this; by_cases h0 : r.val = 0 <;> simp [h0] at this <;> omega
    have hpm : ordPair r s ∈ pairs := ordPair_mem_allPairs hrs
    obtain ⟨⟨p, hp⟩, hpe⟩ := mem_exists_fin_getElem pairs hpm
    let t0 : Fin h := ⟨2 * p, by omega⟩
    have hpi : pairIdx t0 = ⟨p, hp⟩ := Fin.ext (by simp [pairIdx, t0, show 2 * p < 2 * pairs.length by omega])
    have hpr : pairs[(pairIdx t0).val] = ordPair r s := by simp [hpi, hpe]
    intro hemp
    by_cases hlt : r.val < s.val
    · have h1 : (pairs[(pairIdx t0).val]).1 = r := by rw [hpr]; simp [ordPair, hlt]
      have hm := (hmem_raw r t0).1 h1; rw [hemp] at hm; cases hm
    · have h2 : (pairs[(pairIdx t0).val]).2 = r := by rw [hpr]; simp [ordPair, hlt]
      have hm := (hmem_raw r t0).2 h2; rw [hemp] at hm; cases hm
  let splitNe : (l : List (Fin n × Bool)) → l ≠ [] → (Fin n × Bool) × List (Fin n × Bool)
    | a :: as, _ => (a, as)
  let specs : Fin q → (Fin n × Bool) × List (Fin n × Bool) := fun r => splitNe (rawList r) (hraw_ne r)
  have hspec_mem : ∀ r p, (p = (specs r).1 ∨ p ∈ (specs r).2) ↔ p ∈ rawList r := by
    intro r p
    have haux : ∀ (l : List (Fin n × Bool)) (hl : l ≠ []),
        (p = (splitNe l hl).1 ∨ p ∈ (splitNe l hl).2) ↔ p ∈ l := by
      intro l hl; cases l with
      | nil => exact absurd rfl hl
      | cons a as => simp [splitNe, List.mem_cons]
    exact haux (rawList r) (hraw_ne r)
  have hspec_len : ∀ r, 1 + (specs r).2.length = (rawList r).length := by
    intro r
    have haux : ∀ (l : List (Fin n × Bool)) (hl : l ≠ []),
        1 + (splitNe l hl).2.length = l.length := by
      intro l hl; cases l with
      | nil => exact absurd rfl hl
      | cons a as => simp [splitNe, List.length_cons]; omega
    exact haux (rawList r) (hraw_ne r)
  have ⟨ha, hl⟩ := admissibleE_of_litLists g.inB hq specs
    (fun r => by
      have hall : ∀ p ∈ rawList r, g.inB p.1 = true := by
        intro p hp; rcases List.mem_flatMap.mp hp with ⟨t, _, htp⟩
        have hv : g.inB (g.neutralList[t.val]'t.isLt) = true :=
          (mem_inB_of_neutralList g _).mp (List.getElem_mem t.isLt)
        dsimp only at htp
        split at htp
        · simp at htp; rw [htp]; exact hv
        · split at htp
          · simp at htp; rw [htp]; exact hv
          · cases htp
      exact ⟨hall _ ((hspec_mem r _).mp (Or.inl rfl)), fun p hp => hall p ((hspec_mem r p).mp (Or.inr hp))⟩)
    (fun r1 r2 hne => by
      have hv : r1.val ≠ r2.val := fun e => hne (Fin.ext e)
      by_cases hlt : r1.val < r2.val
      · obtain ⟨⟨p, hp⟩, hpe⟩ := mem_exists_fin_getElem pairs
          (mem_allPairs_of_lt _ (finRange_pairwise q) (List.mem_finRange r1) (List.mem_finRange r2) hlt)
        let t0 : Fin h := ⟨2 * p, by omega⟩
        let t1 : Fin h := ⟨2 * p + 1, by omega⟩
        have hpi0 : pairIdx t0 = ⟨p, hp⟩ := Fin.ext (by simp [pairIdx, t0, show 2 * p < 2 * pairs.length by omega])
        have hpi1 : pairIdx t1 = ⟨p, hp⟩ := Fin.ext (by simp [pairIdx, t1, show 2 * p + 1 < 2 * pairs.length by omega]; omega)
        have hd0 : isDist t0 = true := by simp [isDist, t0, show 2 * p < 2 * pairs.length by omega]
        have hd1 : isDist t1 = false := by simp [isDist, t1, show 2 * p + 1 < 2 * pairs.length by omega]
        right; left
        refine ⟨g.neutralList[t0.val]'t0.isLt, (hspec_mem _ _).mpr ((hmem_raw r1 t0).1 (by simp [hpi0, hpe])),
          (hspec_mem _ _).mpr (by rw [← hd0]; exact (hmem_raw r2 t0).2 (by simp [hpi0, hpe])),
          g.neutralList[t1.val]'t1.isLt, (hspec_mem _ _).mpr ((hmem_raw r1 t1).1 (by simp [hpi1, hpe])),
          (hspec_mem _ _).mpr (by rw [← hd1]; exact (hmem_raw r2 t1).2 (by simp [hpi1, hpe]))⟩
      · have hgt : r2.val < r1.val := by omega
        obtain ⟨⟨p, hp⟩, hpe⟩ := mem_exists_fin_getElem pairs
          (mem_allPairs_of_lt _ (finRange_pairwise q) (List.mem_finRange r2) (List.mem_finRange r1) hgt)
        let t0 : Fin h := ⟨2 * p, by omega⟩
        let t1 : Fin h := ⟨2 * p + 1, by omega⟩
        have hpi0 : pairIdx t0 = ⟨p, hp⟩ := Fin.ext (by simp [pairIdx, t0, show 2 * p < 2 * pairs.length by omega])
        have hpi1 : pairIdx t1 = ⟨p, hp⟩ := Fin.ext (by simp [pairIdx, t1, show 2 * p + 1 < 2 * pairs.length by omega]; omega)
        have hd0 : isDist t0 = true := by simp [isDist, t0, show 2 * p < 2 * pairs.length by omega]
        have hd1 : isDist t1 = false := by simp [isDist, t1, show 2 * p + 1 < 2 * pairs.length by omega]
        right; right; left
        refine ⟨g.neutralList[t0.val]'t0.isLt, (hspec_mem _ _).mpr (by rw [← hd0]; exact (hmem_raw r1 t0).2 (by simp [hpi0, hpe])),
          (hspec_mem _ _).mpr ((hmem_raw r2 t0).1 (by simp [hpi0, hpe])),
          g.neutralList[t1.val]'t1.isLt, (hspec_mem _ _).mpr (by rw [← hd1]; exact (hmem_raw r1 t1).2 (by simp [hpi1, hpe])),
          (hspec_mem _ _).mpr ((hmem_raw r2 t1).1 (by simp [hpi1, hpe]))⟩)
    (fun v hvB => by
      obtain ⟨t, ht⟩ := mem_exists_fin_getElem g.neutralList ((mem_inB_of_neutralList g v).mpr hvB)
      let pr := pairs[(pairIdx t).val]'(pairIdx t).isLt
      have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise q) (List.getElem_mem (pairIdx t).isLt)
      exact ⟨pr.1, pr.2, fun e => Nat.ne_of_lt hlt (congrArg Fin.val e),
        ⟨false, (hspec_mem _ _).mpr (ht ▸ (hmem_raw pr.1 t).1 rfl)⟩,
        ⟨isDist t, (hspec_mem _ _).mpr (ht ▸ (hmem_raw pr.2 t).2 rfl)⟩⟩)
  refine ⟨_, ha, ?_⟩
  rw [hl, sumNat_congr _ (fun r => (rawList r).length) _ (fun r _ => hspec_len r)]
  have hflat_len : ∀ r : Fin q, (rawList r).length =
      sumNat (fun t : Fin h =>
        let pr := pairs[(pairIdx t).val]'(pairIdx t).isLt
        if pr.1 = r then 1 else if pr.2 = r then 1 else 0) (List.finRange h) := by
    intro r
    have hgen : ∀ (f : Fin h → List (Fin n × Bool)) (l : List (Fin h)),
        (l.flatMap f).length = sumNat (fun t => (f t).length) l := by
      intro f l; induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.length_append, sumNat, ih]
    rw [hgen]; apply sumNat_congr; intro t _; dsimp only
    split
    · rfl
    · split <;> rfl
  rw [sumNat_congr _ _ _ (fun r _ => hflat_len r), sumNat_swap]
  have htwo : ∀ t : Fin h,
      sumNat (fun r : Fin q =>
        let pr := pairs[(pairIdx t).val]'(pairIdx t).isLt
        if pr.1 = r then 1 else if pr.2 = r then 1 else 0) (List.finRange q) = 2 := by
    intro t
    let pr := pairs[(pairIdx t).val]'(pairIdx t).isLt
    have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise q) (List.getElem_mem (pairIdx t).isLt)
    have hne : pr.1 ≠ pr.2 := fun e => Nat.ne_of_lt hlt (congrArg Fin.val e)
    have hsplit : sumNat (fun r : Fin q => if pr.1 = r then 1 else if pr.2 = r then 1 else 0) (List.finRange q) =
        sumNat (fun r : Fin q => if r = pr.1 then 1 else 0) (List.finRange q) +
        sumNat (fun r : Fin q => if r = pr.2 then 1 else 0) (List.finRange q) := by
      rw [← sumNat_add]; apply sumNat_congr; intro r _
      by_cases h1 : r = pr.1
      · subst h1; simp [hne]
      · by_cases h2 : r = pr.2
        · subst h2; simp [h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [hsplit, sumNat_ite_eq pr.1 1 _ (List.nodup_finRange q),
        sumNat_ite_eq pr.2 1 _ (List.nodup_finRange q),
        if_pos (List.mem_finRange pr.1), if_pos (List.mem_finRange pr.2)]
  rw [sumNat_congr _ (fun _ => 2) _ (fun t _ => htwo t), sumNat_const, List.length_finRange]; rfl

end OddFlatGuardComplexity
