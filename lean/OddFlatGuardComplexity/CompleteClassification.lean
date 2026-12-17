/-
  OddFlatGuardComplexity.CompleteClassification — Complete exact raw-leaf
  classification of exact guards on odd flat carriers `(M_k, ∧, ∨, P)`:
  - `eta`, `exactMinLeaves`
  - Theorem B (`b = 2, h ≥ 6`: `L_min = 2n + 11` via `gammaTwoBlockLargeH`)
  - Lemmas C1–C5 (`prune`, `neutRows`, `eCoreVal`, `defective_row_inequality`,
    `PinUF`, `row_deletion_and_budget`, `improved_neutral_budget`, plus `b = 3, h = 3`
    lower bound `2n + 29` and unified `q = 2` / `q = 3` row obstructions)
  - Theorem D (`WeakSelectorBehaviour`, `WeakAdmissibleE`, unified `gammaUnivEmb`
    for all `b ≥ 3, 3 ≤ q ≤ b`, and corollary `kq_weak_admissible`)
  - Theorem E (optimal weak families `E1–E5` and matching lower bound `sWeak`)
  - Theorem A (`theorem_A_complete_classification`, `theorem_A_full_saving_threshold`)
  - Theorem F (`sStrictFormula`, exact lower bound & attainment, `theorem_F_strict_threshold`)
  - Theorem G (`theorem_G_rank_independence`, `theorem_G_individual_guard_not_automatic`,
    `theorem_G_no_lattice_retraction`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.MainTheorems

namespace OddFlatGuardComplexity

/-! ### 1. Complete Raw-Leaf Formula `eta` and `exactMinLeaves` -/

/-- Exact saving `η(b, h)` relative to `L_*(b, n) = 4b^2 + 2(n - b)` for `b ≥ 3`. -/
def eta (b h : Nat) : Nat :=
  if h = 0 then 0
  else if h < b then h - 1
  else if h ≤ b + 1 then h - 2
  else if b = 3 ∧ h = 5 then 2
  else b

/-- Exact minimum raw-leaf count `L_min(k, g)` for every admissible cell `g`. -/
def exactMinLeaves {k n : Nat} (g : Cell k n) : Nat :=
  if g.blocks = 1 then
    if g.hLen = 0 then 2 * n
    else if g.blockSize ⟨0, g.hblocks_pos⟩ = 1 then 2 * n + 2
    else 2 * n + 4
  else if g.blocks = 2 then
    if g.hLen ≤ 5 then 2 * n + 12 else 2 * n + 11
  else
    4 * g.blocks * g.blocks + 2 * (n - g.blocks) - eta g.blocks g.hLen

/-! ### 2. Small Lattice & List Helpers -/

/-- Lattice partial order on `M_k`. -/
def mkLe {k : Nat} (a b : Mk k) : Prop :=
  a = .bot ∨ b = .top ∨ a = b

theorem mkLe_refl {k : Nat} (a : Mk k) : mkLe a a := Or.inr (Or.inr rfl)

theorem mkLe_meet_mono {k : Nat} {a1 b1 a2 b2 : Mk k}
    (h1 : mkLe a1 b1) (h2 : mkLe a2 b2) : mkLe (Mk.meet a1 a2) (Mk.meet b1 b2) := by
  have hle_right : ∀ u v : Mk k, mkLe (Mk.meet u v) v := fun u v => by
    cases u <;> cases v <;> simp [Mk.meet, mkLe]
    rename_i o1 s1 o2 s2; by_cases h1 : o1 = o2 <;> by_cases h2 : s1 = s2 <;> simp [h1, h2]
  rcases h1 with rfl | rfl | rfl
  · exact Or.inl (Mk.meet_bot_left _)
  · rcases h2 with rfl | rfl | rfl
    · exact Or.inl (Mk.meet_bot_right _)
    · exact Or.inr (Or.inl (Mk.meet_top_left _))
    · rw [Mk.meet_top_left]; exact hle_right a1 a2
  · rcases h2 with rfl | rfl | rfl
    · exact Or.inl (Mk.meet_bot_right _)
    · rw [Mk.meet_top_right, Mk.meet_comm]; exact hle_right a2 a1
    · exact Or.inr (Or.inr rfl)

theorem mkLe_join_mono {k : Nat} {a1 b1 a2 b2 : Mk k}
    (h1 : mkLe a1 b1) (h2 : mkLe a2 b2) : mkLe (Mk.join a1 a2) (Mk.join b1 b2) := by
  have hle_right : ∀ u v : Mk k, mkLe v (Mk.join u v) := fun u v => by
    cases u <;> cases v <;> simp [Mk.join, mkLe]
    rename_i o1 s1 o2 s2; by_cases h1 : o1 = o2 <;> by_cases h2 : s1 = s2 <;> simp [h1, h2]
  rcases h1 with rfl | rfl | rfl
  · rw [Mk.join_bot_left]
    rcases h2 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Mk.join_top_right _))
    · exact hle_right b1 a2
  · exact Or.inr (Or.inl (Mk.join_top_left _))
  · rcases h2 with rfl | rfl | rfl
    · rw [Mk.join_bot_right, Mk.join_comm]; exact hle_right b2 a1
    · exact Or.inr (Or.inl (Mk.join_top_right _))
    · exact Or.inr (Or.inr rfl)

theorem mkLe_join_left {k : Nat} (a b : Mk k) : mkLe a (Mk.join a b) := by
  have h := mkLe_join_mono (mkLe_refl a) (Or.inl rfl : mkLe (.bot : Mk k) b)
  rwa [Mk.join_bot_right] at h

theorem mkLe_join_right {k : Nat} (a b : Mk k) : mkLe b (Mk.join a b) := by
  rw [Mk.join_comm]; exact mkLe_join_left b a

theorem mkLe_bot_eq {k : Nat} {a : Mk k} (h : mkLe a .bot) : a = .bot := by
  rcases h with rfl | hc | rfl
  · rfl
  · cases hc
  · rfl

theorem mkLe_trans {k : Nat} {a b c : Mk k} (h1 : mkLe a b) (h2 : mkLe b c) : mkLe a c := by
  rcases h1 with rfl | rfl | rfl
  · exact Or.inl rfl
  · rcases h2 with hc | rfl | rfl
    · cases hc
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  · exact h2

private theorem atom_eq_invP_imp_neut {k : Nat} {c : Mk k}
    (hc : Mk.isCarrierAtom c) (h : Mk.invP c = c) : c = .neut := by
  cases c with
  | bot | top => cases hc
  | neut => rfl
  | atom o s =>
      simp only [Mk.invP] at h; injection h with _ hs; cases s <;> cases hs

private theorem xor_cancel_left (a b c : Bool) : xor a b = xor a c → b = c := by
  cases a <;> cases b <;> cases c <;> decide

private def cycPred {b : Nat} (hb : 0 < b) (i : Fin b) : Fin b :=
  ⟨(i.val + (b - 1)) % b, Nat.mod_lt _ hb⟩

private theorem cycShift_cycPred {b : Nat} (hb : 1 ≤ b) (i : Fin b) :
    cycShift hb (cycPred hb i) 1 = i := by
  apply Fin.ext; simp only [cycShift, cycPred]
  have hi := i.isLt
  rw [Nat.mod_add_mod, show i.val + (b - 1) + 1 = i.val + 1 * b by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

private theorem cycPred_cycShift {b : Nat} (hb : 1 ≤ b) (i : Fin b) :
    cycPred hb (cycShift hb i 1) = i := by
  apply Fin.ext; simp only [cycShift, cycPred]
  have hi := i.isLt
  rw [Nat.mod_add_mod, show i.val + 1 + (b - 1) = i.val + 1 * b by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

private theorem cycShift_one_inj {b : Nat} (hb : 1 ≤ b) {i j : Fin b}
    (h : cycShift hb i 1 = cycShift hb j 1) : i = j := by
  have := congrArg (cycPred hb) h
  rwa [cycPred_cycShift, cycPred_cycShift] at this

private theorem cycShift_add {b : Nat} (hb : 1 ≤ b) (i : Fin b) (d1 d2 : Nat) :
    cycShift hb (cycShift hb i d1) d2 = cycShift hb i (d1 + d2) := by
  apply Fin.ext; simp only [cycShift, Nat.mod_add_mod, Nat.add_assoc]

private theorem cycShift_ne_of_lt {b : Nat} (hb : 1 ≤ b) (i : Fin b) {d : Nat}
    (hd1 : 1 ≤ d) (hdb : d < b) : cycShift hb i d ≠ i := by
  intro h; have hv := congrArg Fin.val h; simp only [cycShift] at hv
  have hi := i.isLt
  by_cases hlt : i.val + d < b
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.val + d = (i.val + d - b) + 1 * b by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega

/-! ### 3. Weak Admissibility & Theorem B (`b = 2, h ≥ 6`) -/

/-- Semantic two-bottom selector condition `(P0)` + `(W)`. -/
def WeakSelectorBehaviour {n : Nat} (inB : Fin n → Bool) (q : Nat)
    (E : Fin q → CloneTerm n) : Prop :=
  (∀ (k : Nat) (x : Word k n), (∀ v, inB v = true → x v = none) →
    ∀ r : Fin q, evalTerm (embed x) (E r) = .neut) ∧
  (∀ (k : Nat) (x : Word k n), (∃ v, inB v = true ∧ x v ≠ none) →
    ∃ r1 r2 : Fin q, r1 ≠ r2 ∧
      evalTerm (embed x) (E r1) = .bot ∧ evalTerm (embed x) (E r2) = .bot)

/-- Syntactically weakly admissible `q`-tuple of nonempty `B`-literal conjunctions (`q ≥ 3`). -/
def WeakAdmissibleE {n : Nat} (inB : Fin n → Bool) (q : Nat)
    (E : Fin q → CloneTerm n) : Prop :=
  3 ≤ q ∧ WeakSelectorBehaviour inB q E ∧ ∀ r : Fin q, BConj inB (E r)

private theorem exists_two_of_countP_ge_two {α : Type} (p : α → Bool) :
    (l : List α) → l.Nodup → 2 ≤ l.countP p →
    ∃ a b : α, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ p a = true ∧ p b = true
  | [], _, h => by simp at h
  | a :: as, hnd, h => by
      obtain ⟨hna, hnda⟩ := List.nodup_cons.mp hnd
      cases hpa : p a with
      | false =>
          simp only [List.countP_cons, hpa, Bool.false_eq_true, ite_false] at h
          obtain ⟨x, y, hx, hy, hne, hpx, hpy⟩ := exists_two_of_countP_ge_two p as hnda h
          exact ⟨x, y, List.Mem.tail _ hx, List.Mem.tail _ hy, hne, hpx, hpy⟩
      | true =>
          simp only [List.countP_cons, hpa, ite_true] at h
          obtain ⟨b, hb, hpb⟩ := (countP_pos_iff_exists p as).mp (by omega)
          exact ⟨a, b, List.Mem.head _, List.Mem.tail _ hb,
            fun he => hna (he ▸ hb), hpa, hpb⟩

theorem weakSelector_of_strict {n q : Nat} {inB : Fin n → Bool} {E : Fin q → CloneTerm n}
    (hE : SelectorBehaviour inB q E) : WeakSelectorBehaviour inB q E := by
  obtain ⟨hq, h0, h1⟩ := hE
  refine ⟨h0, fun k x hx => ?_⟩
  rcases h1 k x hx with ⟨r, _, hall⟩ | ⟨_, hcnt⟩
  · let r1 : Fin q := ⟨if r.val = 0 then 1 else 0, by split <;> omega⟩
    let r2 : Fin q := ⟨if r.val = 2 then 1 else if r.val = 0 then 2 else 2, by split <;> (try split) <;> omega⟩
    have hne1 : r1 ≠ r := fun h => by have := congrArg Fin.val h; dsimp [r1] at this; split at this <;> omega
    have hne2 : r2 ≠ r := fun h => by have := congrArg Fin.val h; dsimp [r2] at this; split at this <;> (try split at this) <;> omega
    have hne12 : r1 ≠ r2 := fun h => by
      have := congrArg Fin.val h; dsimp [r1, r2] at this
      split at this <;> split at this <;> (try split at this) <;> omega
    exact ⟨r1, r2, hne12, hall r1 hne1, hall r2 hne2⟩
  · obtain ⟨r1, r2, _, _, hne, hb1, hb2⟩ := exists_two_of_countP_ge_two _ _ (List.nodup_finRange q) hcnt
    exact ⟨r1, r2, hne, decide_eq_true_iff.mp hb1, decide_eq_true_iff.mp hb2⟩

theorem admissibleE_to_weak {n q : Nat} {inB : Fin n → Bool} {E : Fin q → CloneTerm n}
    (hE : AdmissibleE inB q E) : WeakAdmissibleE inB q E :=
  ⟨hE.1.1, weakSelector_of_strict hE.1, hE.2⟩

/-- Opposite-arm two-block guard for `b = 2, h ≥ 6` built from a 3-row weak family `E`. -/
def gammaTwoBlockLargeH {k n : Nat} (g : Cell k n) (hb : g.blocks = 2)
    (E : Fin 3 → CloneTerm n) : CloneTerm n :=
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  let X := blockConj g r0
  let Y := blockConj g r1
  let x := repLit g r0
  let y := repLit g r1
  let FX := CloneTerm.join X (.meet (.invP X) (.join y (E ⟨2, by omega⟩)))
  let FY := CloneTerm.join (.meet Y (.join x (E ⟨0, by omega⟩)))
                           (.meet (.invP Y) (.join x (E ⟨1, by omega⟩)))
  .meet FX (.meet FY (dxTerm x y))

theorem gammaTwoBlockLargeH_leafCount {k n : Nat} (g : Cell k n) (hb : g.blocks = 2)
    (E : Fin 3 → CloneTerm n) :
    leafCount (gammaTwoBlockLargeH g hb E) =
      2 * g.mLen + 11 + sumNat (fun r => leafCount (E r)) (List.finRange 3) := by
  unfold gammaTwoBlockLargeH
  simp only [leafCount, leafCount_blockConj, leafCount_dxTerm, repLit]
  have hsum : g.blockSize ⟨0, by omega⟩ + g.blockSize ⟨1, by omega⟩ = g.mLen := by
    have hs := g.sum_blockSize
    have hfr : List.finRange g.blocks = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
      have : ∀ (m : Nat) (hm : m = 2), List.finRange m = [⟨0, by omega⟩, ⟨1, by omega⟩] := by
        intro m hm; subst hm; rfl
      exact this g.blocks hb
    rw [hfr, sumNat, sumNat, sumNat_nil] at hs; exact hs
  have hs3 : sumNat (fun r => leafCount (E r)) (List.finRange 3) =
      leafCount (E ⟨0, by omega⟩) + leafCount (E ⟨1, by omega⟩) + leafCount (E ⟨2, by omega⟩) := by
    change leafCount (E ⟨0, _⟩) + (leafCount (E ⟨1, _⟩) + (leafCount (E ⟨2, _⟩) + 0)) = _
    omega
  omega

theorem gammaTwoBlockLargeH_exact {k n : Nat} (g : Cell k n) (hb : g.blocks = 2)
    (E : Fin 3 → CloneTerm n) (hE : WeakSelectorBehaviour g.inB 3 E) :
    IsExactGuardFor g (gammaTwoBlockLargeH g hb E) := by
  let r0 : Fin g.blocks := ⟨0, by omega⟩
  let r1 : Fin g.blocks := ⟨1, by omega⟩
  have hr_cases : ∀ r : Fin g.blocks, r = r0 ∨ r = r1 := fun r => by
    have hr := r.isLt; by_cases h0 : r.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by dsimp [r1]; omega))
  have hneut_ge : ∀ a : Mk k, Mk.meet .neut (Mk.join .neut a) = .neut := fun a => by
    cases a with
    | bot => rw [Mk.join_bot_right, Mk.meet_self]
    | top => rw [Mk.join_top_right, Mk.meet_top_right]
    | neut => rw [Mk.join_self, Mk.meet_self]
    | atom o s => rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h), Mk.meet_top_right]
  have hfin3 : ∀ r : Fin 3, r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ ∨ r = ⟨2, by omega⟩ := fun r => by
    have := r.isLt; by_cases h0 : r.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases h1 : r.val = 1
      · exact Or.inr (Or.inl (Fin.ext h1))
      · exact Or.inr (Or.inr (Fin.ext (by dsimp; omega)))
  apply isExactGuardFor_of_cases
  · intro x hsc
    obtain ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normLit g x).mp hsc
    have hcls_r : ∀ r j, j ∈ g.blockList r → evalTerm (embed x) (normLit g j) = evalTerm (embed x) (repLit g r) :=
      fun r j hj => (hcls r j hj).trans (eval_repLit_eq_norm g x r).symm
    cases hx0 : evalTerm (embed x) (normLit g (g.repCoord r0)) with
    | bot | top => have := hnf r0; rw [hx0] at this; cases this
    | neut => have := hnf r0; rw [hx0] at this; cases this
    | atom o0 s0 =>
        cases hx1 : evalTerm (embed x) (normLit g (g.repCoord r1)) with
        | bot | top => have := hnf r1; rw [hx1] at this; cases this
        | neut => have := hnf r1; rw [hx1] at this; cases this
        | atom o1 s1 =>
            have hne01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp [r0, r1] at this; omega
            have ho : o0 ≠ o1 := hdiff r0 r1 hne01 o0 s0 o1 s1 hx0 hx1
            have hr0e : evalTerm (embed x) (repLit g r0) = .atom o0 s0 := (eval_repLit_eq_norm g x r0).trans hx0
            have hr1e : evalTerm (embed x) (repLit g r1) = .atom o1 s1 := (eval_repLit_eq_norm g x r1).trans hx1
            have hX' : evalTerm (embed x) (blockConj g r0) = .atom o0 s0 :=
              (eval_blockConj_spec g x r0 (hcls_r r0)).trans hr0e
            have hY' : evalTerm (embed x) (blockConj g r1) = .atom o1 s1 :=
              (eval_blockConj_spec g x r1 (hcls_r r1)).trans hr1e
            have hdx := ((eval_dxTerm_atoms (embed x) (repLit g r0) (repLit g r1)).2.1
              o0 s0 o1 s1 hr0e hr1e).1 ho
            unfold gammaTwoBlockLargeH
            dsimp only [r0, r1] at hX' hY' hr0e hr1e hdx
            simp only [evalTerm, hX', hY', hr0e, hr1e, hE.1 k x hB, hdx, Mk.invP]
            rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h),
                Mk.join_ne_atoms (.atom o0 s0) .neut trivial trivial (fun h => by cases h),
                Mk.meet_top_right, Mk.meet_top_right, Mk.meet_top_right, Mk.meet_top_right,
                Mk.join_ne_atoms (.atom o0 s0) (.atom o0 (!s0)) trivial trivial (fun h => by injection h with _ hs; cases s0 <;> cases hs),
                Mk.join_ne_atoms (.atom o1 s1) (.atom o1 (!s1)) trivial trivial (fun h => by injection h with _ hs; cases s1 <;> cases hs),
                Mk.meet_self]
  · intro x hd
    have hnorm_e : ∀ j, g.inB j = false → evalTerm (embed x) (normLit g j) = .neut := fun j hj =>
      (eval_normLit_eq_neut_iff g x j).mpr (hd j hj)
    have hr0e : evalTerm (embed x) (repLit g r0) = .neut :=
      (eval_repLit_eq_norm g x r0).trans (hnorm_e _ (g.repCoord_inB_false r0))
    have hr1e : evalTerm (embed x) (repLit g r1) = .neut :=
      (eval_repLit_eq_norm g x r1).trans (hnorm_e _ (g.repCoord_inB_false r1))
    have hX' : evalTerm (embed x) (blockConj g r0) = .neut :=
      (eval_blockConj_spec g x r0 (fun j hj => by
        rw [hnorm_e j (g.inBlock_inB_false (List.mem_filter.mp hj).2), hr0e])).trans hr0e
    have hY' : evalTerm (embed x) (blockConj g r1) = .neut :=
      (eval_blockConj_spec g x r1 (fun j hj => by
        rw [hnorm_e j (g.inBlock_inB_false (List.mem_filter.mp hj).2), hr1e])).trans hr1e
    have hdx := (eval_dxTerm_atoms (embed x) (repLit g r0) (repLit g r1)).1 hr0e hr1e
    unfold gammaTwoBlockLargeH
    dsimp only [r0, r1] at hX' hY' hr0e hr1e hdx
    simp only [evalTerm, hX', hY', hr0e, hr1e, hdx, Mk.invP, hneut_ge, Mk.join_self, Mk.meet_self]
  · intro x hns hnd
    have hFX_bot_if : ∀ X' : Mk k, X' = .bot →
        Mk.join X' (Mk.meet (Mk.invP X') (Mk.join (evalTerm (embed x) (repLit g r1)) (evalTerm (embed x) (E ⟨2, by omega⟩)))) = .bot := by
      intro X' h; subst h; simp [Mk.invP, Mk.meet_bot_left, Mk.join_self]
    have hFY_bot_if : ∀ Y' : Mk k, Y' = .bot →
        Mk.join (Mk.meet Y' (Mk.join (evalTerm (embed x) (repLit g r0)) (evalTerm (embed x) (E ⟨0, by omega⟩))))
                (Mk.meet (Mk.invP Y') (Mk.join (evalTerm (embed x) (repLit g r0)) (evalTerm (embed x) (E ⟨1, by omega⟩)))) = .bot := by
      intro Y' h; subst h; simp [Mk.invP, Mk.meet_bot_left, Mk.join_self]
    rcases eval_blockConj_cases g x r0 with ⟨hcls0, hX'⟩ | hXb
    · rcases eval_blockConj_cases g x r1 with ⟨hcls1, hY'⟩ | hYb
      · have ha0 := eval_normLit_atom g x (g.repCoord r0)
        have ha1 := eval_normLit_atom g x (g.repCoord r1)
        have hcls : ∀ r, ∀ j ∈ g.blockList r, evalTerm (embed x) (normLit g j) = evalTerm (embed x) (normLit g (g.repCoord r)) := fun r j hj => by
          rcases hr_cases r with rfl | rfl
          · exact (hcls0 j hj).trans (eval_repLit_eq_norm g x r0)
          · exact (hcls1 j hj).trans (eval_repLit_eq_norm g x r1)
        let e0 := evalTerm (embed x) (E ⟨0, by omega⟩)
        let e1 := evalTerm (embed x) (E ⟨1, by omega⟩)
        let e2 := evalTerm (embed x) (E ⟨2, by omega⟩)
        have hpair_bot : ∀ (o0 : Fin k) (s0 : Bool) (e' : Mk k),
            e' = .neut ∨ e' = .bot → Mk.join .neut e' = .neut := fun _ _ e' he => by
          rcases he with rfl | rfl; exact Mk.join_self _; exact Mk.join_bot_right _
        cases hx0 : evalTerm (embed x) (normLit g (g.repCoord r0)) with
        | bot | top => rw [hx0] at ha0; cases ha0
        | neut =>
            cases hx1 : evalTerm (embed x) (normLit g (g.repCoord r1)) with
            | bot | top => rw [hx1] at ha1; cases ha1
            | neut =>
                exfalso; apply hnd; intro j hj
                cases hrj : g.rep j with
                | none => simp [Cell.inB, hrj] at hj
                | some ob =>
                    let r : Fin g.blocks := ⟨ob.1.val, g.orbit_lt_blocks j ob.1 ob.2 hrj⟩
                    have hmem : j ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, r]⟩
                    have he := hcls r j hmem
                    rw [← eval_normLit_eq_neut_iff g x j, he]
                    rcases hr_cases r with hrr | hrr <;> rw [hrr]
                    · exact hx0
                    · exact hx1
            | atom o1 s1 =>
                have hr0e : evalTerm (embed x) (repLit g r0) = .neut := (eval_repLit_eq_norm g x r0).trans hx0
                have hr1e : evalTerm (embed x) (repLit g r1) = .atom o1 s1 := (eval_repLit_eq_norm g x r1).trans hx1
                have hFY_kill : (e0 = .neut ∨ e0 = .bot) ∨ (e1 = .neut ∨ e1 = .bot) →
                    Mk.meet .neut (Mk.join (Mk.meet (.atom o1 s1) (Mk.join .neut e0))
                      (Mk.meet (.atom o1 (!s1)) (Mk.join .neut e1))) = .bot := by
                  intro h
                  have hle_y : ∀ (s : Bool) (ev : Mk k),
                      Mk.meet (.atom o1 s) (Mk.join .neut ev) = .bot ∨
                      Mk.meet (.atom o1 s) (Mk.join .neut ev) = .atom o1 s := fun s ev => by
                    cases Mk.join .neut ev with
                    | bot => exact Or.inl (Mk.meet_bot_right _)
                    | top => exact Or.inr (Mk.meet_top_right _)
                    | neut => exact Or.inl (Mk.meet_ne_atoms (.atom o1 s) .neut trivial trivial (fun hc => by cases hc))
                    | atom oa sa =>
                        by_cases he : Mk.atom o1 s = .atom oa sa
                        · rw [he, Mk.meet_self]; exact Or.inr rfl
                        · exact Or.inl (Mk.meet_ne_atoms (.atom o1 s) (.atom oa sa) trivial trivial he)
                  rcases h with h0 | h1
                  · rw [hpair_bot o1 s1 e0 h0, Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun hc => by cases hc), Mk.join_bot_left]
                    rcases hle_y (!s1) e1 with h' | h' <;> rw [h']
                    · exact Mk.meet_bot_right _
                    · exact Mk.meet_ne_atoms .neut (.atom o1 (!s1)) trivial trivial (fun hc => by cases hc)
                  · rw [hpair_bot o1 s1 e1 h1, Mk.meet_ne_atoms (.atom o1 (!s1)) .neut trivial trivial (fun hc => by cases hc), Mk.join_bot_right]
                    rcases hle_y s1 e0 with h' | h' <;> rw [h']
                    · exact Mk.meet_bot_right _
                    · exact Mk.meet_ne_atoms .neut (.atom o1 s1) trivial trivial (fun hc => by cases hc)
                have hor : (e0 = .neut ∨ e0 = .bot) ∨ (e1 = .neut ∨ e1 = .bot) := by
                  rcases all_true_or_false (fun v => !g.inB v || (x v).isNone) (List.finRange n) with ha | ⟨v, _, hv⟩
                  · have hB : ∀ w, g.inB w = true → x w = none := fun w hw => by
                      have := ha w (List.mem_finRange w); simp only [hw, Bool.not_true, Bool.false_or] at this
                      exact Option.isNone_iff_eq_none.mp this
                    exact Or.inl (Or.inl (hE.1 k x hB ⟨0, by omega⟩))
                  · have hB : ∃ w, g.inB w = true ∧ x w ≠ none := by
                      cases hgb : g.inB v <;> simp only [hgb, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hv
                      · cases hv
                      · exact ⟨v, hgb, fun hn => by simp [hn] at hv⟩
                    obtain ⟨a, c, hne, ha_, hc_⟩ := hE.2 k x hB
                    rcases hfin3 a with rfl | rfl | rfl
                    · exact Or.inl (Or.inr ha_)
                    · exact Or.inr (Or.inr ha_)
                    · rcases hfin3 c with rfl | rfl | rfl
                      · exact Or.inl (Or.inr hc_)
                      · exact Or.inr (Or.inr hc_)
                      · exact absurd rfl hne
                unfold gammaTwoBlockLargeH
                dsimp only [r0, r1] at hX' hY' hr0e hr1e
                simp only [evalTerm, hX', hY', hr0e, hr1e, Mk.invP, ← Mk.meet_assoc]
                have hFXe : Mk.join .neut (Mk.meet .neut (Mk.join (.atom o1 s1) e2)) = .neut := by
                  have hge : Mk.join (.atom o1 s1) e2 = .atom o1 s1 ∨ Mk.join (.atom o1 s1) e2 = .top := by
                    cases e2 with
                    | bot => exact Or.inl (Mk.join_bot_right _)
                    | top => exact Or.inr (Mk.join_top_right _)
                    | neut => exact Or.inr (Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun hc => by cases hc))
                    | atom oa sa =>
                        by_cases he : Mk.atom o1 s1 = .atom oa sa
                        · rw [he, Mk.join_self]; exact Or.inl rfl
                        · exact Or.inr (Mk.join_ne_atoms (.atom o1 s1) (.atom oa sa) trivial trivial he)
                  rcases hge with h' | h' <;> rw [h']
                  · rw [Mk.meet_ne_atoms .neut (.atom o1 s1) trivial trivial (fun hc => by cases hc), Mk.join_bot_right]
                  · rw [Mk.meet_top_right, Mk.join_self]
                change Mk.meet (Mk.meet (Mk.join .neut (Mk.meet .neut (Mk.join (.atom o1 s1) e2))) _) _ = .bot
                rw [hFXe, hFY_kill hor, Mk.meet_bot_left]
        | atom o0 s0 =>
            have hr0e : evalTerm (embed x) (repLit g r0) = .atom o0 s0 := (eval_repLit_eq_norm g x r0).trans hx0
            cases hx1 : evalTerm (embed x) (normLit g (g.repCoord r1)) with
            | bot | top => rw [hx1] at ha1; cases ha1
            | neut =>
                have hr1e : evalTerm (embed x) (repLit g r1) = .neut := (eval_repLit_eq_norm g x r1).trans hx1
                unfold gammaTwoBlockLargeH
                dsimp only [r0, r1] at hX' hY' hr0e hr1e
                simp only [evalTerm, hX', hY', hr0e, hr1e, Mk.invP, ← Mk.meet_assoc]
                change Mk.meet (Mk.meet (Mk.join (.atom o0 s0) (Mk.meet (.atom o0 (!s0)) (Mk.join .neut e2)))
                  (Mk.join (Mk.meet .neut (Mk.join (.atom o0 s0) e0)) (Mk.meet .neut (Mk.join (.atom o0 s0) e1)))) _ = .bot
                by_cases he2 : e2 = .neut ∨ e2 = .bot
                · rw [hpair_bot o0 s0 e2 he2,
                      Mk.meet_ne_atoms (.atom o0 (!s0)) .neut trivial trivial (fun hc => by cases hc),
                      Mk.join_bot_right]
                  have hFYe : ∀ u v : Mk k, Mk.join (Mk.meet .neut u) (Mk.meet .neut v) = .neut ∨
                      Mk.join (Mk.meet .neut u) (Mk.meet .neut v) = .bot := fun u v => by
                    have hm : ∀ w : Mk k, Mk.meet .neut w = .neut ∨ Mk.meet .neut w = .bot := fun w => by
                      cases w with
                      | bot => exact Or.inr (Mk.meet_bot_right _)
                      | top => exact Or.inl (Mk.meet_top_right _)
                      | neut => exact Or.inl (Mk.meet_self _)
                      | atom oa sa => exact Or.inr (Mk.meet_ne_atoms .neut (.atom oa sa) trivial trivial (fun hc => by cases hc))
                    rcases hm u with hu | hu <;> rcases hm v with hv | hv <;> rw [hu, hv]
                    · exact Or.inl (Mk.join_self _)
                    · exact Or.inl (Mk.join_bot_right _)
                    · exact Or.inl (Mk.join_bot_left _)
                    · exact Or.inr (Mk.join_self _)
                  rcases hFYe _ _ with h' | h' <;> rw [h']
                  · rw [Mk.meet_ne_atoms (.atom o0 s0) .neut trivial trivial (fun hc => by cases hc), Mk.meet_bot_left]
                  · rw [Mk.meet_bot_right, Mk.meet_bot_left]
                · have hB : ∃ w, g.inB w = true ∧ x w ≠ none := by
                    rcases all_true_or_false (fun v => !g.inB v || (x v).isNone) (List.finRange n) with ha | ⟨v, _, hv⟩
                    · exfalso; apply he2; left
                      exact hE.1 k x (fun w hw => by
                        have := ha w (List.mem_finRange w); simp only [hw, Bool.not_true, Bool.false_or] at this
                        exact Option.isNone_iff_eq_none.mp this) ⟨2, by omega⟩
                    · cases hgb : g.inB v <;> simp only [hgb, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hv
                      · cases hv
                      · exact ⟨v, hgb, fun hn => by simp [hn] at hv⟩
                  obtain ⟨a, c, hne, ha_, hc_⟩ := hE.2 k x hB
                  have ha2 : a ≠ ⟨2, by omega⟩ := fun h => he2 (Or.inr (by subst h; exact ha_))
                  have hc2 : c ≠ ⟨2, by omega⟩ := fun h => he2 (Or.inr (by subst h; exact hc_))
                  have he01 : e0 = .bot ∧ e1 = .bot := by
                    rcases hfin3 a with rfl | rfl | rfl
                    · rcases hfin3 c with rfl | rfl | rfl
                      · exact absurd rfl hne
                      · exact ⟨ha_, hc_⟩
                      · exact absurd rfl hc2
                    · rcases hfin3 c with rfl | rfl | rfl
                      · exact ⟨hc_, ha_⟩
                      · exact absurd rfl hne
                      · exact absurd rfl hc2
                    · exact absurd rfl ha2
                  rw [he01.1, he01.2, Mk.join_bot_right,
                      Mk.meet_ne_atoms .neut (.atom o0 s0) trivial trivial (fun hc => by cases hc),
                      Mk.join_self, Mk.meet_bot_right, Mk.meet_bot_left]
            | atom o1 s1 =>
                have hr1e : evalTerm (embed x) (repLit g r1) = .atom o1 s1 := (eval_repLit_eq_norm g x r1).trans hx1
                by_cases ho : o0 = o1
                · subst ho
                  have hdx : evalTerm (embed x) (dxTerm (repLit g r0) (repLit g r1)) = .bot :=
                    ((eval_dxTerm_atoms (embed x) (repLit g r0) (repLit g r1)).2.1 o0 s0 o0 s1 hr0e hr1e).2 rfl
                  unfold gammaTwoBlockLargeH
                  dsimp only [r0, r1] at hdx
                  simp only [evalTerm, hdx, Mk.meet_bot_right]
                · have hB : ∃ w, g.inB w = true ∧ x w ≠ none := by
                    rcases all_true_or_false (fun v => !g.inB v || (x v).isNone) (List.finRange n) with ha | ⟨v, _, hv⟩
                    · exfalso; apply hns; rw [sameCell_iff_normLit]
                      refine ⟨fun w hw => by
                        have := ha w (List.mem_finRange w); simp only [hw, Bool.not_true, Bool.false_or] at this
                        exact Option.isNone_iff_eq_none.mp this,
                        hcls, fun r => by rcases hr_cases r with rfl | rfl; rw [hx0]; trivial; rw [hx1]; trivial,
                        fun a c hne oa sa oc sc ha' hc' => by
                          rcases hr_cases a with rfl | rfl <;> rcases hr_cases c with rfl | rfl
                          · exact absurd rfl hne
                          · rw [hx0] at ha'; rw [hx1] at hc'; injection ha' with e1 _; injection hc' with e2 _; rw [← e1, ← e2]; exact ho
                          · rw [hx1] at ha'; rw [hx0] at hc'; injection ha' with e1 _; injection hc' with e2 _; rw [← e1, ← e2]; exact fun h => ho h.symm
                          · exact absurd rfl hne⟩
                    · cases hgb : g.inB v <;> simp only [hgb, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hv
                      · cases hv
                      · exact ⟨v, hgb, fun hn => by simp [hn] at hv⟩
                  obtain ⟨a, c, hne, ha_, hc_⟩ := hE.2 k x hB
                  unfold gammaTwoBlockLargeH
                  dsimp only [r0, r1] at hX' hY' hr0e hr1e
                  simp only [evalTerm, hX', hY', hr0e, hr1e, Mk.invP, ← Mk.meet_assoc]
                  change Mk.meet (Mk.meet (Mk.join (.atom o0 s0) (Mk.meet (.atom o0 (!s0)) (Mk.join (.atom o1 s1) e2)))
                    (Mk.join (Mk.meet (.atom o1 s1) (Mk.join (.atom o0 s0) e0))
                             (Mk.meet (.atom o1 (!s1)) (Mk.join (.atom o0 s0) e1)))) _ = .bot
                  have hle_y : ∀ (s : Bool) (ev : Mk k),
                      Mk.meet (.atom o1 s) (Mk.join (.atom o0 s0) ev) = .bot ∨
                      Mk.meet (.atom o1 s) (Mk.join (.atom o0 s0) ev) = .atom o1 s := fun s ev => by
                    cases Mk.join (.atom o0 s0) ev with
                    | bot => exact Or.inl (Mk.meet_bot_right _)
                    | top => exact Or.inr (Mk.meet_top_right _)
                    | neut => exact Or.inl (Mk.meet_ne_atoms (.atom o1 s) .neut trivial trivial (fun hc => by cases hc))
                    | atom oa sa =>
                        by_cases he : Mk.atom o1 s = .atom oa sa
                        · rw [he, Mk.meet_self]; exact Or.inr rfl
                        · exact Or.inl (Mk.meet_ne_atoms (.atom o1 s) (.atom oa sa) trivial trivial he)
                  by_cases he2 : e2 = .bot
                  · rw [he2, Mk.join_bot_right,
                        Mk.meet_ne_atoms (.atom o0 (!s0)) (.atom o1 s1) trivial trivial (fun hc => ho (by injection hc)),
                        Mk.join_bot_right]
                    have hor : e0 = .bot ∨ e1 = .bot := by
                      rcases hfin3 a with rfl | rfl | rfl
                      · exact Or.inl ha_
                      · exact Or.inr ha_
                      · rcases hfin3 c with rfl | rfl | rfl
                        · exact Or.inl hc_
                        · exact Or.inr hc_
                        · exact absurd rfl hne
                    rcases hor with h0 | h1
                    · rw [h0, Mk.join_bot_right,
                          Mk.meet_ne_atoms (.atom o1 s1) (.atom o0 s0) trivial trivial (fun hc => ho (by injection hc with e; exact e.symm)),
                          Mk.join_bot_left]
                      rcases hle_y (!s1) e1 with h' | h' <;> rw [h']
                      · rw [Mk.meet_bot_right, Mk.meet_bot_left]
                      · rw [Mk.meet_ne_atoms (.atom o0 s0) (.atom o1 (!s1)) trivial trivial (fun hc => ho (by injection hc)), Mk.meet_bot_left]
                    · rw [h1, Mk.join_bot_right,
                          Mk.meet_ne_atoms (.atom o1 (!s1)) (.atom o0 s0) trivial trivial (fun hc => ho (by injection hc with e; exact e.symm)),
                          Mk.join_bot_right]
                      rcases hle_y s1 e0 with h' | h' <;> rw [h']
                      · rw [Mk.meet_bot_right, Mk.meet_bot_left]
                      · rw [Mk.meet_ne_atoms (.atom o0 s0) (.atom o1 s1) trivial trivial (fun hc => ho (by injection hc)), Mk.meet_bot_left]
                  · have ha2 : a ≠ ⟨2, by omega⟩ := fun h => he2 (by subst h; exact ha_)
                    have hc2 : c ≠ ⟨2, by omega⟩ := fun h => he2 (by subst h; exact hc_)
                    have he01 : e0 = .bot ∧ e1 = .bot := by
                      rcases hfin3 a with rfl | rfl | rfl
                      · rcases hfin3 c with rfl | rfl | rfl
                        · exact absurd rfl hne
                        · exact ⟨ha_, hc_⟩
                        · exact absurd rfl hc2
                      · rcases hfin3 c with rfl | rfl | rfl
                        · exact ⟨hc_, ha_⟩
                        · exact absurd rfl hne
                        · exact absurd rfl hc2
                      · exact absurd rfl ha2
                    rw [he01.1, he01.2, Mk.join_bot_right,
                        Mk.meet_ne_atoms (.atom o1 s1) (.atom o0 s0) trivial trivial (fun hc => ho (by injection hc with e; exact e.symm)),
                        Mk.meet_ne_atoms (.atom o1 (!s1)) (.atom o0 s0) trivial trivial (fun hc => ho (by injection hc with e; exact e.symm)),
                        Mk.join_self, Mk.meet_bot_right, Mk.meet_bot_left]
      · unfold gammaTwoBlockLargeH
        dsimp only [r0, r1] at hFY_bot_if hYb
        simp only [evalTerm, hFY_bot_if _ hYb, Mk.meet_bot_left, Mk.meet_bot_right]
    · unfold gammaTwoBlockLargeH
      dsimp only [r0, r1] at hFX_bot_if hXb
      simp only [evalTerm, hFX_bot_if _ hXb, Mk.meet_bot_left]

/-- **Theorem B (`b = 2, h ≥ 6`)**: `L_min(k, g) = 2n + 11`, refuting the `2n + 12` conjecture. -/
theorem theorem_B_b2_h_ge6_exact {k n : Nat} (g : Cell k n) (hb : g.blocks = 2) (hh : 6 ≤ g.hLen) :
    (∀ t : CloneTerm n, IsExactGuardFor g t → 2 * n + 11 ≤ leafCount t) ∧
    (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = 2 * n + 11) := by
  refine ⟨fun t ht => (theorem_T3_lower_b2 g hb (by omega) t ht).2 hh, ?_⟩
  obtain ⟨E, hE, hsE⟩ := exists_admissibleE_general g (Nat.le_refl 3) hh
  have hmn := g.hLen_add_mLen
  exact ⟨gammaTwoBlockLargeH g hb E,
    gammaTwoBlockLargeH_exact g hb E (weakSelector_of_strict hE.1),
    by rw [gammaTwoBlockLargeH_leafCount g hb E, hsE]; omega⟩

/-! ### 4. Lemmas C1–C5 (Target Pruning, Neutral Rows, Defective-Row Bound, `PinUF`, Row Deletion) -/

/-- **Lemma C1**: Target-preserving pruning of an NNF term at `g.rep`. -/
def prune {k n : Nat} (g : Cell k n) : NNFTerm n → NNFTerm n
  | .lit v f => .lit v f
  | .meet u v => .meet (prune g u) (prune g v)
  | .join u v =>
      let u' := prune g u
      let v' := prune g v
      if valR g u' = Mk.join (valR g u') (valR g v') then u'
      else if valR g v' = Mk.join (valR g u') (valR g v') then v'
      else .join u' v'

/-- Structural invariant of a pruned NNF term: no `.bot` subterm, every join combines two
    distinct carrier atoms. -/
def IsPruned {k n : Nat} (g : Cell k n) : NNFTerm n → Prop
  | .lit _ _ => True
  | .meet u v => valR g (.meet u v) ≠ .bot ∧ IsPruned g u ∧ IsPruned g v
  | .join u v =>
      Mk.isCarrierAtom (valR g u) ∧ Mk.isCarrierAtom (valR g v) ∧
      valR g u ≠ valR g v ∧ IsPruned g u ∧ IsPruned g v

/-- Count of leaves marked `isPin v = true`. -/
def pinLeafCount {n : Nat} (isPin : Fin n → Bool) : NNFTerm n → Nat
  | .lit v _ => if isPin v then 1 else 0
  | .meet u v => pinLeafCount isPin u + pinLeafCount isPin v
  | .join u v => pinLeafCount isPin u + pinLeafCount isPin v

/-- Count of leaves marked `isPin v = false`. -/
def nonPinLeafCount {n : Nat} (isPin : Fin n → Bool) : NNFTerm n → Nat
  | .lit v _ => if isPin v then 0 else 1
  | .meet u v => nonPinLeafCount isPin u + nonPinLeafCount isPin v
  | .join u v => nonPinLeafCount isPin u + nonPinLeafCount isPin v

theorem pin_add_nonPin_eq_leafCount {n : Nat} (isPin : Fin n → Bool) :
    (s : NNFTerm n) → pinLeafCount isPin s + nonPinLeafCount isPin s = nnfLeafCount s
  | .lit v _ => by simp only [pinLeafCount, nonPinLeafCount, nnfLeafCount]; cases isPin v <;> rfl
  | .meet u v => by
      have h1 := pin_add_nonPin_eq_leafCount isPin u
      have h2 := pin_add_nonPin_eq_leafCount isPin v
      simp only [pinLeafCount, nonPinLeafCount, nnfLeafCount]; omega
  | .join u v => by
      have h1 := pin_add_nonPin_eq_leafCount isPin u
      have h2 := pin_add_nonPin_eq_leafCount isPin v
      simp only [pinLeafCount, nonPinLeafCount, nnfLeafCount]; omega

theorem prune_spec {k n : Nat} (g : Cell k n) (isPin : Fin n → Bool) :
    (s : NNFTerm n) →
    valR g (prune g s) = valR g s ∧
    (∀ x : Fin n → Mk k, mkLe (evalNNF x (prune g s)) (evalNNF x s)) ∧
    nnfLeafCount (prune g s) ≤ nnfLeafCount s ∧
    nonPinLeafCount isPin (prune g s) ≤ nonPinLeafCount isPin s ∧
    (valR g s ≠ .bot → IsPruned g (prune g s))
  | .lit _ _ => ⟨rfl, fun _ => mkLe_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => trivial⟩
  | .meet u v => by
      obtain ⟨r1, l1, c1, n1, p1⟩ := prune_spec g isPin u
      obtain ⟨r2, l2, c2, n2, p2⟩ := prune_spec g isPin v
      refine ⟨by simp only [prune, valR, evalNNF] at r1 r2 ⊢; rw [r1, r2],
        fun x => mkLe_meet_mono (l1 x) (l2 x),
        by simp only [prune, nnfLeafCount]; omega,
        by simp only [prune, nonPinLeafCount]; omega,
        fun hnb => ?_⟩
      have hu : valR g u ≠ .bot := fun h => hnb (by simp only [valR, evalNNF] at h ⊢; rw [h, Mk.meet_bot_left])
      have hv : valR g v ≠ .bot := fun h => hnb (by simp only [valR, evalNNF] at h ⊢; rw [h, Mk.meet_bot_right])
      exact ⟨by simp only [prune, valR, evalNNF] at r1 r2 hnb ⊢; rwa [r1, r2], p1 hu, p2 hv⟩
  | .join u v => by
      obtain ⟨r1, l1, c1, n1, p1⟩ := prune_spec g isPin u
      obtain ⟨r2, l2, c2, n2, p2⟩ := prune_spec g isPin v
      unfold prune
      by_cases h1 : valR g (prune g u) = Mk.join (valR g (prune g u)) (valR g (prune g v))
      · rw [if_pos h1]
        refine ⟨h1.trans (by simp only [valR, evalNNF] at r1 r2 ⊢; rw [r1, r2]),
          fun x => mkLe_trans (l1 x) (mkLe_join_left _ _),
          by simp only [nnfLeafCount]; omega,
          by simp only [nonPinLeafCount]; omega,
          fun hnb => p1 (fun h => hnb (by simp only [valR, evalNNF] at r1 r2 h1 h ⊢; rw [← r1, ← r2, ← h1, r1, h]))⟩
      · by_cases h2 : valR g (prune g v) = Mk.join (valR g (prune g u)) (valR g (prune g v))
        · rw [if_neg h1, if_pos h2]
          refine ⟨h2.trans (by simp only [valR, evalNNF] at r1 r2 ⊢; rw [r1, r2]),
            fun x => mkLe_trans (l2 x) (mkLe_join_right _ _),
            by simp only [nnfLeafCount]; omega,
            by simp only [nonPinLeafCount]; omega,
            fun hnb => p2 (fun h => hnb (by simp only [valR, evalNNF] at r1 r2 h2 h ⊢; rw [← r1, ← r2, ← h2, r2, h]))⟩
        · simp only [h1, h2, ite_false]
          have hne_eq : valR g (prune g u) ≠ valR g (prune g v) := fun he => h1 (by rw [he, Mk.join_self])
          have hua : Mk.isCarrierAtom (valR g (prune g u)) := by
            cases hu : valR g (prune g u) with
            | bot => exfalso; apply h2; rw [hu, Mk.join_bot_left]
            | top => exfalso; apply h1; rw [hu, Mk.join_top_left]
            | neut | atom _ _ => trivial
          have hva : Mk.isCarrierAtom (valR g (prune g v)) := by
            cases hv : valR g (prune g v) with
            | bot => exfalso; apply h1; rw [hv, Mk.join_bot_right]
            | top => exfalso; apply h2; rw [hv, Mk.join_top_right]
            | neut | atom _ _ => trivial
          have hunb : valR g u ≠ .bot := fun h => by rw [r1, h] at hua; cases hua
          have hvnb : valR g v ≠ .bot := fun h => by rw [r2, h] at hva; cases hva
          exact ⟨by simp only [valR, evalNNF] at r1 r2 ⊢; rw [r1, r2],
            fun x => mkLe_join_mono (l1 x) (l2 x),
            by simp only [nnfLeafCount]; omega,
            by simp only [nonPinLeafCount]; omega,
            fun _ => ⟨hua, hva, hne_eq, p1 hunb, p2 hvnb⟩⟩

theorem isPruned_ne_bot {k n : Nat} {g : Cell k n} :
    {s : NNFTerm n} → IsPruned g s → valR g s ≠ .bot
  | .lit v f, _ => by
      simp only [valR, evalNNF, embed, ← embedAtom_invPBool]
      have := embedAtom_isCarrierAtom (invPRAtomBool f (g.rep v))
      intro h; rw [h] at this; cases this
  | .meet _ _, h => h.1
  | .join _ _, h => by
      simp only [valR, evalNNF]
      rw [Mk.join_ne_atoms _ _ h.1 h.2.1 h.2.2.1]
      intro hc; cases hc

/-- Direct neutral literals of a `.neut`-valued arm (stopping at `.top`-valued subterms). -/
def eArmLits {k n : Nat} (g : Cell k n) : NNFTerm n → List (Fin n × Bool)
  | .lit v f => if g.inB v then [(v, f)] else []
  | .meet u v =>
      (if valR g u = .neut then eArmLits g u else []) ++
      (if valR g v = .neut then eArmLits g v else [])
  | .join _ _ => []

/-- A neutral row consists of its non-fixed partner atom `(o, s)` and its direct `B`-literals. -/
abbrev NeutRow (k n : Nat) := (Fin k × Bool) × List (Fin n × Bool)

/-- Recursive list of all neutral joins in a pruned NNF term (no AST flattening needed). -/
def neutRows {k n : Nat} (g : Cell k n) : NNFTerm n → List (NeutRow k n)
  | .lit _ _ => []
  | .meet u v => neutRows g u ++ neutRows g v
  | .join u v =>
      neutRows g u ++ neutRows g v ++
      match valR g u, valR g v with
      | .neut, .atom o s => [((o, s), eArmLits g u)]
      | .atom o s, .neut => [((o, s), eArmLits g v)]
      | _, _ => []

theorem eArmLits_props {k n : Nat} (g : Cell k n) :
    (s : NNFTerm n) → IsPruned g s → valR g s = .neut →
    1 ≤ (eArmLits g s).length ∧ ∀ p ∈ eArmLits g s, g.inB p.1 = true
  | .lit v f, _, hn => by
      have hv : g.inB v = true := by
        simp only [valR, evalNNF, embed] at hn
        cases hr : g.rep v with
        | none => simp [Cell.inB, hr]
        | some ob => simp [hr, embedAtom, Mk.invPBool_atom] at hn
      simp only [eArmLits, hv, ite_true, List.length_singleton]
      exact ⟨Nat.le_refl 1, fun p hp => by cases hp with | head => exact hv | tail _ h => cases h⟩
  | .meet u v, ⟨_, pu, pv⟩, hn => by
      simp only [valR, evalNNF] at hn
      simp only [eArmLits, List.length_append]
      by_cases hu : valR g u = .neut
      · obtain ⟨lu, bu⟩ := eArmLits_props g u pu hu
        by_cases hv : valR g v = .neut
        · obtain ⟨lv, bv⟩ := eArmLits_props g v pv hv
          simp only [hu, hv, ite_true]
          exact ⟨by omega, fun p hp => by rcases List.mem_append.mp hp with h | h; exact bu p h; exact bv p h⟩
        · simp only [hu, hv, ite_true, ite_false, List.length_nil, List.append_nil]; exact ⟨lu, bu⟩
      · have hv : valR g v = .neut := by
          cases hvu : valR g u with
          | bot => exfalso; exact isPruned_ne_bot pu hvu
          | neut => exact absurd hvu hu
          | top => simp only [valR] at hvu; rw [hvu, Mk.meet_top_left] at hn; exact hn
          | atom o s =>
              simp only [valR] at hvu; rw [hvu] at hn
              cases hvv : valR g v with
              | bot => simp only [valR] at hvv; rw [hvv, Mk.meet_bot_right] at hn; cases hn
              | top => simp only [valR] at hvv; rw [hvv, Mk.meet_top_right] at hn; cases hn
              | neut => rfl
              | atom o2 s2 =>
                  simp only [valR] at hvv; rw [hvv] at hn
                  by_cases he : Mk.atom o s = .atom o2 s2
                  · rw [he, Mk.meet_self] at hn; cases hn
                  · rw [Mk.meet_ne_atoms (.atom o s) (.atom o2 s2) trivial trivial he] at hn; cases hn
        obtain ⟨lv, bv⟩ := eArmLits_props g v pv hv
        simp only [hu, hv, ite_false, ite_true, List.length_nil, List.nil_append]; exact ⟨by omega, bv⟩
  | .join _ _, h, hn => by
      simp only [valR, evalNNF] at hn
      rw [Mk.join_ne_atoms _ _ h.1 h.2.1 h.2.2.1] at hn; cases hn

/-- **Lemma C2**: Exact accounting of `a_B`, `e_B`, `e_i`, row lengths, and pinned leaves
    across `neutRows g s` for any pruned NNF term `s`. -/
theorem neutRows_accounting {k n : Nat} (g : Cell k n) (isPin : Fin n → Bool)
    (hpinB : ∀ v, isPin v = true → g.inB v = true) :
    (s : NNFTerm n) → IsPruned g s →
    (neutRows g s).length = eB g s ∧
    (∀ i : Fin g.blocks, (neutRows g s).countP (fun r => decide (r.1.1.val = i.val)) = eCls g i s) ∧
    sumNat (fun r => r.2.length - 1) (neutRows g s) +
      (if valR g s = .neut then (eArmLits g s).length - 1 else 0) = aB g s ∧
    sumNat (fun r => r.2.countP (fun p => isPin p.1)) (neutRows g s) +
      (if valR g s = .neut then (eArmLits g s).countP (fun p => isPin p.1) else 0) = pinLeafCount isPin s ∧
    (∀ r ∈ neutRows g s, 1 ≤ r.2.length ∧ ∀ p ∈ r.2, g.inB p.1 = true)
  | .lit v f, _ => by
      have hpin_neut : isPin v = true → valR g (.lit v f) = .neut := fun hp => by
        simp [valR, evalNNF, embed, g.embed_inB_true (hpinB v hp), embedAtom, Mk.invPBool_neut]
      have hneut_inB : valR g (.lit v f) = .neut → g.inB v = true := fun hn => by
        cases hr : g.rep v with
        | none => simp [Cell.inB, hr]
        | some ob => simp [valR, evalNNF, embed, hr, embedAtom, Mk.invPBool_atom] at hn
      refine ⟨rfl, fun _ => rfl, ?_, ?_, fun _ h => by cases h⟩
      · simp only [neutRows, sumNat_nil, Nat.zero_add, aB, countNodes, eArmLits]
        by_cases hn : valR g (.lit v f) = .neut
        · simp [hn, hneut_inB hn]
        · simp [hn]
      · simp only [neutRows, sumNat_nil, Nat.zero_add, pinLeafCount, eArmLits]
        cases hp : isPin v with
        | false =>
            by_cases hn : valR g (.lit v f) = .neut
            · simp only [hn, ite_true]; split <;> simp only [List.countP_cons, List.countP_nil, hp, Bool.false_eq_true, ite_false]
            · simp only [hn, hp, Bool.false_eq_true, ite_false]
        | true =>
            simp [hpin_neut hp, hpinB v hp, hp]
  | .meet u v, ⟨hnb, pu, pv⟩ => by
      obtain ⟨l1, c1, a1, p1, w1⟩ := neutRows_accounting g isPin hpinB u pu
      obtain ⟨l2, c2, a2, p2, w2⟩ := neutRows_accounting g isPin hpinB v pv
      have hne_u := isPruned_ne_bot pu
      have hne_v := isPruned_ne_bot pv
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold eB at l1 l2; simp only [neutRows, List.length_append, eB, countNodes]
        have hz : indNat (isEBPair (valR g u) (valR g v)) = 0 := by
          cases hvu : valR g u <;> cases hvv : valR g v <;> try rfl
          · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
            exact Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)
          · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
            exact Mk.meet_ne_atoms (.atom _ _) .neut trivial trivial (fun h => by cases h)
        omega
      · intro i; simp only [neutRows, List.countP_append, eCls, countNodes]
        have hz : indNat (isEClsPair i.val (valR g u) (valR g v)) = 0 := by
          cases hvu : valR g u <;> cases hvv : valR g v <;> try rfl
          · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
            exact Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)
          · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
            exact Mk.meet_ne_atoms (.atom _ _) .neut trivial trivial (fun h => by cases h)
        have ci1 := c1 i; have ci2 := c2 i; unfold eCls at ci1 ci2; omega
      · unfold aB at a1 a2; simp only [neutRows, sumNat_append, aB, countNodes, eArmLits, List.length_append]
        change _ + _ + (if Mk.meet (valR g u) (valR g v) = .neut then _ else 0) = _
        cases hvu : valR g u with
        | bot => exact absurd hvu hne_u
        | neut =>
            cases hvv : valR g v with
            | bot => exact absurd hvv hne_v
            | neut =>
                have eu := (eArmLits_props g u pu hvu).1
                have ev := (eArmLits_props g v pv hvv).1
                rw [hvu] at a1; rw [hvv] at a2
                have hu1 := (eArmLits_props g u pu hvu).1; have hv1 := (eArmLits_props g v pv hvv).1; simp only [ite_true, Mk.meet_self, isABPair, indNat, Bool.false_eq_true] at a1 a2 ⊢; omega
            | top =>
                rw [hvu] at a1; rw [hvv] at a2
                simp only [reduceCtorEq, Bool.false_eq_true, ite_true, ite_false, Mk.meet_top_right, List.length_nil, isABPair, indNat] at a1 a2 ⊢; omega
            | atom _ _ =>
                exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                exact Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)
        | top =>
            cases hvv : valR g v with
            | bot => exact absurd hvv hne_v
            | neut =>
                rw [hvu] at a1; rw [hvv] at a2
                simp only [reduceCtorEq, Bool.false_eq_true, ite_true, ite_false, Mk.meet_top_left, List.length_nil, isABPair, indNat] at a1 a2 ⊢; omega
            | top | atom _ _ =>
                rw [hvu] at a1; rw [hvv] at a2
                simp only [reduceCtorEq, Bool.false_eq_true, ite_false, Mk.meet_top_left, isABPair, indNat] at a1 a2 ⊢; omega
        | atom o1 s1 =>
            cases hvv : valR g v with
            | bot => exact absurd hvv hne_v
            | neut =>
                exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                exact Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)
            | top =>
                rw [hvu] at a1; rw [hvv] at a2
                simp only [reduceCtorEq, Bool.false_eq_true, ite_false, Mk.meet_top_right, isABPair, indNat] at a1 a2 ⊢; omega
            | atom o2 s2 =>
                by_cases he : Mk.atom o1 s1 = .atom o2 s2
                · rw [hvu] at a1; rw [hvv] at a2; rw [he]
                  simp only [reduceCtorEq, Bool.false_eq_true, ite_false, Mk.meet_self, isABPair, indNat] at a1 a2 ⊢; omega
                · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                  exact Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he
      · simp only [neutRows, sumNat_append, pinLeafCount, eArmLits, List.countP_append]
        change _ + _ + (if Mk.meet (valR g u) (valR g v) = .neut then _ else 0) = _
        cases hvu : valR g u with
        | bot => exact absurd hvu hne_u
        | neut =>
            cases hvv : valR g v with
            | bot => exact absurd hvv hne_v
            | neut =>
                rw [hvu] at p1; rw [hvv] at p2
                simp only [ite_true, Mk.meet_self] at p1 p2 ⊢; omega
            | top =>
                rw [hvu] at p1; rw [hvv] at p2
                simp only [reduceCtorEq, ite_true, ite_false, Mk.meet_top_right, List.countP_nil] at p1 p2 ⊢; omega
            | atom _ _ =>
                exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                exact Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)
        | top =>
            cases hvv : valR g v with
            | bot => exact absurd hvv hne_v
            | neut =>
                rw [hvu] at p1; rw [hvv] at p2
                simp only [reduceCtorEq, ite_true, ite_false, Mk.meet_top_left, List.countP_nil] at p1 p2 ⊢; omega
            | top | atom _ _ =>
                rw [hvu] at p1; rw [hvv] at p2
                simp only [reduceCtorEq, ite_false, Mk.meet_top_left] at p1 p2 ⊢; omega
        | atom o1 s1 =>
            cases hvv : valR g v with
            | bot => exact absurd hvv hne_v
            | neut =>
                exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                exact Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)
            | top =>
                rw [hvu] at p1; rw [hvv] at p2
                simp only [reduceCtorEq, ite_false, Mk.meet_top_right] at p1 p2 ⊢; omega
            | atom o2 s2 =>
                by_cases he : Mk.atom o1 s1 = .atom o2 s2
                · rw [hvu] at p1; rw [hvv] at p2; rw [he]
                  simp only [reduceCtorEq, ite_false, Mk.meet_self] at p1 p2 ⊢; omega
                · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                  exact Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he
      · intro r hr; rcases List.mem_append.mp hr with h | h; exact w1 r h; exact w2 r h
  | .join u v, ⟨hua, hva, hne, pu, pv⟩ => by
      obtain ⟨l1, c1, a1, p1, w1⟩ := neutRows_accounting g isPin hpinB u pu
      obtain ⟨l2, c2, a2, p2, w2⟩ := neutRows_accounting g isPin hpinB v pv
      have htop : valR g (.join u v) = .top := Mk.join_ne_atoms _ _ hua hva hne
      cases hvu : valR g u with
      | bot | top => rw [hvu] at hua; cases hua
      | neut =>
          cases hvv : valR g v with
          | bot | top => rw [hvv] at hva; cases hva
          | neut => exact absurd (hvu.trans hvv.symm) hne
          | atom o s =>
              rw [hvu] at a1 p1; rw [hvv] at a2 p2
              unfold eB at l1 l2
              simp only [neutRows, hvu, hvv, htop, eB, eCls, aB, pinLeafCount, countNodes,
                isEBPair, isEClsPair, isABPair, indNat, List.length_append, List.length_singleton,
                List.countP_append, List.countP_singleton, sumNat_append, sumNat_cons, sumNat_nil,
                reduceCtorEq, Bool.false_eq_true, ite_true, ite_false] at l1 l2 a1 a2 p1 p2 ⊢
              refine ⟨by omega, fun i => by
                have ci1 := c1 i; have ci2 := c2 i
                simp only [eCls, countNodes, isEClsPair, indNat, Bool.false_eq_true, ite_true, ite_false] at ci1 ci2
                cases hd : decide (o.val = i.val) <;> simp only [hd, Bool.false_eq_true, ite_true, ite_false] <;> omega,
                by omega, by omega, fun r hr => ?_⟩
              rcases List.mem_append.mp hr with h | h
              · rcases List.mem_append.mp h with h' | h'; exact w1 r h'; exact w2 r h'
              · cases h with | head => exact eArmLits_props g u pu hvu | tail _ hc => cases hc
      | atom o s =>
          cases hvv : valR g v with
          | bot | top => rw [hvv] at hva; cases hva
          | neut =>
              rw [hvu] at a1 p1; rw [hvv] at a2 p2
              unfold eB at l1 l2
              simp only [neutRows, hvu, hvv, htop, eB, eCls, aB, pinLeafCount, countNodes,
                isEBPair, isEClsPair, isABPair, indNat, List.length_append, List.length_singleton,
                List.countP_append, List.countP_singleton, sumNat_append, sumNat_cons, sumNat_nil,
                reduceCtorEq, Bool.false_eq_true, ite_true, ite_false] at l1 l2 a1 a2 p1 p2 ⊢
              refine ⟨by omega, fun i => by
                have ci1 := c1 i; have ci2 := c2 i
                simp only [eCls, countNodes, isEClsPair, indNat, Bool.false_eq_true, ite_true, ite_false] at ci1 ci2
                cases hd : decide (o.val = i.val) <;> simp only [hd, Bool.false_eq_true, ite_true, ite_false] <;> omega,
                by omega, by omega, fun r hr => ?_⟩
              rcases List.mem_append.mp hr with h | h
              · rcases List.mem_append.mp h with h' | h'; exact w1 r h'; exact w2 r h'
              · cases h with | head => exact eArmLits_props g v pv hvv | tail _ hc => cases hc
          | atom o2 s2 =>
              rw [hvu] at a1 p1; rw [hvv] at a2 p2
              unfold eB at l1 l2
              simp only [neutRows, hvu, hvv, htop, eB, eCls, aB, pinLeafCount, countNodes,
                isEBPair, isEClsPair, isABPair, indNat, List.length_append, List.length_nil,
                List.countP_append, List.countP_nil, sumNat_append, sumNat_nil,
                reduceCtorEq, Bool.false_eq_true, ite_false] at l1 l2 a1 a2 p1 p2 ⊢
              refine ⟨by omega, fun i => by
                have ci1 := c1 i; have ci2 := c2 i
                simp only [eCls, countNodes, isEClsPair, indNat, Bool.false_eq_true, ite_true, ite_false] at ci1 ci2
                omega,
                by omega, by omega, fun r hr => ?_⟩
              rcases List.mem_append.mp hr with h | h
              · rcases List.mem_append.mp h with h' | h'; exact w1 r h'; exact w2 r h'
              · cases h

/-- Core value of a list of signed literals under `x : Word k n` (`.top` on `[]`). -/
def eCoreVal {k n : Nat} (x : Word k n) : List (Fin n × Bool) → Mk k
  | [] => .top
  | (v, f) :: rest => Mk.meet (Mk.invPBool f (embed x v)) (eCoreVal x rest)

theorem eCoreVal_append {k n : Nat} (x : Word k n) :
    (l1 l2 : List (Fin n × Bool)) → eCoreVal x (l1 ++ l2) = Mk.meet (eCoreVal x l1) (eCoreVal x l2)
  | [], _ => (Mk.meet_top_left _).symm
  | (_, _) :: rest, l2 => by simp only [List.cons_append, eCoreVal, eCoreVal_append x rest l2, Mk.meet_assoc]

theorem eCoreVal_ne_top {k n : Nat} (x : Word k n) :
    (l : List (Fin n × Bool)) → 1 ≤ l.length →
    Mk.isCarrierAtom (eCoreVal x l) ∨ eCoreVal x l = .bot
  | [], h => by cases h
  | [(v, f)], _ => by
      simp only [eCoreVal, Mk.meet_top_right, embed, ← embedAtom_invPBool]
      exact Or.inl (embedAtom_isCarrierAtom _)
  | (v, f) :: p :: rest, _ => by
      have ih := eCoreVal_ne_top x (p :: rest) (by simp)
      have ha : Mk.isCarrierAtom (Mk.invPBool f (embed x v)) := by
        rw [embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
      change (Mk.meet (Mk.invPBool f (embed x v)) (eCoreVal x (p :: rest))).isCarrierAtom ∨ Mk.meet (Mk.invPBool f (embed x v)) (eCoreVal x (p :: rest)) = Mk.bot
      rcases ih with hb | hb
      · by_cases he : Mk.invPBool f (embed x v) = eCoreVal x (p :: rest)
        · rw [he, Mk.meet_self]; exact Or.inl hb
        · exact Or.inr (Mk.meet_ne_atoms _ _ ha hb he)
      · rw [hb, Mk.meet_bot_right]; exact Or.inr rfl

theorem eCoreVal_eq_atom_iff {k n : Nat} (x : Word k n) (c : Mk k) (hc : Mk.isCarrierAtom c) :
    (l : List (Fin n × Bool)) → 1 ≤ l.length →
    (eCoreVal x l = c ↔ ∀ p ∈ l, Mk.invPBool p.2 (embed x p.1) = c)
  | [], h => by cases h
  | [(v, f)], _ => by
      simp only [eCoreVal, Mk.meet_top_right]
      exact ⟨(fun h p hp => by cases hp with | head => exact h | tail _ hc' => cases hc'),
        fun h => h (v, f) (List.Mem.head _)⟩
  | (v, f) :: p :: rest, _ => by
      have ih := eCoreVal_eq_atom_iff x c hc (p :: rest) (by simp)
      have ha : Mk.isCarrierAtom (Mk.invPBool f (embed x v)) := by
        rw [embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
      have hb := eCoreVal_ne_top x (p :: rest) (by simp)
      change Mk.meet (Mk.invPBool f (embed x v)) (eCoreVal x (p :: rest)) = c ↔ _
      constructor
      · intro hm
        have hboth : Mk.invPBool f (embed x v) = c ∧ eCoreVal x (p :: rest) = c := by
          rcases hb with hba | hbb
          · by_cases he : Mk.invPBool f (embed x v) = eCoreVal x (p :: rest)
            · rw [he, Mk.meet_self] at hm; exact ⟨he.trans hm, hm⟩
            · rw [Mk.meet_ne_atoms _ _ ha hba he] at hm; rw [← hm] at hc; cases hc
          · rw [hbb, Mk.meet_bot_right] at hm; rw [← hm] at hc; cases hc
        intro q hq
        cases hq with
        | head => exact hboth.1
        | tail _ hq' => exact ih.mp hboth.2 q hq'
      · intro hall
        rw [hall (v, f) (List.Mem.head _), ih.mpr (fun q hq => hall q (List.Mem.tail _ hq)), Mk.meet_self]

/-- A neutral row is defective under `x` when its core value is `.bot` or matches its partner. -/
def isDefective {k n : Nat} (x : Word k n) (r : NeutRow k n) : Bool :=
  decide (eCoreVal x r.2 = .bot ∨ eCoreVal x r.2 = .atom r.1.1 r.1.2)

private theorem defective_row_ind {k n : Nat} (g : Cell k n) (x : Word k n)
    (hxC : ∀ i, g.inB i = false → x i = g.rep i) :
    (s : NNFTerm n) → IsPruned g s →
    hasseDist (if valR g s = .neut then eCoreVal x (eArmLits g s) else valR g s) (evalNNF (embed x) s)
      ≤ (neutRows g s).countP (isDefective x)
  | .lit v f, _ => by
      simp only [neutRows, List.countP_nil]
      cases hB : g.inB v with
      | true =>
          have hn : valR g (.lit v f) = .neut := by
            simp [valR, evalNNF, embed, g.embed_inB_true hB, embedAtom, Mk.invPBool_neut]
          simp [hn, eArmLits, hB, eCoreVal, Mk.meet_top_right, evalNNF, hasseDist_refl]
      | false =>
          have hnn : Mk.invPBool f (embedAtom (g.rep v)) ≠ .neut := by
            cases hr : g.rep v with
            | none => simp [Cell.inB, hr] at hB
            | some ob => simp [valR, evalNNF, embed, hr, embedAtom, Mk.invPBool_atom]
          simp [hnn, valR, evalNNF, embed, hxC v hB, hasseDist_refl]
  | .meet u v, ⟨hnb, pu, pv⟩ => by
      have ihu := defective_row_ind g x hxC u pu
      have ihv := defective_row_ind g x hxC v pv
      simp only [neutRows, List.countP_append, eArmLits]
      let tu := if valR g u = .neut then eCoreVal x (eArmLits g u) else valR g u
      let tv := if valR g v = .neut then eCoreVal x (eArmLits g v) else valR g v
      have ht_eq : (if valR g (.meet u v) = .neut then
          eCoreVal x ((if valR g u = .neut then eArmLits g u else []) ++
                      (if valR g v = .neut then eArmLits g v else []))
          else valR g (.meet u v)) = Mk.meet tu tv := by
        have hvm : valR g (.meet u v) = Mk.meet (valR g u) (valR g v) := rfl
        dsimp only [tu, tv]; rw [hvm]
        cases hvu : valR g u with
        | bot => exact absurd hvu (isPruned_ne_bot pu)
        | neut =>
            cases hvv : valR g v with
            | bot => exact absurd hvv (isPruned_ne_bot pv)
            | neut => simp only [ite_true, Mk.meet_self, eCoreVal_append]
            | top => simp only [reduceCtorEq, ite_true, ite_false, Mk.meet_top_right, List.append_nil]
            | atom _ _ =>
                exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                exact Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)
        | top =>
            cases hvv : valR g v with
            | bot => exact absurd hvv (isPruned_ne_bot pv)
            | neut => simp only [reduceCtorEq, ite_true, ite_false, Mk.meet_top_left, List.nil_append]
            | top | atom _ _ => simp only [reduceCtorEq, ite_false, Mk.meet_top_left]
        | atom o1 s1 =>
            cases hvv : valR g v with
            | bot => exact absurd hvv (isPruned_ne_bot pv)
            | neut =>
                exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                exact Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)
            | top => simp only [reduceCtorEq, ite_false, Mk.meet_top_right]
            | atom o2 s2 =>
                by_cases he : Mk.atom o1 s1 = .atom o2 s2
                · rw [he]; simp only [reduceCtorEq, ite_false, Mk.meet_self]
                · exfalso; apply hnb; simp only [valR, evalNNF] at hvu hvv ⊢; rw [hvu, hvv]
                  exact Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he
      rw [ht_eq]; simp only [evalNNF]
      have hs := hasseDist_subadd_meet tu (evalNNF (embed x) u) tv (evalNNF (embed x) v)
      dsimp only [tu, tv] at hs ⊢; omega
  | .join u v, ⟨hua, hva, hne, pu, pv⟩ => by
      have ihu := defective_row_ind g x hxC u pu
      have ihv := defective_row_ind g x hxC v pv
      have htop : valR g (.join u v) = .top := Mk.join_ne_atoms _ _ hua hva hne
      have hjoin_neut : ∀ (c : Mk k) (o : Fin k) (s : Bool),
          (Mk.isCarrierAtom c ∨ c = .bot) →
          hasseDist .top (Mk.join c (.atom o s)) ≤
            if decide (c = .bot ∨ c = .atom o s) then 1 else 0 := by
        intro c o s hc
        by_cases hd : c = .bot ∨ c = .atom o s
        · simp only [hd, decide_true, ite_true]
          rcases hd with rfl | rfl
          · rw [Mk.join_bot_left]; exact Nat.le_refl _
          · rw [Mk.join_self]; exact Nat.le_refl _
        · simp only [hd, decide_false, ite_false]
          rcases hc with hca | hcb
          · rw [Mk.join_ne_atoms c (.atom o s) hca trivial (fun h => hd (Or.inr h)), hasseDist_refl]; exact Nat.zero_le _
          · exact absurd (Or.inl hcb) hd
      simp only [htop, reduceCtorEq, ite_false, evalNNF, neutRows, List.countP_append]
      cases hvu : valR g u with
      | bot | top => rw [hvu] at hua; cases hua
      | neut =>
          cases hvv : valR g v with
          | bot | top => rw [hvv] at hva; cases hva
          | neut => exact absurd (hvu.trans hvv.symm) hne
          | atom o s =>
              rw [hvu] at ihu; rw [hvv] at ihv; simp only [reduceCtorEq, ite_true, ite_false] at ihu ihv
              have hc := eCoreVal_ne_top x (eArmLits g u) (eArmLits_props g u pu hvu).1
              have h1 := hjoin_neut (eCoreVal x (eArmLits g u)) o s hc
              have htri := hasseDist_triangle .top
                (Mk.join (eCoreVal x (eArmLits g u)) (.atom o s))
                (Mk.join (evalNNF (embed x) u) (evalNNF (embed x) v))
              have hsub := hasseDist_subadd_join
                (eCoreVal x (eArmLits g u)) (evalNNF (embed x) u)
                (.atom o s) (evalNNF (embed x) v)
              simp only [List.countP_singleton, isDefective]
              by_cases hd : eCoreVal x (eArmLits g u) = Mk.bot ∨ eCoreVal x (eArmLits g u) = Mk.atom o s <;>
                simp only [hd, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      | atom o s =>
          cases hvv : valR g v with
          | bot | top => rw [hvv] at hva; cases hva
          | neut =>
              rw [hvu] at ihu; rw [hvv] at ihv; simp only [reduceCtorEq, ite_false, ite_true] at ihu ihv
              have hc := eCoreVal_ne_top x (eArmLits g v) (eArmLits_props g v pv hvv).1
              have h1 := hjoin_neut (eCoreVal x (eArmLits g v)) o s hc
              rw [Mk.join_comm] at h1
              have htri := hasseDist_triangle .top
                (Mk.join (.atom o s) (eCoreVal x (eArmLits g v)))
                (Mk.join (evalNNF (embed x) u) (evalNNF (embed x) v))
              have hsub := hasseDist_subadd_join
                (.atom o s) (evalNNF (embed x) u)
                (eCoreVal x (eArmLits g v)) (evalNNF (embed x) v)
              simp only [List.countP_singleton, isDefective]
              by_cases hd : eCoreVal x (eArmLits g v) = Mk.bot ∨ eCoreVal x (eArmLits g v) = Mk.atom o s <;>
                simp only [hd, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
          | atom o2 s2 =>
              rw [hvu] at ihu; rw [hvv] at ihv; simp only [reduceCtorEq, ite_false] at ihu ihv
              rw [hvu, hvv] at hne
              have hsub := hasseDist_subadd_join
                (.atom o s) (evalNNF (embed x) u) (.atom o2 s2) (evalNNF (embed x) v)
              rw [Mk.join_ne_atoms (.atom o s) (.atom o2 s2) trivial trivial hne] at hsub
              simp only [List.countP_nil]; omega

/-- **Lemma C3 (Defective-Row Inequality)**: for any word `x` agreeing with `g.rep` on `C`,
    `hasseDist .top (evalNNF (embed x) s) ≤ (neutRows g s).countP (isDefective x)`. -/
theorem defective_row_inequality {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hp : IsPruned g s) (htop : valR g s = .top) (x : Word k n)
    (hxC : ∀ i, g.inB i = false → x i = g.rep i) :
    hasseDist .top (evalNNF (embed x) s) ≤ (neutRows g s).countP (isDefective x) := by
  have h := defective_row_ind g x hxC s hp
  rwa [htop, if_neg (by intro hc; cases hc)] at h

/-- **PinUF**: Signed union-find with optional pinned (`bad`) vertices (for `e`-constants and
    frustrated cycles). Each inserted edge reduces `goodRoots` by at most `1`. -/
structure PinUF (n : Nat) where
  comp : Fin n → Fin n
  sgn  : Fin n → Bool
  bad  : Fin n → Bool

def PinUF.init {n : Nat} (isPin : Fin n → Bool) : PinUF n where
  comp := id
  sgn  := fun _ => false
  bad  := isPin

def PinUF.insert {n : Nat} (st : PinUF n) (e : Fin n × Fin n × Bool) : PinUF n :=
  let (u, v, flip) := e
  let cu := st.comp u
  let cv := st.comp v
  if cu = cv then
    if xor (st.sgn u) (st.sgn v) = flip then st
    else { st with bad := fun r => st.bad r || decide (r = cu) }
  else
    let delta := xor (xor (st.sgn u) (st.sgn v)) flip
    { comp := fun w => if st.comp w = cu then cv else st.comp w
      sgn  := fun w => if st.comp w = cu then xor (st.sgn w) delta else st.sgn w
      bad  := fun r => if r = cv then st.bad cu || st.bad cv else st.bad r }

def PinUF.goodRoots {n : Nat} (inB : Fin n → Bool) (st : PinUF n) : Nat :=
  (List.finRange n).countP (fun v => inB v && decide (st.comp v = v) && !st.bad v)

def PinUFInv {n : Nat} (inB isPin : Fin n → Bool)
    (edges : List (Fin n × Fin n × Bool)) (st : PinUF n) : Prop :=
  (∀ v, st.comp (st.comp v) = st.comp v) ∧
  (∀ v, inB v = false → st.comp v = v) ∧
  (∀ v, inB v = true → inB (st.comp v) = true) ∧
  (∀ v, isPin v = true → st.bad (st.comp v) = true) ∧
  (∀ e ∈ edges, st.comp e.1 = st.comp e.2.1 ∧
    (st.bad (st.comp e.1) = false → xor (st.sgn e.1) (st.sgn e.2.1) = e.2.2))

private theorem countP_drop_at_most_one {α : Type} [DecidableEq α] (p q : α → Bool) (c : α) :
    (l : List α) → l.Nodup →
    (∀ a ∈ l, a ≠ c → p a = true → q a = true) →
    l.countP p ≤ l.countP q + 1
  | [], _, _ => Nat.zero_le 1
  | a :: as, hnd, himp => by
      obtain ⟨hna, hnda⟩ := List.nodup_cons.mp hnd
      by_cases hac : a = c
      · subst hac
        have hle : as.countP p ≤ as.countP q :=
          countP_le_of_imp p q as (fun b hb hpb => himp b (List.Mem.tail _ hb) (fun he => hna (he ▸ hb)) hpb)
        simp only [List.countP_cons]; cases p a <;> cases q a <;> simp <;> omega
      · have ih := countP_drop_at_most_one p q c as hnda (fun b hb => himp b (List.Mem.tail _ hb))
        simp only [List.countP_cons]
        cases hpa : p a with
        | false => cases q a <;> simp <;> omega
        | true => rw [himp a (List.Mem.head _) hac hpa]; simp; omega

private theorem pinUF_insert_spec {n : Nat} (inB isPin : Fin n → Bool)
    (edges : List (Fin n × Fin n × Bool)) (st : PinUF n)
    (hinv : PinUFInv inB isPin edges st) (e : Fin n × Fin n × Bool)
    (huB : inB e.1 = true) (hvB : inB e.2.1 = true) :
    PinUFInv inB isPin (e :: edges) (st.insert e) ∧
    st.goodRoots inB ≤ (st.insert e).goodRoots inB + 1 := by
  obtain ⟨hid, hout, hin, hpin, hed⟩ := hinv
  rcases e with ⟨u, v, flip⟩
  dsimp only at huB hvB
  unfold PinUF.insert
  by_cases hcc : st.comp u = st.comp v
  · simp only [hcc, ite_true]
    by_cases hsg : xor (st.sgn u) (st.sgn v) = flip
    · simp only [hsg, ite_true]
      refine ⟨⟨hid, hout, hin, hpin, fun f hf => ?_⟩, Nat.le_succ _⟩
      cases hf with
      | head => exact ⟨hcc, fun _ => hsg⟩
      | tail _ hm => exact hed f hm
    · simp only [hsg, ite_false]
      refine ⟨⟨hid, hout, hin, fun w hw => by simp [hpin w hw], fun f hf => ?_⟩, ?_⟩
      · cases hf with
        | head => exact ⟨hcc, fun hb => by simp [hcc] at hb⟩
        | tail _ hm =>
            obtain ⟨he1, he2⟩ := hed f hm
            exact ⟨he1, fun hb => he2 (by cases h : st.bad (st.comp f.1) <;> simp [h] at hb ⊢)⟩
      · apply countP_drop_at_most_one _ _ (st.comp u) _ (List.nodup_finRange n)
        intro a _ hne hp; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp ⊢
        simp [hp.1.1, hp.1.2, hp.2, hne, ← hcc]
  · simp only [hcc, ite_false]
    have hcu_idem := hid u; have hcv_idem := hid v
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro w; by_cases hw : st.comp w = st.comp u
      · simp [hw, hcv_idem, Ne.symm hcc]
      · simp [hw, hid w]
    · intro w hw
      have hww := hout w hw
      have hne : w ≠ st.comp u := fun h => by
        have := hin u huB; rw [← h, hw] at this; cases this
      simp [hww, hne]
    · intro w hw; by_cases hwu : st.comp w = st.comp u
      · simp [hwu, hin v hvB]
      · simp [hwu, hin w hw]
    · intro w hw
      have hbw := hpin w hw
      by_cases hwu : st.comp w = st.comp u
      · rw [hwu] at hbw; simp [hwu, hbw]
      · by_cases hwv : st.comp w = st.comp v
        · rw [hwv] at hbw; simp [hwu, hwv, hbw]
        · simp [hwu, hwv, hbw]
    · intro f hf
      cases hf with
      | head =>
          dsimp only; simp only [ite_true, Ne.symm hcc, ite_false]
          refine ⟨trivial, fun _ => ?_⟩
          cases st.sgn u <;> cases st.sgn v <;> cases flip <;> rfl
      | tail _ hm =>
          obtain ⟨he1, he2⟩ := hed f hm
          dsimp only; rw [← he1]
          by_cases hfu : st.comp f.1 = st.comp u
          · simp only [hfu, ite_true]
            refine ⟨trivial, fun hb => ?_⟩
            have hbu : st.bad (st.comp f.1) = false := by
              rw [hfu]; cases h : st.bad (st.comp u) <;> simp [h] at hb ⊢
            have hs := he2 hbu
            cases h1 : st.sgn f.1 <;> cases h2 : st.sgn f.2.1 <;> cases h3 : f.2.2 <;>
              cases h4 : xor (xor (st.sgn u) (st.sgn v)) flip <;> simp_all
          · simp only [hfu, ite_false]
            refine ⟨trivial, fun hb => he2 ?_⟩
            by_cases hfv : st.comp f.1 = st.comp v
            · rw [hfv] at hb ⊢; simp only [ite_true] at hb
              cases h : st.bad (st.comp v) <;> simp [h] at hb ⊢
            · simp only [hfv, ite_false] at hb; exact hb
    · by_cases hbu : st.bad (st.comp u) = false
      · apply countP_drop_at_most_one _ _ (st.comp u) _ (List.nodup_finRange n)
        intro a _ hne hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp ⊢
        obtain ⟨⟨haB, har⟩, hab⟩ := hp
        rw [har, if_neg hne]
        refine ⟨⟨haB, rfl⟩, ?_⟩
        by_cases hav : a = st.comp v
        · subst hav; simp [hbu, hab]
        · simp [hav, hab]
      · have hbuT : st.bad (st.comp u) = true := by cases h : st.bad (st.comp u) <;> simp [h] at hbu ⊢
        apply countP_drop_at_most_one _ _ (st.comp v) _ (List.nodup_finRange n)
        intro a _ hne hp
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp ⊢
        obtain ⟨⟨haB, har⟩, hab⟩ := hp
        have hneu : a ≠ st.comp u := fun h => by rw [h, hbuT] at hab; cases hab
        rw [har, if_neg hneu, if_neg hne]
        exact ⟨⟨haB, rfl⟩, hab⟩

def PinUF.build {n : Nat} (isPin : Fin n → Bool) : List (Fin n × Fin n × Bool) → PinUF n
  | [] => PinUF.init isPin
  | e :: es => (PinUF.build isPin es).insert e

theorem pinUF_build_spec {n : Nat} (inB isPin : Fin n → Bool) :
    (edges : List (Fin n × Fin n × Bool)) →
    (∀ e ∈ edges, inB e.1 = true ∧ inB e.2.1 = true) →
    PinUFInv inB isPin edges (PinUF.build isPin edges) ∧
    (List.finRange n).countP (fun v => inB v && !isPin v) ≤
      (PinUF.build isPin edges).goodRoots inB + edges.length
  | [], _ => ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ h => by cases h⟩,
      by simp [PinUF.build, PinUF.init, PinUF.goodRoots]⟩
  | e :: es, hall => by
      obtain ⟨hinv, hcnt⟩ := pinUF_build_spec inB isPin es (fun f hf => hall f (List.Mem.tail _ hf))
      obtain ⟨hu, hv⟩ := hall e (List.Mem.head _)
      obtain ⟨hinv', hdrop⟩ := pinUF_insert_spec inB isPin es _ hinv e hu hv
      exact ⟨hinv', by simp only [PinUF.build, List.length_cons]; omega⟩

/-- Extract `|l| - 1` spanning-star signed equality edges from a literal list. -/
def rowEdges {n : Nat} : List (Fin n × Bool) → List (Fin n × Fin n × Bool)
  | [] => []
  | (v0, f0) :: rest => rest.map (fun p => (v0, p.1, xor f0 p.2))

def allRowEdges {α : Type} {n : Nat} : List (α × List (Fin n × Bool)) → List (Fin n × Fin n × Bool)
  | [] => []
  | r :: rs => rowEdges r.2 ++ allRowEdges rs

theorem allRowEdges_length {α : Type} {n : Nat} :
    (rs : List (α × List (Fin n × Bool))) →
    (allRowEdges rs).length = sumNat (fun r => r.2.length - 1) rs
  | [] => rfl
  | r :: rs => by
      simp only [allRowEdges, List.length_append, sumNat, allRowEdges_length rs]
      cases r.2 <;> simp [rowEdges]

theorem allRowEdges_mem {α : Type} {n : Nat} :
    (rs : List (α × List (Fin n × Bool))) → (r : α × List (Fin n × Bool)) → r ∈ rs →
    ∀ e ∈ rowEdges r.2, e ∈ allRowEdges rs
  | [], _, h, _, _ => by cases h
  | a :: as, r, hr, e, he => by
      simp only [allRowEdges, List.mem_append]
      cases hr with
      | head => exact Or.inl he
      | tail _ hm => exact Or.inr (allRowEdges_mem as r hm e he)

theorem allRowEdges_inB {α : Type} {n : Nat} (inB : Fin n → Bool)
    (rs : List (α × List (Fin n × Bool)))
    (hw : ∀ r ∈ rs, ∀ p ∈ r.2, inB p.1 = true) :
    ∀ e ∈ allRowEdges rs, inB e.1 = true ∧ inB e.2.1 = true := by
  induction rs with
  | nil => intro _ h; cases h
  | cons a as ih =>
      intro e he; simp only [allRowEdges, List.mem_append] at he
      rcases he with h1 | h2
      · cases ha : a.2 with
        | nil => rw [ha] at h1; cases h1
        | cons p0 ps =>
            rw [ha] at h1; rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
            exact ⟨hw a (List.Mem.head _) p0 (by rw [ha]; exact List.Mem.head _),
                   hw a (List.Mem.head _) p (by rw [ha]; exact List.Mem.tail _ hp)⟩
      · exact ih (fun r hr => hw r (List.Mem.tail _ hr)) e h2

/-- Evaluate a row under a single-component `PinUF` assignment `r ↦ atom o flip`. -/
theorem eCoreVal_of_pinUF_row {k n : Nat} (inB isPin : Fin n → Bool)
    (edges : List (Fin n × Fin n × Bool)) (st : PinUF n)
    (hinv : PinUFInv inB isPin edges st)
    (r : Fin n) (hrB : inB r = true) (hrBad : st.bad r = false)
    (o : Fin k) (flip : Bool) (base : Word k n)
    (hbase : ∀ v, inB v = true → base v = none)
    (p0 : Fin n × Bool) (ps : List (Fin n × Bool))
    (hpB : ∀ p ∈ p0 :: ps, inB p.1 = true)
    (hed : ∀ e ∈ rowEdges (p0 :: ps), e ∈ edges) :
    let x : Word k n := fun w => if st.comp w = r then some (o, xor (st.sgn w) flip) else base w
    eCoreVal x (p0 :: ps) =
      if st.comp p0.1 = r then .atom o (xor (xor (st.sgn p0.1) flip) p0.2) else .neut := by
  intro x
  have hsame : ∀ p ∈ p0 :: ps, st.comp p0.1 = st.comp p.1 ∧
      (st.bad (st.comp p0.1) = false → xor (st.sgn p0.1) (st.sgn p.1) = xor p0.2 p.2) := by
    intro p hp; cases hp with
    | head => exact ⟨rfl, fun _ => by cases st.sgn p0.1 <;> cases p0.2 <;> rfl⟩
    | tail _ hm => exact hinv.2.2.2.2 _ (hed _ (List.mem_map.mpr ⟨p, hm, rfl⟩))
  by_cases hc : st.comp p0.1 = r
  · simp only [hc, ite_true]
    rw [eCoreVal_eq_atom_iff x (Mk.atom o _) trivial (p0 :: ps) (by simp)]
    intro p hp; obtain ⟨hcp, hsp⟩ := hsame p hp
    have hsg := hsp (hc ▸ hrBad)
    simp only [embed, x, ← hcp, hc, ite_true, embedAtom, Mk.invPBool_atom]
    congr 1; cases h1 : st.sgn p0.1 <;> cases h2 : st.sgn p.1 <;> cases h3 : p0.2 <;> cases h4 : p.2 <;> cases h5 : flip <;> simp_all
  · simp only [hc, ite_false]
    rw [eCoreVal_eq_atom_iff x .neut trivial (p0 :: ps) (by simp)]
    intro p hp; obtain ⟨hcp, _⟩ := hsame p hp
    simp only [embed, x, ← hcp, hc, ite_false, hbase p.1 (hpB p hp), embedAtom, Mk.invPBool_neut]

private theorem deleteOne_spec {α : Type} :
    (i : Nat) → (l : List α) → (hi : i < l.length) →
    ∃ l' : List α, l'.length + 1 = l.length ∧
      (∀ x ∈ l', x ∈ l) ∧
      (∀ f : α → Nat, sumNat f l' + f (l[i]'hi) = sumNat f l) ∧
      (∀ p : α → Bool, l.countP p ≤ l'.countP p + (if p (l[i]'hi) then 1 else 0))
  | _, [], hi => by cases hi
  | 0, a :: as, _ =>
      ⟨as, rfl, fun _ h => List.Mem.tail _ h,
        fun f => Nat.add_comm _ _, fun p => by simp only [List.countP_cons, List.getElem_cons_zero]; exact Nat.le_refl _⟩
  | i + 1, a :: as, hi => by
      obtain ⟨l', hl, hm, hs, hc⟩ := deleteOne_spec i as (Nat.lt_of_succ_lt_succ hi)
      refine ⟨a :: l', by simp only [List.length_cons]; omega,
        fun x hx => by cases hx with | head => exact List.Mem.head _ | tail _ h => exact List.Mem.tail _ (hm x h),
        fun f => by have := hs f; simp only [sumNat, List.getElem_cons_succ]; omega,
        fun p => by have := hc p; simp only [List.countP_cons, List.getElem_cons_succ]; cases p a <;> simp <;> omega⟩

/-- **Abstract two-defect row lemma** (shared by Lemmas C4, C5, Theorem E, and Theorem H):
    for any list of nonempty `B`-rows `rows` whose defect count is `≥ 2` on every non-neutral
    `B`-assignment fixing `isPin` to `e` (where `h = |B \ Pin|`), each variable in `B \ Pin`
    occurs in `≥ 2` rows (so `s_var ≥ 2h`), and `PinUF` deletion/counting bounds hold. -/
theorem rows_defective_bounds {k n : Nat} (inB isPin : Fin n → Bool)
    (hk : 1 ≤ k) (rows : List (NeutRow k n))
    (hw : ∀ r ∈ rows, 1 ≤ r.2.length ∧ ∀ p ∈ r.2, inB p.1 = true)
    (hpinB : ∀ v, isPin v = true → inB v = true)
    (hdef : ∀ x : Word k n, (∀ v, isPin v = true → x v = none) →
      (∃ v, inB v = true ∧ x v ≠ none) → 2 ≤ rows.countP (isDefective x)) :
    let h := (List.finRange n).countP (fun v => inB v && !isPin v)
    let A := sumNat (fun r => r.2.length - 1) rows
    (∀ v, inB v = true → isPin v = false →
      2 ≤ rows.countP (fun r => r.2.any (fun p => decide (p.1 = v)))) ∧
    2 * h ≤ sumNat (fun r => r.2.countP (fun p => !isPin p.1)) rows ∧
    (∀ i (hi : i < rows.length),
      (∃ o : Fin k, rows.countP (fun r => decide (r.1.1 = o)) ≤ 1) →
      h + ((rows[i]'hi).2.length - 1) ≤ A) ∧
    (A < h → 4 * k * (h - A) ≤ rows.length) := by
  intro h A
  let _ : BEq (Fin n) := ⟨fun a b => decide (a.val = b.val)⟩
  have _ : LawfulBEq (Fin n) := { eq_of_beq := fun h => Fin.ext (of_decide_eq_true h), rfl := decide_eq_true rfl }
  have hcov : ∀ v, inB v = true → isPin v = false →
      2 ≤ rows.countP (fun r => r.2.any (fun p => decide (p.1 = v))) := by
    intro v hvB hvp
    let x : Word k n := fun w => if w = v then some (⟨0, hk⟩, false) else none
    have h2 := hdef x (fun w hw => by
        have hne : w ≠ v := fun he => by subst he; rw [hvp] at hw; cases hw
        simp [x, hne])
      ⟨v, hvB, by simp [x]⟩
    refine Nat.le_trans h2 (countP_le_of_imp _ _ rows (fun r hr hdr => ?_))
    by_cases ha : r.2.any (fun p => decide (p.1 = v)) = true
    · exact ha
    · exfalso
      have he : eCoreVal x r.2 = .neut := by
        rw [eCoreVal_eq_atom_iff x .neut trivial r.2 (hw r hr).1]
        intro p hp
        have hne : p.1 ≠ v := fun heq => ha (List.any_eq_true.mpr ⟨p, hp, decide_eq_true heq⟩)
        simp [embed, x, hne, embedAtom, Mk.invPBool_neut]
      simp only [isDefective, he, decide_eq_true_eq] at hdr
      rcases hdr with hc | hc <;> cases hc
  have hsvar : 2 * h ≤ sumNat (fun r => r.2.countP (fun p => !isPin p.1)) rows := by
    have h1 : 2 * h ≤ sumNat (fun v => if inB v && !isPin v then
        rows.countP (fun r => r.2.any (fun p => decide (p.1 = v))) else 0) (List.finRange n) := by
      rw [show 2 * h = sumNat (fun v => if inB v && !isPin v then 2 else 0) (List.finRange n) by
        dsimp only [h]; rw [countP_eq_sumNat, ← sumNat_mul_left]
        apply sumNat_congr; intro v _; cases inB v && !isPin v <;> simp]
      apply sumNat_le; intro v _
      cases hB : inB v <;> cases hP : isPin v <;> simp [hB, hP]
      exact hcov v hB hP
    have h2 : sumNat (fun v => if inB v && !isPin v then
        rows.countP (fun r => r.2.any (fun p => decide (p.1 = v))) else 0) (List.finRange n) ≤
        sumNat (fun r => r.2.countP (fun p => !isPin p.1)) rows := by
      have hsw : sumNat (fun v => if inB v && !isPin v then
          rows.countP (fun r => r.2.any (fun p => decide (p.1 = v))) else 0) (List.finRange n) =
          sumNat (fun r => sumNat (fun v => if inB v && !isPin v && r.2.any (fun p => decide (p.1 = v)) then 1 else 0) (List.finRange n)) rows := by
        rw [sumNat_swap]; apply sumNat_congr; intro v _
        rw [countP_eq_sumNat]
        cases inB v && !isPin v
        · simp [sumNat_const]
        · simp
      rw [hsw]; apply sumNat_le; intro r hr
      have hle_row : ∀ l : List (Fin n × Bool),
          sumNat (fun v => if inB v && !isPin v && l.any (fun p => decide (p.1 = v)) then 1 else 0) (List.finRange n) ≤
          l.countP (fun p => !isPin p.1) := by
        intro l; induction l with
        | nil => simp [sumNat_const]
        | cons p ps ih =>
            have hstep : sumNat (fun v => if inB v && !isPin v && (p :: ps).any (fun q => decide (q.1 = v)) then 1 else 0) (List.finRange n) ≤
                sumNat (fun v => (if inB v && !isPin v && ps.any (fun q => decide (q.1 = v)) then 1 else 0) +
                  (if v = p.1 && !isPin p.1 then 1 else 0)) (List.finRange n) := by
              apply sumNat_le; intro v _
              by_cases hv : v = p.1
              · subst hv; simp only [List.any_cons, decide_true, Bool.true_or, Bool.and_true, ite_true]; split <;> split <;> simp_all
              · simp [hv, Ne.symm hv]
            rw [sumNat_add] at hstep
            have hit : sumNat (fun v => if v = p.1 && !isPin p.1 then 1 else 0) (List.finRange n) =
                if !isPin p.1 then 1 else 0 := by
              cases hpp : !isPin p.1
              · simp [sumNat_const]
              · simp only [Bool.and_true, decide_eq_true_eq]
                rw [sumNat_ite_eq p.1 1 _ (List.nodup_finRange n), if_pos (List.mem_finRange p.1), ite_true]
            simp only [List.countP_cons]; omega
      exact hle_row r.2
    exact Nat.le_trans h1 h2
  refine ⟨hcov, hsvar, ?_, ?_⟩
  · intro i hi ⟨o, ho1⟩
    by_cases hlt : A < h + ((rows[i]'hi).2.length - 1)
    · exfalso
      obtain ⟨rs', _, hsub, hsum, hcnt⟩ := deleteOne_spec i rows hi
      let edges := allRowEdges rs'
      have hed_len : edges.length = sumNat (fun r => r.2.length - 1) rs' := allRowEdges_length rs'
      have hss := hsum (fun r => r.2.length - 1)
      have hedB := allRowEdges_inB inB rs' (fun r hr => (hw r (hsub r hr)).2)
      obtain ⟨hinv, hgr⟩ := pinUF_build_spec inB isPin edges hedB
      let st := PinUF.build isPin edges
      have hpos : 0 < st.goodRoots inB := by dsimp only [st, A] at hgr hlt ⊢; omega
      obtain ⟨r, _, hrp⟩ := (countP_pos_iff_exists _ _).mp hpos
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrp
      obtain ⟨⟨hrB, hrr⟩, hrBad⟩ := hrp
      have hdef_at : ∀ flip : Bool, ∃ row ∈ rs',
          isDefective (fun w : Fin n => if st.comp w = r then some (o, xor (st.sgn w) flip) else none) row = true := by
        intro flip
        let x : Word k n := fun w => if st.comp w = r then some (o, xor (st.sgn w) flip) else none
        have h2 := hdef x
          (fun w hw => by
            have hne : st.comp w ≠ r := fun he => by
              have := hinv.2.2.2.1 w hw; rw [he, hrBad] at this; cases this
            simp [x, hne])
          ⟨r, hrB, by simp [x, hrr]⟩
        have hc := hcnt (isDefective x)
        have hpos' : 0 < rs'.countP (isDefective x) := by
          cases hd' : isDefective x (rows[i]'hi) <;> simp [hd'] at hc <;> omega
        exact (countP_pos_iff_exists _ _).mp hpos'
      obtain ⟨rowF, hrowF, hdF⟩ := hdef_at false
      obtain ⟨rowT, hrowT, hdT⟩ := hdef_at true
      have hrow_info : ∀ (flip : Bool) (row : NeutRow k n), row ∈ rs' →
          isDefective (fun w : Fin n => if st.comp w = r then some (o, xor (st.sgn w) flip) else none) row = true →
          ∃ p0 : Fin n × Bool, ∃ ps, row.2 = p0 :: ps ∧ st.comp p0.1 = r ∧
            row.1 = (o, xor (xor (st.sgn p0.1) flip) p0.2) := by
        intro flip row hrm hdm
        cases hl : row.2 with
        | nil => have := (hw row (hsub row hrm)).1; rw [hl] at this; cases this
        | cons p0 ps =>
            have hev := eCoreVal_of_pinUF_row inB isPin edges st hinv r hrB hrBad o flip (fun _ => none)
              (fun _ _ => rfl) p0 ps (fun p hp => (hw row (hsub row hrm)).2 p (hl ▸ hp))
              (allRowEdges_mem rs' row hrm |> fun f e he => f e (hl ▸ he))
            simp only [isDefective, hl, hev, decide_eq_true_eq] at hdm
            by_cases hc : st.comp p0.1 = r
            · simp only [hc, ite_true] at hdm
              rcases hdm with hb | he
              · cases hb
              · injection he with eo es; exact ⟨p0, ps, rfl, hc, Prod.ext eo.symm es.symm⟩
            · simp only [hc, ite_false] at hdm; rcases hdm with hb | hb <;> cases hb
      obtain ⟨pF, psF, hlF, _, hr1F⟩ := hrow_info false rowF hrowF hdF
      obtain ⟨pT, psT, hlT, _, hr1T⟩ := hrow_info true rowT hrowT hdT
      have hne_row : rowF ≠ rowT := by
        intro he; subst he
        rw [hlF] at hlT; injection hlT with ep _; subst ep
        rw [hr1F] at hr1T; injection hr1T with _ es
        cases h1 : st.sgn pF.1 <;> cases h2 : pF.2 <;> simp [h1, h2] at es
      have hge2_rs' : 2 ≤ rs'.countP (fun row => decide (row.1.1 = o)) := by
        have hgo : ∀ (a b : NeutRow k n) (l : List (NeutRow k n)),
            a ∈ l → b ∈ l → a ≠ b → a.1.1 = o → b.1.1 = o →
            2 ≤ l.countP (fun row => decide (row.1.1 = o)) := by
          intro a b l; induction l with
          | nil => intro ha; cases ha
          | cons u us ih =>
              intro ha hb hab hao hbo; simp only [List.countP_cons]
              cases ha with
              | head => cases hb with
                | head => exact absurd rfl hab
                | tail _ hbu =>
                    simp only [hao, decide_true, ite_true]
                    have := (countP_pos_iff_exists (fun row : NeutRow k n => decide (row.1.1 = o)) us).mpr ⟨b, hbu, decide_eq_true hbo⟩
                    omega
              | tail _ hau => cases hb with
                | head =>
                    simp only [hbo, decide_true, ite_true]
                    have := (countP_pos_iff_exists (fun row : NeutRow k n => decide (row.1.1 = o)) us).mpr ⟨a, hau, decide_eq_true hao⟩
                    omega
                | tail _ hbu =>
                    have := ih hau hbu hab hao hbo
                    cases hu : decide (u.1.1 = o) <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
        exact hgo rowF rowT rs' hrowF hrowT hne_row (congrArg Prod.fst hr1F) (congrArg Prod.fst hr1T)
      have hle_orig : rs'.countP (fun row => decide (row.1.1 = o)) ≤ rows.countP (fun row => decide (row.1.1 = o)) := by
        have hs1 := hsum (fun row => if decide (row.1.1 = o) then 1 else 0)
        rw [countP_eq_sumNat, countP_eq_sumNat]; omega
      omega
    · omega
  · intro _
    let edges := allRowEdges rows
    have hed_len : edges.length = A := allRowEdges_length rows
    obtain ⟨hinv, hgr⟩ := pinUF_build_spec inB isPin edges (allRowEdges_inB inB rows (fun r hr => (hw r hr).2))
    let st := PinUF.build isPin edges
    let isGood : Fin n → Bool := fun v => inB v && decide (st.comp v = v) && !st.bad v
    let rowMatch (row : NeutRow k n) (r : Fin n) (o : Fin k) (flip : Bool) : Nat :=
      match row.2 with
      | [] => 0
      | (v0, f0) :: _ =>
          if st.comp v0 = r ∧ row.1.1 = o ∧ row.1.2 = xor (xor (st.sgn v0) flip) f0 then 1 else 0
    let fRow (row : NeutRow k n) (r : Fin n) : Nat :=
      sumNat (fun o => rowMatch row r o false + rowMatch row r o true) (List.finRange k)
    have hlow : ∀ r : Fin n, isGood r = true → 4 * k ≤ sumNat (fun row => fRow row r) rows := by
      intro r hr
      simp only [isGood, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hr
      obtain ⟨⟨hrB, hrr⟩, hrBad⟩ := hr
      have hflip : ∀ (o : Fin k) (flip : Bool), 2 ≤ sumNat (fun row => rowMatch row r o flip) rows := by
        intro o flip
        let x : Word k n := fun w => if st.comp w = r then some (o, xor (st.sgn w) flip) else none
        have h2 := hdef x
          (fun w hw => by
            have hne : st.comp w ≠ r := fun he => by
              have := hinv.2.2.2.1 w hw; rw [he, hrBad] at this; cases this
            simp [x, hne])
          ⟨r, hrB, by simp [x, hrr]⟩
        rw [countP_eq_sumNat] at h2
        refine Nat.le_trans h2 (sumNat_le _ _ rows (fun row hrm => ?_))
        cases hd : isDefective x row with
        | false => exact Nat.zero_le _
        | true =>
            cases hl : row.2 with
            | nil => exfalso; have := (hw row hrm).1; rw [hl] at this; cases this
            | cons p0 ps =>
                have hev := eCoreVal_of_pinUF_row inB isPin edges st hinv r hrB hrBad o flip (fun _ => none)
                  (fun _ _ => rfl) p0 ps (fun p hp => (hw row hrm).2 p (hl ▸ hp))
                  (allRowEdges_mem rows row hrm |> fun f e he => f e (hl ▸ he))
                dsimp only [isDefective] at hd; rw [hl, hev] at hd
                by_cases hc : st.comp p0.1 = r
                · rw [if_pos hc, decide_eq_true_eq] at hd
                  rcases hd with hb | he
                  · cases hb
                  · injection he with eo es
                    simp only [ite_true, rowMatch, hl, hc, eo.symm, es.symm, and_self, Nat.le_refl]
                · rw [if_neg hc, decide_eq_true_eq] at hd
                  rcases hd with hb | hb <;> cases hb
      have hsw : sumNat (fun row => fRow row r) rows =
          sumNat (fun o => sumNat (fun row => rowMatch row r o false + rowMatch row r o true) rows) (List.finRange k) :=
        sumNat_swap _ _ _
      rw [hsw]
      have hge := sumNat_le (fun _ => 4) (fun o => sumNat (fun row => rowMatch row r o false + rowMatch row r o true) rows) (List.finRange k) (fun o _ => by
        rw [sumNat_add]; have := hflip o false; have := hflip o true; omega)
      rw [sumNat_const, List.length_finRange] at hge; omega
    have hhigh : ∀ row : NeutRow k n, sumNat (fun r => if isGood r then fRow row r else 0) (List.finRange n) ≤ 1 := by
      intro row
      cases hl : row.2 with
      | nil =>
          have hz : sumNat (fun r => if isGood r then fRow row r else 0) (List.finRange n) = 0 := by
            rw [sumNat_congr _ (fun _ => 0) _ (fun r _ => by
              cases isGood r
              · rfl
              · simp [fRow, rowMatch, hl, sumNat_const]), sumNat_const, Nat.zero_mul]
          omega
      | cons p0 ps =>
          have hle1 : sumNat (fun r => if isGood r then fRow row r else 0) (List.finRange n) ≤
              sumNat (fun r => if r = st.comp p0.1 then 1 else 0) (List.finRange n) := by
            apply sumNat_le; intro r _
            by_cases hrc : r = st.comp p0.1
            · subst hrc; cases isGood (st.comp p0.1)
              · exact Nat.zero_le _
              · simp only [ite_true, fRow]
                have hle_o : sumNat (fun o => rowMatch row (st.comp p0.1) o false + rowMatch row (st.comp p0.1) o true) (List.finRange k) ≤
                    sumNat (fun o => if o = row.1.1 then 1 else 0) (List.finRange k) := by
                  apply sumNat_le; intro o _
                  by_cases ho : o = row.1.1
                  · subst ho; simp only [ite_true, rowMatch, hl, true_and]
                    cases st.sgn p0.1 <;> cases p0.2 <;> cases row.1.2 <;> simp
                  · simp [ho, rowMatch, hl, Ne.symm ho]
                rw [sumNat_ite_eq row.1.1 1 _ (List.nodup_finRange k), if_pos (List.mem_finRange _)] at hle_o
                exact hle_o
            · simp only [hrc, ite_false]
              cases isGood r
              · exact Nat.zero_le 0
              · simp only [ite_true, fRow]
                rw [sumNat_congr _ (fun _ => 0) _ (fun o _ => by simp [rowMatch, hl, Ne.symm hrc]),
                    sumNat_const, Nat.zero_mul]
                exact Nat.zero_le 0
          rw [sumNat_ite_eq (st.comp p0.1) 1 _ (List.nodup_finRange n), if_pos (List.mem_finRange _)] at hle1
          exact hle1
    have hL : 4 * k * st.goodRoots inB ≤ sumNat (fun r => if isGood r then sumNat (fun row => fRow row r) rows else 0) (List.finRange n) := by
      have h1 : 4 * k * st.goodRoots inB = sumNat (fun r => if isGood r then 4 * k else 0) (List.finRange n) := by
        unfold PinUF.goodRoots; rw [countP_eq_sumNat, ← sumNat_mul_left]
        apply sumNat_congr; intro r _; dsimp only [isGood]; by_cases hg : (inB r && decide (st.comp r = r) && !st.bad r) = true <;> simp [hg]
      rw [h1]; apply sumNat_le; intro r _; cases hg : isGood r
      · exact Nat.zero_le 0
      · exact hlow r hg
    have hM : sumNat (fun r => if isGood r then sumNat (fun row => fRow row r) rows else 0) (List.finRange n) =
        sumNat (fun row => sumNat (fun r => if isGood r then fRow row r else 0) (List.finRange n)) rows := by
      rw [sumNat_swap]; apply sumNat_congr; intro r _
      cases isGood r
      · simp [sumNat_const]
      · simp
    have hR : sumNat (fun row => sumNat (fun r => if isGood r then fRow row r else 0) (List.finRange n)) rows ≤ rows.length := by
      have := sumNat_le _ (fun _ => 1) rows (fun row _ => hhigh row)
      rwa [sumNat_const, Nat.one_mul] at this
    have hmul : 4 * k * (h - A) ≤ 4 * k * st.goodRoots inB :=
      Nat.mul_le_mul_left (4 * k) (by dsimp only [h, A, st] at hgr ⊢; omega)
    omega

/-- Shared helper: find the first sign of `v` in a literal list `l`. -/
def findSign {n : Nat} (v : Fin n) : List (Fin n × Bool) → Option Bool
  | [] => none
  | (w, f) :: rest => if w = v then some f else findSign v rest

theorem findSign_mem {n : Nat} (v : Fin n) :
    (l : List (Fin n × Bool)) → (f : Bool) → findSign v l = some f → (v, f) ∈ l
  | [], _, h => by cases h
  | (w, f') :: rest, f, h => by
      simp only [findSign] at h
      by_cases hw : w = v
      · subst hw; simp only [ite_true] at h; injection h with ef; subst ef; exact List.Mem.head _
      · simp only [hw, ite_false] at h; exact List.Mem.tail _ (findSign_mem v rest f h)

theorem findSign_none_iff {n : Nat} (v : Fin n) :
    (l : List (Fin n × Bool)) → (findSign v l = none ↔ ∀ f : Bool, (v, f) ∉ l)
  | [] => ⟨(fun _ _ h => by cases h), fun _ => rfl⟩
  | (w, f') :: rest => by
      simp only [findSign]
      by_cases hw : w = v
      · subst hw; simp only [ite_true]
        exact ⟨(fun h => by cases h), fun h => absurd (List.Mem.head _) (h f')⟩
      · simp only [hw, ite_false, findSign_none_iff v rest]
        exact ⟨(fun h f hm => by cases hm with | head => exact hw rfl | tail _ hm' => exact h f hm'),
               fun h f hm => h f (List.Mem.tail _ hm)⟩

theorem countP_distinct_vars_le {n : Nat} :
    (l : List (Fin n × Bool)) →
    (List.finRange n).countP (fun v => l.any (fun p => decide (p.1 = v))) ≤ l.length ∧
    ((List.finRange n).countP (fun v => l.any (fun p => decide (p.1 = v))) = l.length →
      ∀ v f1 f2, (v, f1) ∈ l → (v, f2) ∈ l → f1 = f2)
  | [] => ⟨by simp only [List.any_nil, countP_false_eq_zero]; exact Nat.zero_le 0, fun _ _ _ _ h => by cases h⟩
  | (w, fw) :: rest => by
      obtain ⟨ih_le, ih_eq⟩ := countP_distinct_vars_le rest
      have hsplit : (List.finRange n).countP (fun v => ((w, fw) :: rest).any (fun p => decide (p.1 = v))) =
          (List.finRange n).countP (fun v => rest.any (fun p => decide (p.1 = v))) +
          (if rest.any (fun p => decide (p.1 = w)) then 0 else 1) := by
        rw [countP_eq_sumNat, countP_eq_sumNat]
        rw [sumNat_congr _ (fun v => (if rest.any (fun p => decide (p.1 = v)) then 1 else 0) +
            (if v = w then (if rest.any (fun p => decide (p.1 = w)) then 0 else 1) else 0)) _
          (fun v _ => by
            by_cases hvw : v = w
            · subst hvw; simp only [List.any_cons, decide_true, Bool.true_or, ite_true]
              cases rest.any (fun p => decide (p.1 = v)) <;> simp
            · have hne : w ≠ v := Ne.symm hvw
              simp only [List.any_cons, hne, decide_false, Bool.false_or, hvw, ite_false, Nat.add_zero]),
          sumNat_add, sumNat_ite_eq w _ _ (List.nodup_finRange n), if_pos (List.mem_finRange w)]
      refine ⟨by cases ha : rest.any (fun p => decide (p.1 = w)) <;> simp only [ha, Bool.false_eq_true, ite_true, ite_false] at hsplit <;> simp only [List.length_cons] <;> omega,
        fun heq v f1 f2 h1 h2 => ?_⟩
      simp only [List.length_cons] at heq
      have hna : rest.any (fun p => decide (p.1 = w)) = false := by
        cases h : rest.any (fun p => decide (p.1 = w)) <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hsplit
        · rfl
        · exfalso; omega
      have hreq : (List.finRange n).countP (fun v => rest.any (fun p => decide (p.1 = v))) = rest.length := by
        simp only [hna, Bool.false_eq_true, ite_false] at hsplit; omega
      have hnotin : ∀ f, (w, f) ∉ rest := fun f hm => by
        have : rest.any (fun p => decide (p.1 = w)) = true := List.any_eq_true.mpr ⟨(w, f), hm, decide_eq_true rfl⟩; rw [hna] at this; cases this
      cases h1 with
      | head => cases h2 with
        | head => rfl
        | tail _ hm2 => exact absurd hm2 (hnotin f2)
      | tail _ hm1 => cases h2 with
        | head => exact absurd hm1 (hnotin f1)
        | tail _ hm2 => exact ih_eq hreq v f1 f2 hm1 hm2

theorem read_once_align {k n : Nat} (l : List (Fin n × Bool))
    (hl : 1 ≤ l.length) (huniq : ∀ v f1 f2, (v, f1) ∈ l → (v, f2) ∈ l → f1 = f2)
    (o : Fin k) (s : Bool) (x : Word k n)
    (hx : ∀ v f, findSign v l = some f → x v = some (o, xor s f)) :
    eCoreVal x l = .atom o s := by
  rw [eCoreVal_eq_atom_iff x (.atom o s) trivial l hl]
  intro ⟨v, f⟩ hmem
  cases hf : findSign v l with
  | none => exact absurd hmem ((findSign_none_iff v l).mp hf f)
  | some f0 =>
      have heq : f0 = f := huniq v f0 f (findSign_mem v l f0 hf) hmem
      subst heq
      simp only [embed, hx v f0 hf, embedAtom, Mk.invPBool_atom]
      congr 1; cases s <;> cases f0 <;> rfl

set_option maxHeartbeats 400000 in
/-- If `q = 2` or (`q = 3, k ≥ 2, h ≤ 5`), a two-defect row family with optional pinned
    vertices cannot achieve `s_tot = 2h` (and for `q = 2`, requires `s_tot ≥ 2h + 2`). -/
theorem rows_small_q_obstruction {k n : Nat} (inB isPin : Fin n → Bool)
    (hk : 1 ≤ k) (rows : List (NeutRow k n))
    (hw : ∀ r ∈ rows, 1 ≤ r.2.length ∧ ∀ p ∈ r.2, inB p.1 = true)
    (hpinB : ∀ v, isPin v = true → inB v = true)
    (hdef : ∀ x : Word k n, (∀ v, isPin v = true → x v = none) →
      (∃ v, inB v = true ∧ x v ≠ none) → 2 ≤ rows.countP (isDefective x)) :
    let h := (List.finRange n).countP (fun v => inB v && !isPin v)
    let sTot := sumNat (fun r => r.2.length) rows
    (rows.length = 2 → 1 ≤ h → 2 * h + 2 ≤ sTot) ∧
    (rows.length = 3 → 2 ≤ k → 1 ≤ h → h ≤ 5 → 2 * h + 1 ≤ sTot) := by
  intro h sTot
  obtain ⟨hcov, hsvar, _, _⟩ := rows_defective_bounds inB isPin hk rows hw hpinB hdef
  have hvar_le_len : ∀ r : NeutRow k n, r.2.countP (fun p => !isPin p.1) ≤ r.2.length :=
    fun r => List.countP_le_length
  have hstot_ge : 2 * h ≤ sTot := Nat.le_trans hsvar (sumNat_le _ _ rows (fun r _ => hvar_le_len r))
  have hread_once_of_eq : ∀ r : NeutRow k n,
      r ∈ rows → r.2.countP (fun p => !isPin p.1) = r.2.length →
      (List.finRange n).countP (fun v => inB v && !isPin v && r.2.any (fun p => decide (p.1 = v))) = r.2.length →
      (∀ v, inB v = true → isPin v = true → ∀ f, (v, f) ∉ r.2) ∧
      (∀ v f1 f2, (v, f1) ∈ r.2 → (v, f2) ∈ r.2 → f1 = f2) := by
    intro r hr hnp hdv
    have hnop : ∀ p ∈ r.2, isPin p.1 = false := fun p hp => by
      have := List.countP_eq_length.mp hnp p hp; simpa using this
    obtain ⟨hd1, hd2⟩ := countP_distinct_vars_le r.2
    have hd_ge : r.2.length ≤ (List.finRange n).countP (fun v => r.2.any (fun p => decide (p.1 = v))) :=
      hdv ▸ countP_le_of_imp _ _ _ (fun v _ hv => by
        simp only [Bool.and_eq_true] at hv; exact hv.2)
    exact ⟨(fun v _ hvp f hm => by have := hnop (v, f) hm; rw [hvp] at this; cases this),
           hd2 (by omega)⟩
  refine ⟨?_, ?_⟩
  · intro hq2 hh1
    cases rows with
    | nil => cases hq2
    | cons r0 rs1 => cases rs1 with
      | nil => cases hq2
      | cons r1 rs2 => cases rs2 with
        | cons _ _ => cases hq2
        | nil =>
            have hw0 := hw r0 (List.Mem.head _)
            have hw1 := hw r1 (List.Mem.tail _ (List.Mem.head _))
            have hboth_cov : ∀ (ra rb : NeutRow k n),
                (∀ v, inB v = true → isPin v = false →
                  2 ≤ [ra, rb].countP (fun r => r.2.any (fun p => decide (p.1 = v)))) →
                h ≤ (List.finRange n).countP (fun v => inB v && !isPin v && ra.2.any (fun p => decide (p.1 = v))) := by
              intro ra rb hc; apply countP_le_of_imp; intro v _ hv
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv ⊢
              refine ⟨hv, ?_⟩
              have h2 := hc v hv.1 hv.2
              simp only [List.countP_cons, List.countP_nil] at h2
              cases h : ra.2.any (fun p => decide (p.1 = v)) <;>
                cases hb : rb.2.any (fun p => decide (p.1 = v)) <;> simp [h, hb] at h2 ⊢
            have hc0 := hboth_cov r0 r1 hcov
            have hc1 := hboth_cov r1 r0 (fun v hB hP => by
              have := hcov v hB hP; simp only [List.countP_cons, List.countP_nil] at this ⊢
              cases h0 : r0.2.any (fun p => decide (p.1 = v)) <;> cases h1 : r1.2.any (fun p => decide (p.1 = v)) <;> simp only [h0, h1, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> omega)
            have hge0 : h + 1 ≤ r0.2.length := by
              have hle : h ≤ r0.2.length := Nat.le_trans hc0 (Nat.le_trans (countP_le_of_imp _ _ _ (fun _ _ hv => (Bool.and_eq_true _ _ |>.mp hv).2)) (countP_distinct_vars_le r0.2).1)
              by_cases he : r0.2.length = h
              · exfalso
                have hnp : r0.2.countP (fun p => !isPin p.1) = r0.2.length := by
                  have hle1 : r0.2.countP (fun p => !isPin p.1) ≤ r0.2.length := List.countP_le_length
                  have hge1 : h ≤ r0.2.countP (fun p => !isPin p.1) := by
                    have hsub := hboth_cov r0 r1 hcov
                    have hstep : ∀ l : List (Fin n × Bool),
                        (List.finRange n).countP (fun v => inB v && !isPin v && l.any (fun p => decide (p.1 = v))) ≤
                        l.countP (fun p => !isPin p.1) := fun l => by
                      have h1 : (List.finRange n).countP (fun v => inB v && !isPin v && l.any (fun p => decide (p.1 = v))) =
                          (List.finRange n).countP (fun v => (l.filter (fun p => !isPin p.1)).any (fun p => decide (p.1 = v)) && inB v) := by
                        rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro v _
                        cases hB : inB v
                        · simp
                        · cases hP : isPin v
                          · simp only [Bool.true_and, Bool.and_true, Bool.not_false]
                            have : l.any (fun p => decide (p.1 = v)) = (l.filter (fun p => !isPin p.1)).any (fun p => decide (p.1 = v)) := by
                              cases ha : l.any (fun p => decide (p.1 = v)) with
                              | false =>
                                  symm; cases hb : (l.filter (fun p => !isPin p.1)).any (fun p => decide (p.1 = v)) with
                                  | false => rfl
                                  | true =>
                                      obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hb
                                      rw [List.any_eq_true.mpr ⟨p, (List.mem_filter.mp hp).1, hpv⟩] at ha; cases ha
                              | true =>
                                  symm; obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp ha
                                  exact List.any_eq_true.mpr ⟨p, List.mem_filter.mpr ⟨hp, by rw [decide_eq_true_iff.mp hpv, hP]; rfl⟩, hpv⟩
                            rw [this]
                          · simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
                            have : (l.filter (fun p => !isPin p.1)).any (fun p => decide (p.1 = v)) = false := by
                              cases hb : (l.filter (fun p => !isPin p.1)).any (fun p => decide (p.1 = v)) with
                              | false => rfl
                              | true =>
                                  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hb
                                  have := (List.mem_filter.mp hp).2
                                  rw [decide_eq_true_iff.mp hpv, hP] at this; cases this
                            simp [this]
                      have hfl : (l.filter (fun p => !isPin p.1)).length = l.countP (fun p => !isPin p.1) := length_filter_eq_countP _ _
                      rw [h1, ← hfl]
                      exact Nat.le_trans (countP_le_of_imp _ _ _ (fun _ _ hv => (Bool.and_eq_true _ _ |>.mp hv).1))
                        (countP_distinct_vars_le (l.filter (fun p => !isPin p.1))).1
                    exact Nat.le_trans hsub (hstep r0.2)
                  omega
                have hdv : (List.finRange n).countP (fun v => inB v && !isPin v && r0.2.any (fun p => decide (p.1 = v))) = r0.2.length := by
                  have := Nat.le_trans (countP_le_of_imp (fun v => inB v && !isPin v && r0.2.any (fun p => decide (p.1 = v))) _ _ (fun _ _ hv => (Bool.and_eq_true _ _ |>.mp hv).2)) (countP_distinct_vars_le r0.2).1
                  omega
                obtain ⟨hnop, huniq⟩ := hread_once_of_eq r0 (List.Mem.head _) hnp hdv
                let sPick := !r0.1.2
                let x : Word k n := fun v => match findSign v r0.2 with
                  | none => none | some f => some (r0.1.1, xor sPick f)
                have hx0 : eCoreVal x r0.2 = .atom r0.1.1 sPick :=
                  read_once_align r0.2 hw0.1 huniq r0.1.1 sPick x (fun v f hf => by simp [x, hf])
                have hnd0 : isDefective x r0 = false := by
                  simp only [isDefective, hx0, decide_eq_false_iff_not]
                  intro hc; rcases hc with hc | hc
                  · cases hc
                  · injection hc with _ hs; dsimp only [sPick] at hs; cases h0 : r0.1.2 <;> simp [h0] at hs
                obtain ⟨v0, _, hv0⟩ := (countP_pos_iff_exists _ _).mp hh1
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv0
                have hv0_in : r0.2.any (fun p => decide (p.1 = v0)) = true := by
                  have h2 := hcov v0 hv0.1 hv0.2
                  simp only [List.countP_cons, List.countP_nil] at h2
                  cases h : r0.2.any (fun p => decide (p.1 = v0)) <;>
                    cases hb : r1.2.any (fun p => decide (p.1 = v0)) <;> simp [h, hb] at h2 ⊢
                have h2 := hdef x
                  (fun v hv => by
                    have hfn := (findSign_none_iff v r0.2).mpr (hnop v (hpinB v hv) hv)
                    simp [x, hfn])
                  ⟨v0, hv0.1, by
                    cases hf : findSign v0 r0.2 with
                    | none =>
                        obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hv0_in
                        exact absurd (decide_eq_true_iff.mp hpv ▸ hp) ((findSign_none_iff v0 r0.2).mp hf p.2)
                    | some _ => simp [x, hf]⟩
                simp only [List.countP_cons, List.countP_nil, hnd0, Bool.false_eq_true, ite_false] at h2
                cases hd1 : isDefective x r1 <;> simp [hd1] at h2
              · omega
            have hge1 : h + 1 ≤ r1.2.length := by
              have hle : h ≤ r1.2.length := Nat.le_trans hc1 (Nat.le_trans (countP_le_of_imp _ _ _ (fun _ _ hv => (Bool.and_eq_true _ _ |>.mp hv).2)) (countP_distinct_vars_le r1.2).1)
              by_cases he : r1.2.length = h
              · exfalso
                have hnp : r1.2.countP (fun p => !isPin p.1) = r1.2.length := by
                  have hle1 : r1.2.countP (fun p => !isPin p.1) ≤ r1.2.length := List.countP_le_length
                  have h0l : r0.2.countP (fun p => !isPin p.1) ≤ r0.2.length := List.countP_le_length
                  have hdv1 : h ≤ (List.finRange n).countP (fun v => (r1.2.filter (fun p => !isPin p.1)).any (fun p => decide (p.1 = v))) := by
                    refine Nat.le_trans hc1 (countP_le_of_imp _ _ _ (fun v _ hv => ?_))
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
                    obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hv.2
                    exact List.any_eq_true.mpr ⟨p, List.mem_filter.mpr ⟨hp, by rw [decide_eq_true_iff.mp hpv, hv.1.2]; rfl⟩, hpv⟩
                  have := (countP_distinct_vars_le (r1.2.filter (fun p => !isPin p.1))).1
                  rw [length_filter_eq_countP] at this; omega
                have hdv : (List.finRange n).countP (fun v => inB v && !isPin v && r1.2.any (fun p => decide (p.1 = v))) = r1.2.length := by
                  have := Nat.le_trans (countP_le_of_imp (fun v => inB v && !isPin v && r1.2.any (fun p => decide (p.1 = v))) _ _ (fun _ _ hv => (Bool.and_eq_true _ _ |>.mp hv).2)) (countP_distinct_vars_le r1.2).1
                  omega
                obtain ⟨hnop, huniq⟩ := hread_once_of_eq r1 (List.Mem.tail _ (List.Mem.head _)) hnp hdv
                let sPick := !r1.1.2
                let x : Word k n := fun v => match findSign v r1.2 with
                  | none => none | some f => some (r1.1.1, xor sPick f)
                have hx1 : eCoreVal x r1.2 = .atom r1.1.1 sPick :=
                  read_once_align r1.2 hw1.1 huniq r1.1.1 sPick x (fun v f hf => by simp [x, hf])
                have hnd1 : isDefective x r1 = false := by
                  simp only [isDefective, hx1, decide_eq_false_iff_not]
                  intro hc; rcases hc with hc | hc
                  · cases hc
                  · injection hc with _ hs; dsimp only [sPick] at hs; cases h0 : r1.1.2 <;> simp [h0] at hs
                obtain ⟨v0, _, hv0⟩ := (countP_pos_iff_exists _ _).mp hh1
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv0
                have hv0_in : r1.2.any (fun p => decide (p.1 = v0)) = true := by
                  have h2 := hcov v0 hv0.1 hv0.2
                  simp only [List.countP_cons, List.countP_nil] at h2
                  cases ha : r0.2.any (fun p => decide (p.1 = v0)) <;>
                    cases h : r1.2.any (fun p => decide (p.1 = v0)) <;> simp [ha, h] at h2 ⊢
                have h2 := hdef x
                  (fun v hv => by
                    have hfn := (findSign_none_iff v r1.2).mpr (hnop v (hpinB v hv) hv)
                    simp [x, hfn])
                  ⟨v0, hv0.1, by
                    cases hf : findSign v0 r1.2 with
                    | none =>
                        obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hv0_in
                        exact absurd (decide_eq_true_iff.mp hpv ▸ hp) ((findSign_none_iff v0 r1.2).mp hf p.2)
                    | some _ => simp [x, hf]⟩
                simp only [List.countP_cons, List.countP_nil, hnd1, Bool.false_eq_true, ite_false] at h2
                cases hd0 : isDefective x r0 <;> simp [hd0] at h2
              · omega
            dsimp only [sTot]; simp only [sumNat]; omega
  · intro hq3 hk2 hh1 hh5
    by_cases he : sTot = 2 * h
    · exfalso
      cases rows with
      | nil => cases hq3
      | cons r0 rs1 => cases rs1 with
        | nil => cases hq3
        | cons r1 rs2 => cases rs2 with
          | nil => cases hq3
          | cons r2 rs3 => cases rs3 with
            | cons _ _ => cases hq3
            | nil =>
                have hw0 := hw r0 (List.Mem.head _)
                have hw1 := hw r1 (List.Mem.tail _ (List.Mem.head _))
                have hw2 := hw r2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                let has (r : NeutRow k n) (v : Fin n) : Bool := r.2.any (fun p => decide (p.1 = v))
                have hd0 := countP_distinct_vars_le r0.2
                have hd1 := countP_distinct_vars_le r1.2
                have hd2 := countP_distinct_vars_le r2.2
                have hvar_eq : ∀ r : NeutRow k n, r ∈ [r0, r1, r2] → r.2.countP (fun p => !isPin p.1) = r.2.length := by
                  have h0 := hvar_le_len r0; have h1 := hvar_le_len r1; have h2 := hvar_le_len r2
                  simp only [sTot, sumNat] at he hsvar
                  intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl <;> omega
                have hnop : ∀ r ∈ [r0, r1, r2], ∀ v, isPin v = true → ∀ f, (v, f) ∉ r.2 := by
                  intro r hr v hv f hm
                  have := List.countP_eq_length.mp (hvar_eq r hr) (v, f) hm; rw [hv] at this; cases this
                have hsum_has : (List.finRange n).countP (has r0) + (List.finRange n).countP (has r1) +
                    (List.finRange n).countP (has r2) = r0.2.length + r1.2.length + r2.2.length ∧
                    ∀ v, inB v = true → isPin v = false →
                      indNat (has r0 v) + indNat (has r1 v) + indNat (has r2 v) = 2 := by
                  have htot : sumNat (fun v => if inB v && !isPin v then indNat (has r0 v) + indNat (has r1 v) + indNat (has r2 v) else 0) (List.finRange n) ≤
                      (List.finRange n).countP (has r0) + (List.finRange n).countP (has r1) + (List.finRange n).countP (has r2) := by
                    rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add, ← sumNat_add]
                    apply sumNat_le; intro v _; cases inB v && !isPin v <;> simp [indNat]
                  have hlb : 2 * h ≤ sumNat (fun v => if inB v && !isPin v then indNat (has r0 v) + indNat (has r1 v) + indNat (has r2 v) else 0) (List.finRange n) := by
                    rw [show 2 * h = sumNat (fun v => if inB v && !isPin v then 2 else 0) (List.finRange n) by
                      dsimp only [h]; rw [countP_eq_sumNat, ← sumNat_mul_left]
                      apply sumNat_congr; intro v _; cases inB v && !isPin v <;> simp]
                    apply sumNat_le; intro v _
                    cases hB : inB v <;> cases hP : isPin v <;> simp [hB, hP]
                    have := hcov v hB hP
                    simp only [List.countP_cons, List.countP_nil] at this
                    dsimp only [has, indNat]
                    cases h0 : r0.2.any (fun p => decide (p.1 = v)) <;>
                      cases h1 : r1.2.any (fun p => decide (p.1 = v)) <;>
                      cases h2 : r2.2.any (fun p => decide (p.1 = v)) <;> simp only [h0, h1, h2, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> omega
                  simp only [sTot, sumNat] at he
                  dsimp only [has] at htot hlb
                  refine ⟨by dsimp only [has]; omega, fun v hB hP => ?_⟩
                  have hge : 2 ≤ indNat (has r0 v) + indNat (has r1 v) + indNat (has r2 v) := by
                    have := hcov v hB hP; simp only [List.countP_cons, List.countP_nil] at this
                    dsimp only [has, indNat]
                    cases h0 : r0.2.any (fun p => decide (p.1 = v)) <;>
                      cases h1 : r1.2.any (fun p => decide (p.1 = v)) <;>
                      cases h2 : r2.2.any (fun p => decide (p.1 = v)) <;> simp only [h0, h1, h2, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> omega
                  by_cases h3 : indNat (has r0 v) + indNat (has r1 v) + indNat (has r2 v) = 2
                  · exact h3
                  · exfalso
                    have hsum_gt : 2 * h + 1 ≤ sumNat (fun w => if inB w && !isPin w then indNat (has r0 w) + indNat (has r1 w) + indNat (has r2 w) else 0) (List.finRange n) := by
                      have hdiff : sumNat (fun w => (if inB w && !isPin w then 2 else 0) + (if w = v then 1 else 0)) (List.finRange n) ≤
                          sumNat (fun w => if inB w && !isPin w then indNat (has r0 w) + indNat (has r1 w) + indNat (has r2 w) else 0) (List.finRange n) := by
                        apply sumNat_le; intro w _
                        by_cases hwv : w = v
                        · subst hwv; simp [hB, hP]; omega
                        · simp only [hwv, ite_false, Nat.add_zero]
                          cases hBw : inB w <;> cases hPw : isPin w <;> simp [hBw, hPw]
                          have := hcov w hBw hPw; simp only [List.countP_cons, List.countP_nil] at this
                          dsimp only [has, indNat]
                          cases h0 : r0.2.any (fun p => decide (p.1 = w)) <;>
                            cases h1 : r1.2.any (fun p => decide (p.1 = w)) <;>
                            cases h2 : r2.2.any (fun p => decide (p.1 = w)) <;> simp only [h0, h1, h2, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> omega
                      rw [sumNat_add, sumNat_ite_eq v 1 _ (List.nodup_finRange n), if_pos (List.mem_finRange v)] at hdiff
                      have h2h : sumNat (fun w => if inB w && !isPin w then 2 else 0) (List.finRange n) = 2 * h := by
                        dsimp only [h]; rw [countP_eq_sumNat, ← sumNat_mul_left]
                        apply sumNat_congr; intro w _; cases inB w && !isPin w <;> simp
                      omega
                    dsimp only [has] at hsum_gt; omega
                have hu0 := hd0.2 (by have hh' := hsum_has.1; dsimp only [has] at hh'; have := hd0.1; have := hd1.1; have := hd2.1; omega)
                have hu1 := hd1.2 (by have hh' := hsum_has.1; dsimp only [has] at hh'; have := hd0.1; have := hd1.1; have := hd2.1; omega)
                have hu2 := hd2.2 (by have hh' := hsum_has.1; dsimp only [has] at hh'; have := hd0.1; have := hd1.1; have := hd2.1; omega)
                have hpair_ge2 : ∀ (ra rb rc : NeutRow k n),
                    ra ∈ [r0, r1, r2] → rb ∈ [r0, r1, r2] →
                    (∀ x, (∀ v, isPin v = true → x v = none) → (∃ v, inB v = true ∧ x v ≠ none) →
                      isDefective x ra = true ∨ isDefective x rb = true) →
                    (∀ v f1 f2, (v, f1) ∈ ra.2 → (v, f2) ∈ ra.2 → f1 = f2) →
                    (∀ v f1 f2, (v, f1) ∈ rb.2 → (v, f2) ∈ rb.2 → f1 = f2) →
                    1 ≤ ra.2.length → 1 ≤ rb.2.length →
                    2 ≤ (List.finRange n).countP (fun v => inB v && !isPin v && has ra v && has rb v) := by
                  intro ra rb _ hra hrb hdef_ab hua hub hla hlb
                  have hpick : ∀ (p1 p2 : Fin k × Bool), ∃ c : Fin k × Bool, c ≠ p1 ∧ c ≠ p2 := by
                    intro p1 p2
                    let c0 : Fin k × Bool := (⟨0, hk⟩, false)
                    let c1 : Fin k × Bool := (⟨0, hk⟩, true)
                    let c2 : Fin k × Bool := (⟨1, hk2⟩, false)
                    by_cases h0 : c0 ≠ p1 ∧ c0 ≠ p2
                    · exact ⟨c0, h0⟩
                    · by_cases h1 : c1 ≠ p1 ∧ c1 ≠ p2
                      · exact ⟨c1, h1⟩
                      · refine ⟨c2, ?_, ?_⟩
                        · intro he; subst he
                          by_cases hp : c0 = p2
                          · rw [← hp] at h1; exact h1 ⟨(by dsimp [c1, c2]; intro h; cases h), (by dsimp [c1, c0]; intro h; cases h)⟩
                          · exact h0 ⟨(by dsimp [c0, c2]; intro h; cases h), hp⟩
                        · intro he; subst he
                          by_cases hp : c0 = p1
                          · rw [← hp] at h1; exact h1 ⟨(by dsimp [c1, c0]; intro h; cases h), (by dsimp [c1, c2]; intro h; cases h)⟩
                          · exact h0 ⟨hp, (by dsimp [c0, c2]; intro h; cases h)⟩
                  by_cases hlt2 : (List.finRange n).countP (fun v => inB v && !isPin v && has ra v && has rb v) ≤ 1
                  · exfalso
                    obtain ⟨sa, hsa1, hsa2⟩ := hpick ra.1 rb.1
                    have hshift : ∀ (d : Bool), ∃ ca : Fin k × Bool, ca ≠ ra.1 ∧ (ca.1, xor ca.2 d) ≠ rb.1 := fun d => by
                      obtain ⟨ca, h1, h2⟩ := hpick ra.1 (rb.1.1, xor rb.1.2 d)
                      refine ⟨ca, h1, fun he => h2 ?_⟩
                      cases ca with | mk ca1 ca2 =>
                      cases hr : rb.1 with | mk rb1 rb2 =>
                      rw [hr] at he; simp only [Prod.mk.injEq] at he ⊢
                      exact ⟨he.1, by have h2 := he.2; cases ca2 <;> cases rb2 <;> cases d <;> first | rfl | exact absurd h2 Bool.false_ne_true | exact absurd h2 Bool.false_ne_true.symm⟩
                    have hsh_ex : ∀ (d : Bool) (hd_ok : ∀ v fa fb, findSign v ra.2 = some fa → findSign v rb.2 = some fb → xor fa fb = d), False := by
                      intro d hd_ok
                      obtain ⟨ca, hca, hcb⟩ := hshift d
                      let cb : Fin k × Bool := (ca.1, xor ca.2 d)
                      let x : Word k n := fun v =>
                        match findSign v ra.2 with
                        | some fa => some (ca.1, xor ca.2 fa)
                        | none => match findSign v rb.2 with
                          | some fb => some (cb.1, xor cb.2 fb)
                          | none => none
                      have hxa : eCoreVal x ra.2 = .atom ca.1 ca.2 :=
                        read_once_align ra.2 hla hua ca.1 ca.2 x (fun v fa hfa => by simp [x, hfa])
                      have hxb : eCoreVal x rb.2 = .atom cb.1 cb.2 :=
                        read_once_align rb.2 hlb hub cb.1 cb.2 x (fun v fb hfb => by
                          simp only [x]
                          cases hfa : findSign v ra.2 with
                          | none => simp only [hfb]
                          | some fa =>
                              have hd' := hd_ok v fa fb hfa hfb
                              dsimp only [cb]; congr 2
                              cases hca2 : ca.2 <;> cases fa <;> cases fb <;> cases d <;>
                                simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true] at hd' ⊢ <;>
                                first | rfl | exact absurd hd' Bool.false_ne_true | exact absurd hd' Bool.false_ne_true.symm)
                      have hpa : ∀ v, isPin v = true → x v = none := fun v hv => by
                        have ha := (findSign_none_iff v ra.2).mpr (hnop ra hra v hv)
                        have hb := (findSign_none_iff v rb.2).mpr (hnop rb hrb v hv)
                        simp [x, ha, hb]
                      cases hral : ra.2 with
                      | nil => rw [hral] at hla; cases hla
                      | cons p0 ps =>
                          have hp0B := (hw ra hra).2 p0 (hral ▸ List.Mem.head _)
                          have hne_x : x p0.1 ≠ none := by simp [x, hral, findSign]
                          rcases hdef_ab x hpa ⟨p0.1, hp0B, hne_x⟩ with hda | hdb
                          · simp only [isDefective, hxa, decide_eq_true_eq] at hda
                            rcases hda with hc | hc
                            · cases hc
                            · injection hc with e1 e2; exact hca (Prod.ext e1 e2)
                          · simp only [isDefective, hxb, decide_eq_true_eq] at hdb
                            rcases hdb with hc | hc
                            · cases hc
                            · injection hc with e1 e2; exact hcb (Prod.ext e1 e2)
                    cases hpos : (List.finRange n).countP (fun v => inB v && !isPin v && has ra v && has rb v) with
                    | zero =>
                        exact hsh_ex false (fun v fa fb hfa hfb => by
                          have mA := findSign_mem v ra.2 fa hfa
                          have mB := findSign_mem v rb.2 fb hfb
                          have hB := (hw ra hra).2 (v, fa) mA
                          have hP : isPin v = false := by cases h : isPin v; rfl; exact absurd mA (hnop ra hra v h fa)
                          have hz := (countP_eq_zero_iff _ _).mp hpos v (List.mem_finRange v)
                          have haT : has ra v = true := List.any_eq_true.mpr ⟨(v, fa), mA, decide_eq_true rfl⟩
                          have hbT : has rb v = true := List.any_eq_true.mpr ⟨(v, fb), mB, decide_eq_true rfl⟩
                          simp [hB, hP, haT, hbT] at hz)
                    | succ m =>
                        have hm0 : m = 0 := by omega
                        subst hm0
                        obtain ⟨v0, _, hv0⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < (List.finRange n).countP (fun v => inB v && !isPin v && has ra v && has rb v))
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv0
                        obtain ⟨pa, hpa, hpav⟩ := List.any_eq_true.mp hv0.1.2
                        obtain ⟨pb, hpb, hpbv⟩ := List.any_eq_true.mp hv0.2
                        have hpa' : (v0, pa.2) ∈ ra.2 := by have : pa.1 = v0 := decide_eq_true_iff.mp hpav; rwa [← this]
                        have hpb' : (v0, pb.2) ∈ rb.2 := by have : pb.1 = v0 := decide_eq_true_iff.mp hpbv; rwa [← this]
                        exact hsh_ex (xor pa.2 pb.2) (fun v fa fb hfa hfb => by
                          have mA := findSign_mem v ra.2 fa hfa
                          have mB := findSign_mem v rb.2 fb hfb
                          have hB := (hw ra hra).2 (v, fa) mA
                          have hP : isPin v = false := by cases h : isPin v; rfl; exact absurd mA (hnop ra hra v h fa)
                          have haT : has ra v = true := List.any_eq_true.mpr ⟨(v, fa), mA, decide_eq_true rfl⟩
                          have hbT : has rb v = true := List.any_eq_true.mpr ⟨(v, fb), mB, decide_eq_true rfl⟩
                          have hveq : v = v0 := by
                            by_cases hne : v = v0
                            · exact hne
                            · exfalso
                              have hge2 : 2 ≤ (List.finRange n).countP (fun w => inB w && !isPin w && has ra w && has rb w) := by
                                have h1 := countP_le_of_imp (fun w => decide (w = v) || decide (w = v0)) (fun w => inB w && !isPin w && has ra w && has rb w) (List.finRange n)
                                  (fun w _ hw' => by
                                    rcases Bool.or_eq_true _ _ |>.mp hw' with e | e <;> rw [decide_eq_true_iff.mp e]
                                    · simp [hB, hP, haT, hbT]
                                    · simp [hv0.1.1.1, hv0.1.1.2, hv0.1.2, hv0.2])
                                have hor := countP_or_add_and (fun w : Fin n => decide (w = v)) (fun w => decide (w = v0)) (List.finRange n)
                                have hand : (List.finRange n).countP (fun w => decide (w = v) && decide (w = v0)) = 0 := by
                                  rw [countP_eq_zero_iff]; intro w _; by_cases e : w = v <;> simp [e, hne]
                                rw [countP_eq_beq v _ (List.nodup_finRange n), countP_eq_beq v0 _ (List.nodup_finRange n),
                                    if_pos (List.mem_finRange v), if_pos (List.mem_finRange v0)] at hor
                                omega
                              omega
                          subst hveq
                          rw [hua v fa pa.2 mA hpa', hub v fb pb.2 mB hpb'])
                  · omega
                have h01 := hpair_ge2 r0 r1 r2 (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))
                  (fun x hp hn => by
                    have hc3 := hdef x hp hn; simp only [List.countP_cons, List.countP_nil] at hc3
                    cases d0 : isDefective x r0 <;> cases d1 : isDefective x r1 <;> cases d2 : isDefective x r2 <;> simp only [d0, d1, d2, Bool.false_eq_true, ite_true, ite_false] at hc3 ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl trivial | exact Or.inr trivial | (exfalso; omega))
                  hu0 hu1 hw0.1 hw1.1
                have h12 := hpair_ge2 r1 r2 r0 (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                  (fun x hp hn => by
                    have hc3 := hdef x hp hn; simp only [List.countP_cons, List.countP_nil] at hc3
                    cases d0 : isDefective x r0 <;> cases d1 : isDefective x r1 <;> cases d2 : isDefective x r2 <;> simp only [d0, d1, d2, Bool.false_eq_true, ite_true, ite_false] at hc3 ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl trivial | exact Or.inr trivial | (exfalso; omega))
                  hu1 hu2 hw1.1 hw2.1
                have h02 := hpair_ge2 r0 r2 r1 (List.Mem.head _) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
                  (fun x hp hn => by
                    have hc3 := hdef x hp hn; simp only [List.countP_cons, List.countP_nil] at hc3
                    cases d0 : isDefective x r0 <;> cases d1 : isDefective x r1 <;> cases d2 : isDefective x r2 <;> simp only [d0, d1, d2, Bool.false_eq_true, ite_true, ite_false] at hc3 ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl trivial | exact Or.inr trivial | (exfalso; omega))
                  hu0 hu2 hw0.1 hw2.1
                have hdisj : (List.finRange n).countP (fun v => inB v && !isPin v && has r0 v && has r1 v) +
                    (List.finRange n).countP (fun v => inB v && !isPin v && has r1 v && has r2 v) +
                    (List.finRange n).countP (fun v => inB v && !isPin v && has r0 v && has r2 v) ≤ h := by
                  dsimp only [h]
                  rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add, ← sumNat_add]
                  apply sumNat_le; intro v _
                  cases hB : inB v <;> cases hP : isPin v <;> simp [hB, hP]
                  have he2 := hsum_has.2 v hB hP
                  dsimp only [indNat] at he2
                  cases d0 : has r0 v <;> cases d1 : has r1 v <;> cases d2 : has r2 v <;> simp only [d0, d1, d2, Bool.false_eq_true, Bool.and_true, Bool.and_false, true_and, and_true, false_and, and_false, ite_true, ite_false] at he2 ⊢ <;> omega
                omega
    · omega

/-- **Lemma C4 (Row Deletion Bound)** and **Lemma C5 (Improved Neutral Budget)** — unified
    with optional pinned vertices `isPin` (set `isPin := fun _ => false` for constant-free guards,
    or `isPin := fun v => decide (v = pin)` for `e`-augmented guards). -/
theorem row_deletion_and_budget {k n : Nat} (g : Cell k n) (isPin : Fin n → Bool)
    (s : NNFTerm n) (hp : IsPruned g s) (htop : valR g s = .top)
    (hpinB : ∀ v, isPin v = true → g.inB v = true)
    (hbot : ∀ x : Word k n, (∀ v, isPin v = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s = .bot) :
    let h := (List.finRange n).countP (fun v => g.inB v && !isPin v)
    let q := eB g s
    let p := activeBlocks g s
    let A := aB g s
    (1 ≤ h → 2 ≤ q) ∧
    (2 * h + pinLeafCount isPin s ≤ A + q) ∧
    (q = p → ∀ i (hi : i < (neutRows g s).length),
      h + (((neutRows g s)[i]'hi).2.length - 1) ≤ A) ∧
    (2 ≤ g.blocks → 1 ≤ h →
      (if h < g.blocks then h + 1 else h + 2) ≤ A + 2 * (q - p)) ∧
    (g.blocks = 2 → 1 ≤ h → h ≤ 5 → 2 * h + 2 * p ≤ A + 2 * q) ∧
    (g.blocks = 3 → h = 5 → 2 * h + 2 * p - 2 ≤ A + 2 * q) := by
  intro h q p A
  obtain ⟨hrc_len, hrc_cls, hrc_aB, hrc_pin, hrc_w⟩ := neutRows_accounting g isPin hpinB s hp
  rw [htop] at hrc_aB hrc_pin
  simp only [reduceCtorEq, ite_false, Nat.add_zero] at hrc_aB hrc_pin
  have hdef : ∀ x : Word k n, (∀ v, isPin v = true → x v = none) →
      (∃ v, g.inB v = true ∧ x v ≠ none) → 2 ≤ (neutRows g s).countP (isDefective x) := by
    intro x hxp ⟨v, hvB, hxv⟩
    let x' : Word k n := fun w => if g.inB w then x w else g.rep w
    have hx'C : ∀ i, g.inB i = false → x' i = g.rep i := fun i hi => by simp [x', hi]
    have hx'p : ∀ w, isPin w = true → x' w = none := fun w hw => by
      simp [x', hpinB w hw, hxp w hw]
    have hnm := not_match_of_support_diff g (x := x') (i := v)
      (Or.inr ⟨by simp [x', hvB, hxv], g.embed_inB_true hvB⟩)
    have hnd := not_disjoint_of_supp_some g (x := x') g.hj0
      (by have h0 := g.hj0; dsimp only [Cell.j0] at h0; simp [x', Cell.j0, h0, g.repCoord_val])
    have hb' := hbot x' hx'p hnm hnd
    have hd := defective_row_inequality g s hp htop x' hx'C
    rw [hb', hasseDist_top_bot] at hd
    have hsame : (neutRows g s).countP (isDefective x') = (neutRows g s).countP (isDefective x) := by
      have hgo : ∀ (rs : List (NeutRow k n)), (∀ r ∈ rs, ∀ p ∈ r.2, g.inB p.1 = true) →
          rs.countP (isDefective x') = rs.countP (isDefective x) := by
        intro rs; induction rs with
        | nil => intro _; rfl
        | cons r rt ih =>
            intro hrr
            have hcore : ∀ l : List (Fin n × Bool), (∀ u ∈ l, g.inB u.1 = true) →
                eCoreVal x' l = eCoreVal x l := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons u us ihu =>
                  intro hu; simp only [eCoreVal, embed, x', hu u (List.Mem.head _), ite_true,
                    ihu (fun w hw => hu w (List.Mem.tail _ hw))]
            simp only [List.countP_cons, isDefective, hcore r.2 (hrr r (List.Mem.head _)),
              ih (fun u hu => hrr u (List.Mem.tail _ hu))]; rfl
      exact hgo (neutRows g s) (fun r hr => (hrc_w r hr).2)
    omega
  have hk1 : 1 ≤ k := Nat.le_trans g.hblocks_pos (nonfixed_block_count_le g)
  obtain ⟨_, hsvar, hdel_abs, h4k⟩ := rows_defective_bounds g.inB isPin hk1 (neutRows g s) hrc_w hpinB hdef
  have hstot : sumNat (fun r => r.2.length) (neutRows g s) = A + q := by
    have hgo : ∀ rs : List (NeutRow k n), (∀ r ∈ rs, 1 ≤ r.2.length) →
        sumNat (fun r => r.2.length) rs = sumNat (fun r => r.2.length - 1) rs + rs.length := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons r rt ih =>
          intro hr; have h1 := hr r (List.Mem.head _); have h2 := ih (fun u hu => hr u (List.Mem.tail _ hu))
          simp only [sumNat, List.length_cons]; omega
    rw [hgo _ (fun r hr => (hrc_w r hr).1), hrc_aB, hrc_len]
  have hsplit_len : sumNat (fun r => r.2.countP (fun p => isPin p.1)) (neutRows g s) +
      sumNat (fun r => r.2.countP (fun p => !isPin p.1)) (neutRows g s) =
      sumNat (fun r => r.2.length) (neutRows g s) := by
    rw [← sumNat_add]; apply sumNat_congr; intro r _
    exact countP_add_not (fun p : Fin n × Bool => isPin p.1) r.2
  have hq2_of_h : 1 ≤ h → 2 ≤ q := by
    intro hh1
    obtain ⟨v0, _, hv0⟩ := (countP_pos_iff_exists _ _).mp hh1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv0
    have h2 := hdef (fun w => if w = v0 then some (⟨0, hk1⟩, false) else none)
      (fun w hw => by
        have hne : w ≠ v0 := fun he => by subst he; rw [hv0.2] at hw; cases hw
        simp [hne])
      ⟨v0, hv0.1, by simp⟩
    have := List.countP_le_length (p := isDefective (fun w => if w = v0 then some (⟨0, hk1⟩, false) else none)) (l := neutRows g s)
    omega
  have hdel : q = p → ∀ i (hi : i < (neutRows g s).length),
      h + (((neutRows g s)[i]'hi).2.length - 1) ≤ A := by
    intro hqp i hi
    have hall_le1 : ∀ j : Fin g.blocks, eCls g j s ≤ 1 := by
      intro j
      have hle_sum : sumNat (fun r : Fin g.blocks => indNat (decide (1 ≤ eCls g r s))) (List.finRange g.blocks) = p := by
        dsimp only [p, activeBlocks]; rw [countP_eq_sumNat]; rfl
      have htot_e : sumNat (fun r : Fin g.blocks => eCls g r s) (List.finRange g.blocks) = q := sum_eCls_eq_eB g s
      by_cases hgt : 2 ≤ eCls g j s
      · exfalso
        have hge : sumNat (fun r : Fin g.blocks => indNat (decide (1 ≤ eCls g r s)) + (if r = j then 1 else 0)) (List.finRange g.blocks) ≤
            sumNat (fun r : Fin g.blocks => eCls g r s) (List.finRange g.blocks) := by
          apply sumNat_le; intro r _
          by_cases hrj : r = j
          · subst hrj; simp only [ite_true, indNat, show 1 ≤ eCls g r s by omega, decide_true]; omega
          · simp only [hrj, ite_false, Nat.add_zero, indNat]; by_cases h1 : 1 ≤ eCls g r s <;> simp [h1]
        rw [sumNat_add, sumNat_ite_eq j 1 _ (List.nodup_finRange _), if_pos (List.mem_finRange j)] at hge
        omega
      · omega
    let j0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
    have hcnt0 : (neutRows g s).countP (fun r => decide (r.1.1 = g.blockOrbit j0)) ≤ 1 := by
      have heq : (neutRows g s).countP (fun r => decide (r.1.1 = g.blockOrbit j0)) =
          (neutRows g s).countP (fun r => decide (r.1.1.val = j0.val)) := by
        rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro r _
        have : r.1.1 = g.blockOrbit j0 ↔ r.1.1.val = j0.val :=
          ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
        by_cases h1 : r.1.1 = g.blockOrbit j0
        · rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true (this.mp h1))]
        · have h2 : ¬ r.1.1.val = j0.val := fun h => h1 (this.mpr h)
          rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
      rw [heq, hrc_cls j0]; exact hall_le1 j0
    have := hdel_abs i hi ⟨g.blockOrbit j0, hcnt0⟩
    rwa [hrc_aB] at this
  have hpe := activeBlocks_le_eB g s
  have hpb := activeBlocks_le_blocks g s
  obtain ⟨hob2, hob3⟩ := rows_small_q_obstruction g.inB isPin hk1 (neutRows g s) hrc_w hpinB hdef
  refine ⟨hq2_of_h, by omega, hdel, ?_, ?_, ?_⟩
  · intro hb2 hh1
    by_cases hAh : A < h
    · have h4 := h4k (hrc_aB ▸ hAh)
      rw [hrc_aB, hrc_len] at h4
      have hbk : g.blocks ≤ k := nonfixed_block_count_le g
      have h1 : 4 * g.blocks * (h - A) ≤ q :=
        Nat.le_trans (Nat.mul_le_mul_right (h - A) (Nat.mul_le_mul_left 4 hbk)) h4
      have h2 : 8 * (h - A) ≤ 4 * g.blocks * (h - A) := by
        rw [show 8 = 4 * 2 from rfl]
        exact Nat.mul_le_mul_right (h - A) (Nat.mul_le_mul_left 4 hb2)
      have h3 : 4 * g.blocks * 1 ≤ 4 * g.blocks * (h - A) :=
        Nat.mul_le_mul_left (4 * g.blocks) (by omega)
      rw [Nat.mul_one] at h3
      split <;> omega
    · by_cases hqp : q = p
      · have hq2 := hq2_of_h hh1
        have hpos : 0 < (neutRows g s).length := by omega
        by_cases hA0 : A = h
        · exfalso
          have hd0 := hdel hqp
          have hall1 : ∀ r ∈ neutRows g s, r.2.length = 1 := by
            intro r hr; obtain ⟨i, rfl⟩ := mem_exists_fin_getElem (neutRows g s) hr; have hi := i.isLt
            have := hd0 i.val hi; have := (hrc_w _ (List.getElem_mem hi)).1; omega
          have hst_eq : sumNat (fun r => r.2.length) (neutRows g s) = q := by
            rw [sumNat_congr _ (fun _ => 1) _ hall1, sumNat_const, Nat.one_mul, hrc_len]
          omega
        · by_cases hA1 : A = h + 1
          · have hall2 : ∀ r ∈ neutRows g s, r.2.length - 1 ≤ 1 := by
              intro r hr; obtain ⟨i, rfl⟩ := mem_exists_fin_getElem (neutRows g s) hr; have hi := i.isLt
              have := hdel hqp i.val hi; omega
            have hA_le_q : A ≤ q := by
              dsimp only [A, q]; rw [← hrc_aB, ← hrc_len]
              have := sumNat_le (fun r => r.2.length - 1) (fun _ => 1) (neutRows g s) hall2
              rwa [sumNat_const, Nat.one_mul] at this
            by_cases hlt : h < g.blocks
            · simp only [hlt, ite_true]; omega
            · exfalso; omega
          · split <;> omega
      · split <;> omega
  · intro hb2 hh1 hh5
    have hq2 := hq2_of_h hh1
    by_cases h4 : 4 ≤ q
    · omega
    · by_cases h2e : q = 2
      · have := hob2 (by omega) hh1; omega
      · have hk2 : 2 ≤ k := Nat.le_trans (by omega : 2 ≤ g.blocks) (nonfixed_block_count_le g)
        have := hob3 (by omega) hk2 hh1 hh5; omega
  · intro hb3 hh5
    have hq2 := hq2_of_h (by omega)
    by_cases h4 : 4 ≤ q
    · omega
    · by_cases h2e : q = 2
      · have := hob2 (by omega) (by omega); omega
      · have hk2 : 2 ≤ k := Nat.le_trans (by omega : 2 ≤ g.blocks) (nonfixed_block_count_le g)
        have := hob3 (by omega) hk2 (by omega) (by omega); omega

/-- **Lemma C5 (Improved Constant-Free Neutral Budget)**:
    for `b ≥ 2, h ≥ 1`, `L(t) ≥ 4b^2 + 2(m - b) + (if h < b then h + 1 else h + 2)`. -/
theorem improved_neutral_budget {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen)
    (t : CloneTerm n) (ht : IsExactGuardFor g t) :
    4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) +
      (if g.hLen < g.blocks then g.hLen + 1 else g.hLen + 2) ≤ leafCount t := by
  let s := toNNF t
  let s' := prune g s
  obtain ⟨hval, hle, hlc, _, hpr⟩ := prune_spec g (fun _ => false) s
  have htop_s : valR g s = .top := by unfold valR; rw [toNNF_eval, guard_eval_rep_top ht]
  have htop' : valR g s' = .top := hval.trans htop_s
  have hpr' : IsPruned g s' := hpr (by rw [htop_s]; intro hc; cases hc)
  have hbot' : ∀ x : Word k n, (∀ v, false = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s' = .bot := by
    intro x _ hnm hnd
    apply mkLe_bot_eq
    have hb_s : evalNNF (embed x) s = .bot := by rw [toNNF_eval, guard_eval_other_bot ht hnm hnd]
    exact hb_s ▸ hle (embed x)
  have hred := leafCount_ge_reduced_pruned g s' htop' (fun x _ hnm hnd => hbot' x (fun _ h => by cases h) hnm hnd) hb
  have hc5 := (row_deletion_and_budget g (fun _ => false) s' hpr' htop' (fun _ h => by cases h) hbot').2.2.2.1 hb
  have hh_eq : (List.finRange n).countP (fun v => g.inB v && !false) = g.hLen := by
    unfold Cell.hLen Cell.neutralList; rw [length_filter_eq_countP]
    rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro v _; simp
  rw [hh_eq] at hc5
  have h5 := hc5 hh
  have htl := toNNF_leafCount t
  have hpe := activeBlocks_le_eB g s'
  unfold bB at hred; dsimp only [s', s] at hred h5 hlc hpe ⊢
  by_cases hlt : g.hLen < g.blocks <;> simp only [hlt, ite_true, ite_false] at h5 ⊢ <;> omega

/-- Immediate corollary of Lemma C5: at `b = 3, h = 3`, `L_min(k, g) ≥ 2n + 29`. -/
theorem b3_h3_lower_bound {k n : Nat} (g : Cell k n) (hb : g.blocks = 3) (hh : g.hLen = 3)
    (t : CloneTerm n) (ht : IsExactGuardFor g t) :
    2 * n + 29 ≤ leafCount t := by
  have h := improved_neutral_budget g (by omega) (by omega) t ht
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  rw [hb, hh] at h; rw [hb] at hbm; simp at h; omega

/-! ### 5. Theorem D: Universal Embedding `gammaUnivEmb` (`b ≥ 3, 3 ≤ q ≤ b`) -/

/-- Cyclic adjacency predicate on `Fin b` (`b ≥ 3`). -/
def isAdjFin {b : Nat} (hb : 1 ≤ b) (p r : Fin b) : Bool :=
  decide (cycShift hb p 1 = r ∨ cycShift hb r 1 = p)

/-- Unified factor list of `gammaUnivEmb` for `b ≥ 3, 3 ≤ q ≤ b`. -/
def gammaUnivFactors {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (E : Fin q → CloneTerm n) : List (CloneTerm n) :=
  let b := g.blocks
  let hb1 : 1 ≤ b := by omega
  let u (i : Fin b) : CloneTerm n := repLit g i
  let Q (i : Fin b) : CloneTerm n :=
    if h : i.val < q then .join (E ⟨i.val, h⟩) (u i) else nuTerm (u i)
  let Fs := (List.finRange b).map fun i =>
    let z := blockConj g i
    .join z (.meet (.invP z) (.join (u (cycShift hb1 i 1)) (u (cycShift hb1 i 2))))
  let Hs := (List.finRange b).map fun i =>
    .join (u (cycShift hb1 i 1)) (.meet (.invP (u (cycShift hb1 i 2))) (Q i))
  let pairs := allPairs (List.finRange b)
  let NNs := pairs.map fun pr => .join (.invP (u pr.1)) (.invP (u pr.2))
  let revPMs := pairs.map fun pr =>
    if cycShift hb1 pr.1 1 = pr.2 then .join (u pr.2) (.invP (u pr.1))
    else if cycShift hb1 pr.2 1 = pr.1 then .join (u pr.1) (.invP (u pr.2))
    else .join (u (cycShift hb1 pr.2 1)) (.invP (u (cycShift hb1 pr.1 1)))
  let Cs := (pairs.filter fun pr => !isAdjFin hb1 pr.1 pr.2).map fun pr =>
    .join (u (cycShift hb1 pr.1 1)) (.meet (.invP (u (cycShift hb1 pr.2 1))) (.join (u pr.1) (u pr.2)))
  Fs ++ Hs ++ NNs ++ revPMs ++ Cs

/-- **Theorem D — Universal embedding `gammaUnivEmb`** under `WeakSelectorBehaviour` (`b ≥ 3`). -/
def gammaUnivEmb {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (E : Fin q → CloneTerm n) : CloneTerm n :=
  match gammaUnivFactors g hb E with
  | [] => repLit g ⟨0, by omega⟩
  | hd :: tl => meetAll hd tl

private theorem count_adj_pairs (b : Nat) (hb : 3 ≤ b) :
    (allPairs (List.finRange b)).countP (fun pr => isAdjFin (by omega) pr.1 pr.2) = b := by
  have hb1 : 1 ≤ b := by omega
  let pairs := allPairs (List.finRange b)
  have h1 : pairs.countP (fun pr => isAdjFin hb1 pr.1 pr.2) =
      sumNat (fun i : Fin b => pairs.countP (fun pr => decide (pr = ordPair i (cycShift hb1 i 1)))) (List.finRange b) := by
    rw [countP_eq_sumNat, sumNat_congr (fun i => pairs.countP (fun pr => decide (pr = ordPair i (cycShift hb1 i 1))))
          (fun i => sumNat (fun pr => if decide (pr = ordPair i (cycShift hb1 i 1)) then 1 else 0) pairs) _
          (fun i _ => countP_eq_sumNat _ _), sumNat_swap]
    have hsw : sumNat (fun pr => sumNat (fun i => if pr = ordPair i (cycShift hb1 i 1) then 1 else 0) (List.finRange b)) pairs =
        sumNat (fun pr => if isAdjFin hb1 pr.1 pr.2 then 1 else 0) pairs := by
      apply sumNat_congr; intro pr hpr
      have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hpr
      by_cases hadj : isAdjFin hb1 pr.1 pr.2 = true
      · simp only [hadj, ite_true]
        rcases decide_eq_true_iff.mp hadj with h | h
        · have huniq : ∀ i : Fin b, pr = ordPair i (cycShift hb1 i 1) ↔ i = pr.1 := by
            intro i; constructor
            · intro he
              have hi := i.isLt
              unfold ordPair cycShift at he
              by_cases hlast : i.val + 1 < b
              · have hlti : i.val < (i.val + 1) % b := by rw [Nat.mod_eq_of_lt hlast]; omega
                simp only [hlti, ite_true] at he
                exact (congrArg Prod.fst he).symm
              · have hie : i.val = b - 1 := by omega
                have hlti : ¬ i.val < (i.val + 1) % b := by rw [show i.val + 1 = b by omega, Nat.mod_self]; omega
                simp only [hlti, ite_false] at he
                have hpr1 : pr.1.val = 0 := by have := congrArg (fun p => p.1.val) he; dsimp only at this; rw [show i.val + 1 = b by omega, Nat.mod_self] at this; exact this
                have hpr2 : pr.2.val = b - 1 := by have := congrArg (fun p => p.2.val) he; dsimp only at this; omega
                have hh := congrArg Fin.val h; simp only [cycShift, hpr1, hpr2, Nat.zero_add,
                  Nat.mod_eq_of_lt (by omega : 1 < b)] at hh; omega
            · intro he; subst he; rw [h]; unfold ordPair; simp [hlt]
          rw [sumNat_congr _ (fun i => if i = pr.1 then 1 else 0) _ (fun i _ => by
                by_cases e : i = pr.1
                · rw [if_pos ((huniq i).mpr e), if_pos e]
                · simp [e, show pr ≠ ordPair i (cycShift hb1 i 1) from fun h' => e ((huniq i).mp h')]),
              sumNat_ite_eq pr.1 1 _ (List.nodup_finRange b), if_pos (List.mem_finRange _)]
        · have huniq : ∀ i : Fin b, pr = ordPair i (cycShift hb1 i 1) ↔ i = pr.2 := by
            intro i; constructor
            · intro he
              have hi := i.isLt; have hpr1_lt := pr.1.isLt; have hpr2_lt := pr.2.isLt
              have hwrap : pr.2.val = b - 1 ∧ pr.1.val = 0 := by
                have hh := congrArg Fin.val h; simp only [cycShift] at hh
                by_cases hl : pr.2.val + 1 < b
                · rw [Nat.mod_eq_of_lt hl] at hh; omega
                · have e2 : pr.2.val = b - 1 := by omega
                  rw [show pr.2.val + 1 = b by omega, Nat.mod_self] at hh; exact ⟨e2, hh.symm⟩
              unfold ordPair cycShift at he
              by_cases hlast : i.val + 1 < b
              · have hlti : i.val < (i.val + 1) % b := by rw [Nat.mod_eq_of_lt hlast]; omega
                simp only [hlti, ite_true] at he
                have e1 : pr.1.val = i.val := congrArg (fun p => p.1.val) he
                have e2 : pr.2.val = i.val + 1 := by have := congrArg (fun p => p.2.val) he; dsimp only at this; rwa [Nat.mod_eq_of_lt hlast] at this
                omega
              · apply Fin.ext; omega
            · intro he; subst he; rw [h]; unfold ordPair
              simp [show ¬ pr.2.val < pr.1.val by omega]
          rw [sumNat_congr _ (fun i => if i = pr.2 then 1 else 0) _ (fun i _ => by
                by_cases e : i = pr.2
                · rw [if_pos ((huniq i).mpr e), if_pos e]
                · simp [e, show pr ≠ ordPair i (cycShift hb1 i 1) from fun h' => e ((huniq i).mp h')]),
              sumNat_ite_eq pr.2 1 _ (List.nodup_finRange b), if_pos (List.mem_finRange _)]
      · simp only [hadj, Bool.false_eq_true, ite_false]
        rw [sumNat_congr _ (fun _ => 0) _ (fun i _ => by
              have hne : pr ≠ ordPair i (cycShift hb1 i 1) := by
                intro he; apply hadj; rw [he]; unfold isAdjFin ordPair
                by_cases hlt' : i.val < (cycShift hb1 i 1).val <;> simp [hlt']
              simp [hne]),
            sumNat_const, Nat.zero_mul]
    rw [← hsw]; apply sumNat_congr; intro pr _
    apply sumNat_congr; intro i _; by_cases e : pr = ordPair i (cycShift hb1 i 1) <;> simp [e]
  rw [h1]
  have heach : ∀ i : Fin b, pairs.countP (fun pr => decide (pr = ordPair i (cycShift hb1 i 1))) = 1 := by
    intro i
    rw [countP_eq_beq _ _ (allPairs_nodup_of_pairwise _ (finRange_pairwise b))]
    have hmem : ordPair i (cycShift hb1 i 1) ∈ pairs := by
      have hne : i ≠ cycShift hb1 i 1 := (cycShift_ne_of_lt hb1 i (by omega) (by omega)).symm
      unfold ordPair; by_cases hlt : i.val < (cycShift hb1 i 1).val
      · simp only [hlt, ite_true]; exact mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange _) (List.mem_finRange _) hlt
      · simp only [hlt, ite_false]; exact mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange _) (List.mem_finRange _) (by
          have : i.val ≠ (cycShift hb1 i 1).val := fun e => hne (Fin.ext e); omega)
    rw [if_pos hmem]
  rw [sumNat_congr _ (fun _ => 1) _ (fun i _ => heach i), sumNat_const, Nat.one_mul, List.length_finRange]

private theorem gammaUnivFactors_ne_nil {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (E : Fin q → CloneTerm n) : gammaUnivFactors g hb E ≠ [] := by
  unfold gammaUnivFactors; intro h
  have := List.append_eq_nil_iff.mp h
  have h1 := List.append_eq_nil_iff.mp this.1
  have h2 := List.append_eq_nil_iff.mp h1.1
  have h3 := List.append_eq_nil_iff.mp h2.1
  have hl := congrArg List.length h3.1
  simp at hl; omega

private theorem gammaUnivEmb_leafCount_eq_sum {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (E : Fin q → CloneTerm n) :
    leafCount (gammaUnivEmb g hb E) = sumNat leafCount (gammaUnivFactors g hb E) := by
  unfold gammaUnivEmb
  cases hf : gammaUnivFactors g hb E with
  | nil => exact absurd hf (gammaUnivFactors_ne_nil g hb E)
  | cons hd tl => rw [leafCount_meetAll, sumNat_cons]

/-- **Theorem D (Leaf Count)**: `L(gammaUnivEmb) = 4b^2 + 2(m - b) + ∑ L(E_r) - q`. -/
theorem gammaUnivEmb_leafCount {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n) :
    leafCount (gammaUnivEmb g hb E) =
      4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) +
      sumNat (fun r => leafCount (E r)) (List.finRange q) - q := by
  rw [gammaUnivEmb_leafCount_eq_sum]
  unfold gammaUnivFactors
  simp only [sumNat_append, sumNat_map, leafCount, leafCount_blockConj, repLit]
  let b := g.blocks
  let hb1 : 1 ≤ b := by omega
  have hsF : sumNat (fun i : Fin b => g.blockSize i + (g.blockSize i + (1 + 1))) (List.finRange b) = 2 * g.mLen + 2 * b := by
    rw [sumNat_congr _ (fun i => 2 * g.blockSize i + 2) _ (fun i _ => by omega),
        sumNat_add, sumNat_mul_left, sumNat_const, List.length_finRange, g.sum_blockSize]
  have hsQ_split : ∀ (m : Nat) (hm : m ≤ b),
      sumNat (fun i : Fin m => if h : i.val < q then leafCount (E ⟨i.val, h⟩) + 1 else 2) (List.finRange m) =
        sumNat (fun r : Fin q => if r.val < m then leafCount (E r) else 0) (List.finRange q) +
        min m q + 2 * (m - q) := by
    intro m; induction m with
    | zero => intro _; simp [sumNat, sumNat_const]
    | succ m ih =>
        intro hm
        rw [List.finRange_succ_last, sumNat_append, sumNat_cons, sumNat_nil, sumNat_map]
        have hih := ih (by omega)
        have hstep : sumNat (fun r : Fin q => if r.val < m + 1 then leafCount (E r) else 0) (List.finRange q) =
            sumNat (fun r : Fin q => if r.val < m then leafCount (E r) else 0) (List.finRange q) +
            (if h : m < q then leafCount (E ⟨m, h⟩) else 0) := by
          by_cases hlt : m < q
          · simp only [hlt, dite_true]
            rw [sumNat_congr _ (fun r : Fin q => (if r.val < m then leafCount (E r) else 0) +
                (if r = ⟨m, hlt⟩ then leafCount (E ⟨m, hlt⟩) else 0)) _
              (fun r _ => by
                by_cases hr : r = ⟨m, hlt⟩
                · subst hr; simp
                · have hne : r.val ≠ m := fun e => hr (Fin.ext e)
                  by_cases hlm : r.val < m <;> simp [hlm, hr, show (r.val < m + 1) ↔ r.val < m from ⟨fun h => by omega, fun h => by omega⟩]),
              sumNat_add, sumNat_ite_eq ⟨m, hlt⟩ _ _ (List.nodup_finRange q), if_pos (List.mem_finRange _)]
          · simp only [hlt, dite_false, Nat.add_zero]
            apply sumNat_congr; intro r _; have := r.isLt; simp [show (r.val < m + 1) ↔ r.val < m from ⟨fun h => by omega, fun h => by omega⟩]
        rw [hstep]
        have hcast : sumNat (fun a : Fin m => if h : a.castSucc.val < q then leafCount (E ⟨a.castSucc.val, h⟩) + 1 else 2) (List.finRange m) =
            sumNat (fun i : Fin m => if h : i.val < q then leafCount (E ⟨i.val, h⟩) + 1 else 2) (List.finRange m) := by
          apply sumNat_congr; intro i _; rfl
        rw [hcast, hih]; simp only [Fin.val_last]
        by_cases hlt : m < q <;> simp only [hlt, dite_true, dite_false] <;> omega
  have hsH : sumNat (fun i : Fin b => 1 + (1 + leafCount (if h : i.val < q then .join (E ⟨i.val, h⟩) (.var (g.repCoord i)) else nuTerm (.var (g.repCoord i))))) (List.finRange b) + q =
      4 * b + sumNat (fun r => leafCount (E r)) (List.finRange q) := by
    rw [sumNat_congr _ (fun i : Fin b => 2 + (if h : i.val < q then leafCount (E ⟨i.val, h⟩) + 1 else 2)) _
      (fun i _ => by by_cases h : i.val < q <;> simp [h, nuTerm, leafCount, repLit]; omega),
      sumNat_add, sumNat_const, List.length_finRange, hsQ_split b (Nat.le_refl b)]
    have hall : sumNat (fun r : Fin q => if r.val < b then leafCount (E r) else 0) (List.finRange q) =
        sumNat (fun r => leafCount (E r)) (List.finRange q) := by
      apply sumNat_congr; intro r _; simp [show r.val < b by omega]
    rw [hall]; omega
  have hsNN : sumNat (fun _ : Fin b × Fin b => 1 + 1) (allPairs (List.finRange b)) = 2 * choose b 2 := by
    rw [sumNat_const, allPairs_length, List.length_finRange]
  have hsRev : sumNat (fun pr : Fin b × Fin b => leafCount (if cycShift hb1 pr.1 1 = pr.2 then .join (.var (g.repCoord pr.2)) (.invP (.var (g.repCoord pr.1)))
      else if cycShift hb1 pr.2 1 = pr.1 then .join (.var (g.repCoord pr.1)) (.invP (.var (g.repCoord pr.2)))
      else .join (.var (g.repCoord (cycShift hb1 pr.2 1))) (.invP (.var (g.repCoord (cycShift hb1 pr.1 1)))))) (allPairs (List.finRange b)) = 2 * choose b 2 := by
    rw [sumNat_congr _ (fun _ => 2) _ (fun pr _ => by split <;> (try split) <;> rfl),
        sumNat_const, allPairs_length, List.length_finRange]
  have hcntC : ((allPairs (List.finRange b)).filter (fun pr => !isAdjFin hb1 pr.1 pr.2)).length = choose b 2 - b := by
    rw [length_filter_eq_countP]
    have ha := countP_add_not (fun pr : Fin b × Fin b => isAdjFin hb1 pr.1 pr.2) (allPairs (List.finRange b))
    rw [allPairs_length, List.length_finRange, count_adj_pairs b hb] at ha; omega
  have hsC : sumNat (fun _ : Fin b × Fin b => 1 + (1 + (1 + 1)))
      ((allPairs (List.finRange b)).filter (fun pr => !isAdjFin hb1 pr.1 pr.2)) = 4 * (choose b 2 - b) := by
    rw [sumNat_const, hcntC]
  have hch := choose_two_mul_two b
  have hmul : b * (b - 1) + b = b * b := by
    calc b * (b - 1) + b = b * (b - 1) + b * 1 := by simp
      _ = b * ((b - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = b * b := by rw [Nat.sub_add_cancel hb1]
  have h4 : 4 * b * b = 4 * (b * b) := Nat.mul_assoc _ _ _
  have hbm : b ≤ g.mLen := g.blocks_le_mLen
  have hch_ge : b ≤ choose b 2 := by
    have : 2 * b ≤ b * (b - 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left b (by omega)
    omega
  dsimp only [b] at hsF hsH hsNN hsRev hsC hch hmul h4 hbm hch_ge ⊢
  rw [hsF, hsNN, hsRev, hsC]; omega

/-- **Theorem D (Semantic Exactness)**: `gammaUnivEmb` is exact for any `WeakSelectorBehaviour`. -/
theorem gammaUnivEmb_exact_semantic {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n)
    (hE : WeakSelectorBehaviour g.inB q E) :
    IsExactGuardFor g (gammaUnivEmb g hb E) := by
  let b := g.blocks
  let hb1 : 1 ≤ b := by omega
  let facs := gammaUnivFactors g hb E
  have hne_f := gammaUnivFactors_ne_nil g hb E
  have htop_of : ∀ x : Word k n, (∀ f ∈ facs, evalTerm (embed x) f = .top) → evalTerm (embed x) (gammaUnivEmb g hb E) = .top := by
    intro x hall; unfold gammaUnivEmb
    dsimp only [facs] at hall hne_f
    cases hf : gammaUnivFactors g hb E with
    | nil => exact absurd hf hne_f
    | cons hd tl =>
        exact (evalTerm_meetAll_top (embed x) hd tl).mpr ⟨hall hd (by rw [hf]; exact List.Mem.head _),
          fun t ht => hall t (by rw [hf]; exact List.Mem.tail _ ht)⟩
  have hneut_of : ∀ x : Word k n, (∀ f ∈ facs, evalTerm (embed x) f = .neut) → evalTerm (embed x) (gammaUnivEmb g hb E) = .neut := by
    intro x hall; unfold gammaUnivEmb
    dsimp only [facs] at hall hne_f
    cases hf : gammaUnivFactors g hb E with
    | nil => exact absurd hf hne_f
    | cons hd tl =>
        exact evalTerm_meetAll_eq_const (embed x) .neut hd tl (hall hd (by rw [hf]; exact List.Mem.head _))
          (fun t ht => hall t (by rw [hf]; exact List.Mem.tail _ ht))
  have hbot_of : ∀ x : Word k n, (∃ f ∈ facs, evalTerm (embed x) f = .bot) → evalTerm (embed x) (gammaUnivEmb g hb E) = .bot := by
    intro x ⟨f, hf, hfb⟩; unfold gammaUnivEmb
    dsimp only [facs] at hf hne_f
    cases hfl : gammaUnivFactors g hb E with
    | nil => exact absurd hfl hne_f
    | cons hd tl =>
        rw [hfl] at hf
        exact evalTerm_meetAll_bot (embed x) hd tl (by cases hf with | head => exact Or.inl hfb | tail _ hm => exact Or.inr ⟨f, hm, hfb⟩)
  have htwo_of : ∀ x : Word k n, ∀ a c : Mk k, Mk.isCarrierAtom a → Mk.isCarrierAtom c → a ≠ c →
      (∃ f1 ∈ facs, evalTerm (embed x) f1 = a) → (∃ f2 ∈ facs, evalTerm (embed x) f2 = c) →
      evalTerm (embed x) (gammaUnivEmb g hb E) = .bot := by
    intro x a c ha hc hne ⟨f1, hf1, e1⟩ ⟨f2, hf2, e2⟩; unfold gammaUnivEmb
    dsimp only [facs] at hf1 hf2 hne_f
    cases hfl : gammaUnivFactors g hb E with
    | nil => exact absurd hfl hne_f
    | cons hd tl =>
        rw [hfl] at hf1 hf2
        exact evalTerm_meetAll_bot_of_two_atoms (embed x) ha hc hne hd tl
          (by cases hf1 with | head => exact Or.inl e1 | tail _ hm => exact Or.inr ⟨f1, hm, e1⟩)
          (by cases hf2 with | head => exact Or.inl e2 | tail _ hm => exact Or.inr ⟨f2, hm, e2⟩)
  have hF_mem : ∀ i : Fin b,
      CloneTerm.join (blockConj g i) (.meet (.invP (blockConj g i))
        (.join (repLit g (cycShift hb1 i 1)) (repLit g (cycShift hb1 i 2)))) ∈ facs := fun i => by
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, List.mem_finRange i, rfl⟩)))
  have hH_mem : ∀ i : Fin b,
      CloneTerm.join (repLit g (cycShift hb1 i 1)) (.meet (.invP (repLit g (cycShift hb1 i 2)))
        (if h : i.val < q then .join (E ⟨i.val, h⟩) (repLit g i) else nuTerm (repLit g i))) ∈ facs := fun i => by
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, List.mem_finRange i, rfl⟩)))
  have hNN_mem : ∀ p r : Fin b, p.val < r.val →
      CloneTerm.join (.invP (repLit g p)) (.invP (repLit g r)) ∈ facs := fun p r hlt => by
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨(p, r), mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange p) (List.mem_finRange r) hlt, rfl⟩))
  have hRev_mem : ∀ p r : Fin b, p.val < r.val →
      (if cycShift hb1 p 1 = r then CloneTerm.join (repLit g r) (.invP (repLit g p))
       else if cycShift hb1 r 1 = p then .join (repLit g p) (.invP (repLit g r))
       else .join (repLit g (cycShift hb1 r 1)) (.invP (repLit g (cycShift hb1 p 1)))) ∈ facs := fun p r hlt => by
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨(p, r), mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange p) (List.mem_finRange r) hlt, rfl⟩)
  have hC_mem : ∀ p r : Fin b, p.val < r.val → isAdjFin hb1 p r = false →
      CloneTerm.join (repLit g (cycShift hb1 p 1))
        (.meet (.invP (repLit g (cycShift hb1 r 1))) (.join (repLit g p) (repLit g r))) ∈ facs := fun p r hlt hna => by
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map, List.mem_filter]
    exact Or.inr ⟨(p, r), ⟨mem_allPairs_of_lt _ (finRange_pairwise b) (List.mem_finRange p) (List.mem_finRange r) hlt, by simp [hna]⟩, rfl⟩
  have hneut_ge : ∀ a : Mk k, Mk.meet .neut (Mk.join a .neut) = .neut := fun a => by
    cases a with
    | bot => rw [Mk.join_bot_left, Mk.meet_self]
    | top => rw [Mk.join_top_left, Mk.meet_top_right]
    | neut => rw [Mk.join_self, Mk.meet_self]
    | atom o s => rw [Mk.join_ne_atoms (.atom o s) .neut trivial trivial (fun h => by cases h), Mk.meet_top_right]
  apply isExactGuardFor_of_cases
  · intro x hsc
    obtain ⟨hB, hcls, hnf, hdiff⟩ := (sameCell_iff_normLit g x).mp hsc
    have hZ : ∀ i, evalTerm (embed x) (blockConj g i) = evalTerm (embed x) (repLit g i) := fun i =>
      eval_blockConj_spec g x i (fun j hj => (hcls i j hj).trans (eval_repLit_eq_norm g x i).symm)
    have hu_nf : ∀ i, Mk.isNonFixed (evalTerm (embed x) (repLit g i)) := fun i =>
      (eval_repLit_eq_norm g x i).symm ▸ hnf i
    have hu_ne : ∀ i j : Fin b, i ≠ j → ∀ f1 f2 : Bool,
        Mk.invPBool f1 (evalTerm (embed x) (repLit g i)) ≠ Mk.invPBool f2 (evalTerm (embed x) (repLit g j)) := by
      intro i j hne f1 f2
      rw [eval_repLit_eq_norm, eval_repLit_eq_norm]
      cases hi : evalTerm (embed x) (normLit g (g.repCoord i)) with
      | bot | top | neut => have := hnf i; rw [hi] at this; cases this
      | atom o1 s1 =>
          cases hj : evalTerm (embed x) (normLit g (g.repCoord j)) with
          | bot | top | neut => have := hnf j; rw [hj] at this; cases this
          | atom o2 s2 =>
              have ho := hdiff i j hne o1 s1 o2 s2 hi hj
              simp only [Mk.invPBool_atom]; intro hc; exact ho (by injection hc)
    have hu_top : ∀ i : Fin b, Mk.join (evalTerm (embed x) (repLit g i)) (Mk.invP (evalTerm (embed x) (repLit g i))) = .top := fun i =>
      Mk.join_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (hu_nf i))
        (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hu_nf i)))
        (Mk.invP_ne_self_of_nonFixed _ (hu_nf i)).symm
    have hdj : ∀ i j : Fin b, i ≠ j → ∀ f1 f2 : Bool,
        Mk.join (Mk.invPBool f1 (evalTerm (embed x) (repLit g i))) (Mk.invPBool f2 (evalTerm (embed x) (repLit g j))) = .top :=
      fun i j hne f1 f2 => Mk.join_ne_atoms _ _
        (by cases f1 with | false => exact Mk.isCarrierAtom_of_nonFixed (hu_nf i) | true => exact Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hu_nf i)))
        (by cases f2 with | false => exact Mk.isCarrierAtom_of_nonFixed (hu_nf j) | true => exact Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hu_nf j)))
        (hu_ne i j hne f1 f2)
    apply htop_of x; intro f hf
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map, List.mem_filter] at hf
    rcases hf with (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨pr, hpr, rfl⟩) | ⟨pr, hpr, rfl⟩) | ⟨pr, ⟨hpr, hna⟩, rfl⟩
    · have hne12 : cycShift hb1 i 1 ≠ cycShift hb1 i 2 := by
        rw [show cycShift hb1 i 2 = cycShift hb1 (cycShift hb1 i 1) 1 by rw [cycShift_add]]
        exact (cycShift_ne_of_lt hb1 _ (by omega) (by omega)).symm
      have hj := hdj _ _ hne12 false false
      simp only [Mk.invPBool, Bool.false_eq_true, ite_false] at hj
      simp only [evalTerm, hZ, hj, Mk.meet_top_right, hu_top i]
    · have hne12 : cycShift hb1 i 1 ≠ cycShift hb1 i 2 := by
        rw [show cycShift hb1 i 2 = cycShift hb1 (cycShift hb1 i 1) 1 by rw [cycShift_add]]
        exact (cycShift_ne_of_lt hb1 _ (by omega) (by omega)).symm
      have hQt : evalTerm (embed x) (if h : i.val < q then .join (E ⟨i.val, h⟩) (repLit g i) else nuTerm (repLit g i)) = .top := by
        by_cases hlt : i.val < q
        · simp only [hlt, dite_true, evalTerm, hE.1 k x hB]
          exact Mk.join_ne_atoms .neut _ trivial (Mk.isCarrierAtom_of_nonFixed (hu_nf i))
            (fun hc => by have := hu_nf i; rw [← hc] at this; cases this)
        · simp only [hlt, dite_false, nuTerm, evalTerm, hu_top i]
      have hj := hdj _ _ hne12 false true
      simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at hj
      simp only [evalTerm, hQt, Mk.meet_top_right, hj]
    · have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hpr
      have hj := hdj pr.1 pr.2 (fun e => by have := congrArg Fin.val e; omega) true true
      simpa [evalTerm, Mk.invPBool] using hj
    · have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hpr
      have hne : pr.1 ≠ pr.2 := fun e => by have := congrArg Fin.val e; omega
      by_cases h1 : cycShift hb1 pr.1 1 = pr.2
      · simp only [h1, ite_true, evalTerm]; simpa [Mk.invPBool] using hdj pr.2 pr.1 hne.symm false true
      · by_cases h2 : cycShift hb1 pr.2 1 = pr.1
        · simp only [h1, h2, ite_false, ite_true, evalTerm]; simpa [Mk.invPBool] using hdj pr.1 pr.2 hne false true
        · simp only [h1, h2, ite_false, evalTerm]
          have hnes : cycShift hb1 pr.2 1 ≠ cycShift hb1 pr.1 1 := fun e => hne (cycShift_one_inj hb1 e).symm
          simpa [Mk.invPBool] using hdj _ _ hnes false true
    · have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise b) hpr
      have hne : pr.1 ≠ pr.2 := fun e => by have := congrArg Fin.val e; omega
      have hnes : cycShift hb1 pr.1 1 ≠ cycShift hb1 pr.2 1 := fun e => hne (cycShift_one_inj hb1 e)
      have hj1 := hdj pr.1 pr.2 hne false false
      have hj2 := hdj _ _ hnes false true
      simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at hj1 hj2
      simp only [evalTerm, hj1, Mk.meet_top_right, hj2]
  · intro x hd
    have hnorm_e : ∀ j, g.inB j = false → evalTerm (embed x) (normLit g j) = .neut := fun j hj =>
      (eval_normLit_eq_neut_iff g x j).mpr (hd j hj)
    have hue : ∀ i : Fin b, evalTerm (embed x) (repLit g i) = .neut := fun i =>
      (eval_repLit_eq_norm g x i).trans (hnorm_e _ (g.repCoord_inB_false i))
    have hZe : ∀ i : Fin b, evalTerm (embed x) (blockConj g i) = .neut := fun i =>
      (eval_blockConj_spec g x i (fun j hj => by
        rw [hnorm_e j (g.inBlock_inB_false (List.mem_filter.mp hj).2), hue i])).trans (hue i)
    apply hneut_of x; intro f hf
    simp only [facs, gammaUnivFactors, List.mem_append, List.mem_map, List.mem_filter] at hf
    rcases hf with (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨pr, _, rfl⟩) | ⟨pr, _, rfl⟩) | ⟨pr, _, rfl⟩
    · simp only [evalTerm, hZe, hue, Mk.invP, Mk.join_self, Mk.meet_self]
    · simp only [evalTerm, hue, Mk.invP]
      by_cases hlt : i.val < q
      · simp only [hlt, dite_true, evalTerm, hue, hneut_ge, Mk.join_self]
      · simp only [hlt, dite_false, nuTerm, evalTerm, hue, Mk.invP, Mk.join_self, Mk.meet_self]
    · simp only [evalTerm, hue, Mk.invP, Mk.join_self]
    · split <;> (try split) <;> simp only [evalTerm, hue, Mk.invP, Mk.join_self]
    · simp only [evalTerm, hue, Mk.invP, Mk.join_self, Mk.meet_self]
  · intro x hns hnd
    have hchk_blocks := all_true_or_false (fun i : Fin b => !decide (evalTerm (embed x) (blockConj g i) = .bot)) (List.finRange b)
    rcases hchk_blocks with hall_ok | ⟨i, _, hi_bad⟩
    · have hZ_ok : ∀ i : Fin b, evalTerm (embed x) (blockConj g i) = evalTerm (embed x) (repLit g i) ∧
          ∀ j ∈ g.blockList i, evalTerm (embed x) (normLit g j) = evalTerm (embed x) (normLit g (g.repCoord i)) := by
        intro i
        rcases eval_blockConj_cases g x i with ⟨hc, he⟩ | hbot
        · exact ⟨he, fun j hj => (hc j hj).trans (eval_repLit_eq_norm g x i)⟩
        · exfalso; have := hall_ok i (List.mem_finRange i); simp [hbot] at this
      let u (i : Fin b) : Mk k := evalTerm (embed x) (repLit g i)
      have hua : ∀ i, Mk.isCarrierAtom (u i) := fun i => by dsimp only [u]; rw [eval_repLit_eq_norm g x i]; exact eval_normLit_atom g x (g.repCoord i)
      have hpm_cover : ∀ a c : Fin b, a ≠ c → Mk.isNonFixed (u a) → u a = Mk.invP (u c) →
          ∃ f ∈ facs, evalTerm (embed x) f = u a := by
        intro a c hne _ huc
        have habs : ∀ T : Mk k, Mk.join (u a) (Mk.meet (Mk.invP (u c)) T) = u a := fun T => by
          rw [← huc, Mk.join_meet_absorb]
        by_cases h1 : cycShift hb1 a 1 = c
        · refine ⟨_, hH_mem (cycPred hb1 a), ?_⟩
          simp only [evalTerm, cycShift_cycPred]
          rw [show cycShift hb1 (cycPred hb1 a) 2 = c by rw [show (2 : Nat) = 1 + 1 from rfl, ← cycShift_add, cycShift_cycPred, h1]]
          exact habs _
        · by_cases h2 : cycShift hb1 c 1 = a
          · by_cases hlt : a.val < c.val
            · refine ⟨_, hRev_mem a c hlt, ?_⟩
              simp only [h1, h2, ite_false, ite_true, evalTerm]
              change Mk.join (u a) (Mk.invP (u c)) = u a; rw [← huc, Mk.join_self]
            · have hlt' : c.val < a.val := by have : a.val ≠ c.val := fun e => hne (Fin.ext e); omega
              refine ⟨_, hRev_mem c a hlt', ?_⟩
              simp only [h2, ite_true, evalTerm]
              change Mk.join (u a) (Mk.invP (u c)) = u a; rw [← huc, Mk.join_self]
          · let p0 := cycPred hb1 a; let r0 := cycPred hb1 c
            have hne0 : p0 ≠ r0 := fun e => hne (by have := congrArg (cycShift hb1 · 1) e; rwa [cycShift_cycPred, cycShift_cycPred] at this)
            have h1' : cycShift hb1 p0 1 ≠ r0 := fun e => by
              rw [cycShift_cycPred] at e; apply h1; rw [e, cycShift_cycPred]
            have h2' : cycShift hb1 r0 1 ≠ p0 := fun e => by
              rw [cycShift_cycPred] at e; apply h2; rw [e, cycShift_cycPred]
            by_cases hlt : p0.val < r0.val
            · have hna : isAdjFin hb1 p0 r0 = false := by simp [isAdjFin, h1', h2']
              refine ⟨_, hC_mem p0 r0 hlt hna, ?_⟩
              simp only [evalTerm, p0, r0, cycShift_cycPred]; exact habs _
            · have hlt' : r0.val < p0.val := by have : p0.val ≠ r0.val := fun e => hne0 (Fin.ext e); omega
              refine ⟨_, hRev_mem r0 p0 hlt', ?_⟩
              rw [if_neg h2', if_neg h1']; simp only [evalTerm, p0, r0, cycShift_cycPred]
              change Mk.join (u a) (Mk.invP (u c)) = u a; rw [← huc, Mk.join_self]
      have hopp_chk := all_true_or_false (fun a : Fin b => (List.finRange b).all (fun c =>
        !(decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = Mk.invP (u c))))) (List.finRange b)
      rcases hopp_chk with hno_opp | ⟨a, _, ha_opp⟩
      · have hno_opp' : ∀ a c : Fin b, a ≠ c → Mk.isNonFixed (u a) → u a ≠ Mk.invP (u c) := by
          intro a c hne hnf he
          have h := List.all_eq_true.mp (hno_opp a (List.mem_finRange a)) c (List.mem_finRange c)
          rw [decide_eq_true hne, (Mk.isNonFixed_iff_bool _).mp hnf, decide_eq_true he] at h; cases h
        have hsame_chk := all_true_or_false (fun a : Fin b => (List.finRange b).all (fun c =>
          !(decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = u c)))) (List.finRange b)
        rcases hsame_chk with hno_same | ⟨a, _, ha_same⟩
        · have hdiff : ∀ a c : Fin b, a ≠ c → ∀ oa sa oc sc,
              evalTerm (embed x) (normLit g (g.repCoord a)) = .atom oa sa →
              evalTerm (embed x) (normLit g (g.repCoord c)) = .atom oc sc → oa ≠ oc := by
            intro a c hne oa sa oc sc ha' hc' ho; subst ho
            have hua' : u a = .atom oa sa := (eval_repLit_eq_norm g x a).trans ha'
            have huc' : u c = .atom oa sc := (eval_repLit_eq_norm g x c).trans hc'
            by_cases hs : sa = sc
            · subst hs
              have h := List.all_eq_true.mp (hno_same a (List.mem_finRange a)) c (List.mem_finRange c)
              rw [decide_eq_true hne, (Mk.isNonFixed_iff_bool _).mp (by rw [hua']; trivial), decide_eq_true (hua'.trans huc'.symm)] at h; cases h
            · exact hno_opp' a c hne (by rw [hua']; trivial) (by rw [hua', huc', Mk.invP]; cases sa <;> cases sc <;> simp_all)
          rcases all_true_or_false (fun i : Fin b => !decide (u i = .neut)) (List.finRange b) with hfull | ⟨i0, _, hi0⟩
          · have hnf_all : ∀ i : Fin b, Mk.isNonFixed (u i) := fun i => by
              have hne : u i ≠ .neut := by have := hfull i (List.mem_finRange i); simpa using this
              cases h : u i with
              | bot | top => have := hua i; rw [h] at this; cases this
              | neut => exact absurd h hne
              | atom _ _ => trivial
            have hB : ∃ v, g.inB v = true ∧ x v ≠ none := by
              rcases all_true_or_false (fun v => !g.inB v || (x v).isNone) (List.finRange n) with ha | ⟨v, _, hv⟩
              · exfalso; apply hns; rw [sameCell_iff_normLit]
                refine ⟨fun w hw => by
                  have := ha w (List.mem_finRange w); simp only [hw, Bool.not_true, Bool.false_or] at this
                  exact Option.isNone_iff_eq_none.mp this,
                  fun i => (hZ_ok i).2, fun i => (eval_repLit_eq_norm g x i) ▸ hnf_all i, hdiff⟩
              · cases hgb : g.inB v <;> simp only [hgb, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hv
                · cases hv
                · exact ⟨v, hgb, fun hn => by simp [hn] at hv⟩
            have hH_fire : ∀ r : Fin q, evalTerm (embed x) (E r) = .bot →
                evalTerm (embed x) (CloneTerm.join (repLit g (cycShift hb1 ⟨r.val, by omega⟩ 1))
                  (.meet (.invP (repLit g (cycShift hb1 ⟨r.val, by omega⟩ 2)))
                    (if h : r.val < q then .join (E ⟨r.val, h⟩) (repLit g ⟨r.val, by omega⟩) else nuTerm (repLit g ⟨r.val, by omega⟩)))) =
                u (cycShift hb1 ⟨r.val, by omega⟩ 1) := by
              intro r hrb
              have hne20 : cycShift hb1 ⟨r.val, by omega⟩ 2 ≠ ⟨r.val, by omega⟩ := cycShift_ne_of_lt hb1 _ (by omega) (by omega)
              have hne_m : Mk.invP (u (cycShift hb1 ⟨r.val, by omega⟩ 2)) ≠ u ⟨r.val, by omega⟩ :=
                fun he => hno_opp' ⟨r.val, by omega⟩ _ hne20.symm (hnf_all _) he.symm
              simp only [evalTerm, r.isLt, dite_true, hrb, Mk.join_bot_left]
              change Mk.join (u _) (Mk.meet (Mk.invP (u _)) (u _)) = u _
              rw [Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf_all _)))
                  (Mk.isCarrierAtom_of_nonFixed (hnf_all _)) hne_m, Mk.join_bot_right]
            obtain ⟨r1, r2, hne, hb1_, hb2_⟩ := hE.2 k x hB
            let j1 : Fin b := ⟨r1.val, by omega⟩; let j2 : Fin b := ⟨r2.val, by omega⟩
            have hnej : cycShift hb1 j1 1 ≠ cycShift hb1 j2 1 := fun e =>
              hne (Fin.ext (congrArg (Fin.val : Fin b → Nat) (cycShift_one_inj hb1 e)))
            have hnea : u (cycShift hb1 j1 1) ≠ u (cycShift hb1 j2 1) := by
              intro he
              have := List.all_eq_true.mp (hno_same (cycShift hb1 j1 1) (List.mem_finRange _)) (cycShift hb1 j2 1) (List.mem_finRange _)
              rw [decide_eq_true hnej, (Mk.isNonFixed_iff_bool _).mp (hnf_all _), decide_eq_true he] at this; cases this
            exact htwo_of x _ _ (hua _) (hua _) hnea ⟨_, hH_mem j1, hH_fire r1 hb1_⟩ ⟨_, hH_mem j2, hH_fire r2 hb2_⟩
          · have hi0e : u i0 = .neut := by simpa using hi0
            have hF_i0 : ∃ f ∈ facs, evalTerm (embed x) f = .neut := by
              refine ⟨_, hF_mem i0, ?_⟩
              simp only [evalTerm, (hZ_ok i0).1]; change Mk.join (u i0) (Mk.meet (Mk.invP (u i0)) _) = .neut
              rw [hi0e, Mk.invP]
              have hle : ∀ a : Mk k, Mk.join .neut (Mk.meet .neut a) = .neut := fun a => by
                cases a with
                | bot => rw [Mk.meet_bot_right, Mk.join_bot_right]
                | top => rw [Mk.meet_top_right, Mk.join_self]
                | neut => rw [Mk.meet_self, Mk.join_self]
                | atom o s => rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h), Mk.join_bot_right]
              exact hle _
            have hkill_nf : ∀ j : Fin b, Mk.isNonFixed (u j) → (∃ f ∈ facs, evalTerm (embed x) f = u j) →
                evalTerm (embed x) (gammaUnivEmb g hb E) = .bot := fun j hnf hf =>
              htwo_of x .neut (u j) trivial (hua j) (fun he => by rw [← he] at hnf; cases hnf) hF_i0 hf
            have hex_occ : ∃ i1 : Fin b, Mk.isNonFixed (u i1) := by
              rcases all_true_or_false (fun i : Fin b => decide (u i = .neut)) (List.finRange b) with hall_e | ⟨i1, _, hi1⟩
              · exfalso; apply hnd; intro j hj
                cases hrj : g.rep j with
                | none => simp [Cell.inB, hrj] at hj
                | some ob =>
                    let r : Fin b := ⟨ob.1.val, g.orbit_lt_blocks j ob.1 ob.2 hrj⟩
                    have hmem : j ∈ g.blockList r := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [Cell.inBlock, hrj, r]⟩
                    rw [← eval_normLit_eq_neut_iff g x j, (hZ_ok r).2 j hmem, ← eval_repLit_eq_norm]
                    exact decide_eq_true_iff.mp (hall_e r (List.mem_finRange r))
              · have hne : u i1 ≠ .neut := by simpa using hi1
                cases h : u i1 with
                | bot | top => have := hua i1; rw [h] at this; cases this
                | neut => exact absurd h hne
                | atom _ _ => exact ⟨i1, by rw [h]; trivial⟩
            obtain ⟨i1, hi1_nf⟩ := hex_occ
            rcases all_true_or_false (fun p : Fin b => !(decide (u p = .neut) && decide (u (cycShift hb1 p 1) = .neut))) (List.finRange b) with hno_consec | ⟨p, _, hp_c⟩
            · rcases all_true_or_false (fun r : Fin b => decide (r = i0) || !decide (u r = .neut)) (List.finRange b) with huniq | ⟨r, _, hr_m⟩
              · have hocc_ne : ∀ j : Fin b, j ≠ i0 → Mk.isNonFixed (u j) := by
                  intro j hj
                  have h := huniq j (List.mem_finRange j)
                  simp only [hj, decide_false, Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not] at h
                  cases hu' : u j with
                  | bot | top => have := hua j; rw [hu'] at this; cases this
                  | neut => exact absurd hu' h
                  | atom _ _ => trivial
                have hfire_H_i0 : ∀ (Qval : Mk k), (Qval = .neut ∨ Qval = .bot) →
                    evalTerm (embed x) (if h : i0.val < q then .join (E ⟨i0.val, h⟩) (repLit g i0) else nuTerm (repLit g i0)) = Qval →
                    evalTerm (embed x) (gammaUnivEmb g hb E) = .bot := by
                  intro Qval hQv hQe
                  have hne1 : cycShift hb1 i0 1 ≠ i0 := cycShift_ne_of_lt hb1 i0 (by omega) (by omega)
                  have hne2 : cycShift hb1 i0 2 ≠ i0 := cycShift_ne_of_lt hb1 i0 (by omega) (by omega)
                  apply hkill_nf (cycShift hb1 i0 1) (hocc_ne _ hne1)
                  refine ⟨_, hH_mem i0, ?_⟩
                  simp only [evalTerm, hQe]
                  change Mk.join (u _) (Mk.meet (Mk.invP (u _)) Qval) = u _
                  rcases hQv with rfl | rfl
                  · rw [Mk.meet_ne_atoms _ .neut (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hocc_ne _ hne2))) trivial
                        (fun hc => by have := Mk.isNonFixed_invP (hocc_ne _ hne2); rw [hc] at this; cases this), Mk.join_bot_right]
                  · rw [Mk.meet_bot_right, Mk.join_bot_right]
                by_cases hltq : i0.val < q
                · let r0 : Fin q := ⟨i0.val, hltq⟩
                  by_cases he0 : evalTerm (embed x) (E r0) = .neut ∨ evalTerm (embed x) (E r0) = .bot
                  · exact hfire_H_i0 .neut (Or.inl rfl) (by
                      simp only [hltq, dite_true, evalTerm]; change Mk.join (evalTerm (embed x) (E r0)) (u i0) = .neut
                      rw [hi0e]; rcases he0 with h | h <;> rw [h]
                      · exact Mk.join_self _
                      · exact Mk.join_bot_left _)
                  · have hB : ∃ v, g.inB v = true ∧ x v ≠ none := by
                      rcases all_true_or_false (fun v => !g.inB v || (x v).isNone) (List.finRange n) with ha | ⟨v, _, hv⟩
                      · exfalso; apply he0; left; exact hE.1 k x (fun w hw => by
                          have := ha w (List.mem_finRange w); simp only [hw, Bool.not_true, Bool.false_or] at this
                          exact Option.isNone_iff_eq_none.mp this) r0
                      · cases hgb : g.inB v <;> simp only [hgb, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hv
                        · cases hv
                        · exact ⟨v, hgb, fun hn => by simp [hn] at hv⟩
                    obtain ⟨r1, r2, hne, hb1_, hb2_⟩ := hE.2 k x hB
                    let j1 : Fin b := ⟨r1.val, by omega⟩; let j2 : Fin b := ⟨r2.val, by omega⟩
                    have hpick : ∃ r : Fin q, evalTerm (embed x) (E r) = .bot ∧ cycShift hb1 ⟨r.val, by omega⟩ 1 ≠ i0 := by
                      by_cases h1 : cycShift hb1 j1 1 = i0
                      · refine ⟨r2, hb2_, fun h2 => hne (Fin.ext (congrArg (Fin.val : Fin b → Nat) (cycShift_one_inj hb1 (h1.trans h2.symm))))⟩
                      · exact ⟨r1, hb1_, h1⟩
                    obtain ⟨rp, hrpb, hrp1⟩ := hpick
                    let jp : Fin b := ⟨rp.val, by omega⟩
                    have hjp_ne : jp ≠ i0 := fun he => he0 (Or.inr (by
                      have : rp = r0 := Fin.ext (congrArg (Fin.val : Fin b → Nat) he); rwa [← this]))
                    apply hkill_nf (cycShift hb1 jp 1) (hocc_ne _ hrp1)
                    refine ⟨_, hH_mem jp, ?_⟩
                    have hjp_lt : jp.val < q := rp.isLt
                    have hrpeq : (⟨jp.val, hjp_lt⟩ : Fin q) = rp := Fin.ext rfl
                    simp only [evalTerm, hjp_lt, dite_true, hrpeq, hrpb, Mk.join_bot_left]
                    change Mk.join (u _) (Mk.meet (Mk.invP (u _)) (u jp)) = u _
                    by_cases h2 : cycShift hb1 jp 2 = i0
                    · rw [h2, hi0e, Mk.invP, Mk.meet_ne_atoms .neut (u jp) trivial (Mk.isCarrierAtom_of_nonFixed (hocc_ne jp hjp_ne))
                          (fun hc => by have := hocc_ne jp hjp_ne; rw [← hc] at this; cases this), Mk.join_bot_right]
                    · have hne20 : cycShift hb1 jp 2 ≠ jp := cycShift_ne_of_lt hb1 jp (by omega) (by omega)
                      have hne_m : Mk.invP (u (cycShift hb1 jp 2)) ≠ u jp :=
                        fun hc => hno_opp' jp _ hne20.symm (hocc_ne jp hjp_ne) hc.symm
                      rw [Mk.meet_ne_atoms _ _ (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hocc_ne _ h2)))
                          (Mk.isCarrierAtom_of_nonFixed (hocc_ne jp hjp_ne)) hne_m, Mk.join_bot_right]
                · exact hfire_H_i0 .neut (Or.inl rfl) (by
                    simp only [hltq, dite_false, nuTerm, evalTerm]; change Mk.join (u i0) (Mk.invP (u i0)) = .neut
                    rw [hi0e, Mk.invP, Mk.join_self])
              · have hre : r ≠ i0 ∧ u r = .neut := by
                  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at hr_m
                  exact hr_m
                have hno_c : ∀ a : Fin b, u a = .neut → u (cycShift hb1 a 1) ≠ .neut := fun a ha h1 => by
                  have := hno_consec a (List.mem_finRange a); simp [ha, h1] at this
                have hna : isAdjFin hb1 i0 r = false := by
                  simp only [isAdjFin, decide_eq_false_iff_not]
                  rintro (h | h)
                  · exact hno_c i0 hi0e (h ▸ hre.2)
                  · exact hno_c r hre.2 (h ▸ hi0e)
                have hnf_of : ∀ a : Fin b, u a ≠ .neut → Mk.isNonFixed (u a) := fun a ha => by
                  cases h : u a with
                  | bot | top => have := hua a; rw [h] at this; cases this
                  | neut => exact absurd h ha
                  | atom _ _ => trivial
                by_cases hlt : i0.val < r.val
                · apply hkill_nf (cycShift hb1 i0 1) (hnf_of _ (hno_c i0 hi0e))
                  refine ⟨_, hC_mem i0 r hlt hna, ?_⟩
                  simp only [evalTerm]; change Mk.join (u _) (Mk.meet (Mk.invP (u _)) (Mk.join (u i0) (u r))) = u _
                  rw [hi0e, hre.2, Mk.join_self, Mk.meet_ne_atoms _ .neut
                      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf_of _ (hno_c r hre.2)))) trivial
                      (fun hc => by have := Mk.isNonFixed_invP (hnf_of _ (hno_c r hre.2)); rw [hc] at this; cases this),
                      Mk.join_bot_right]
                · have hlt' : r.val < i0.val := by have : r.val ≠ i0.val := fun e => hre.1 (Fin.ext e); omega
                  have hna' : isAdjFin hb1 r i0 = false := by simp only [isAdjFin, decide_eq_false_iff_not] at hna ⊢; exact fun h => hna h.symm
                  apply hkill_nf (cycShift hb1 r 1) (hnf_of _ (hno_c r hre.2))
                  refine ⟨_, hC_mem r i0 hlt' hna', ?_⟩
                  simp only [evalTerm]; change Mk.join (u _) (Mk.meet (Mk.invP (u _)) (Mk.join (u r) (u i0))) = u _
                  rw [hre.2, hi0e, Mk.join_self, Mk.meet_ne_atoms _ .neut
                      (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP (hnf_of _ (hno_c i0 hi0e)))) trivial
                      (fun hc => by have := Mk.isNonFixed_invP (hnf_of _ (hno_c i0 hi0e)); rw [hc] at this; cases this),
                      Mk.join_bot_right]
            · have hpe : u p = .neut ∧ u (cycShift hb1 p 1) = .neut := by simpa using hp_c
              -- Walk backwards from p until hitting a non-neutral entry (bounded by b steps).
              have hfind : ∀ (fuel : Nat) (cur : Fin b), u cur = .neut → u (cycShift hb1 cur 1) = .neut →
                  (∃ s : Fin b, s.val < fuel ∧ u (cycShift hb1 cur (b - s.val)) ≠ .neut) →
                  ∃ q0 : Fin b, u q0 ≠ .neut ∧ u (cycShift hb1 q0 1) = .neut ∧ u (cycShift hb1 q0 2) = .neut := by
                intro fuel; induction fuel with
                | zero => intro _ _ _ ⟨s, hs, _⟩; cases hs
                | succ m ih =>
                    intro cur hc0 hc1 ⟨s, hs, hsn⟩
                    by_cases hprev : u (cycPred hb1 cur) = .neut
                    · apply ih (cycPred hb1 cur) hprev (by rwa [cycShift_cycPred])
                      by_cases hs0 : s.val = 0
                      · exfalso; rw [hs0, Nat.sub_zero] at hsn
                        have : cycShift hb1 cur b = cur := by apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt cur.isLt]
                        rw [this] at hsn; exact hsn hc0
                      · by_cases hs1 : s.val = 1
                        · exfalso; rw [hs1] at hsn
                          exact hsn hprev
                        · refine ⟨⟨s.val - 1, by omega⟩, by dsimp; omega, ?_⟩
                          have heq : cycShift hb1 (cycPred hb1 cur) (b - (s.val - 1)) = cycShift hb1 cur (b - s.val) := by
                            apply Fin.ext; simp only [cycShift, cycPred]
                            have h1 := cur.isLt; have h2 := s.isLt
                            rw [Nat.mod_add_mod, show cur.val + (b - 1) + (b - (s.val - 1)) = cur.val + (b - s.val) + 1 * b by omega,
                                Nat.add_mul_mod_self_right]
                          rwa [heq]
                    · exact ⟨cycPred hb1 cur, hprev, by rwa [cycShift_cycPred],
                        by rwa [show (2 : Nat) = 1 + 1 from rfl, ← cycShift_add, cycShift_cycPred]⟩
              let sv : Nat := (b + p.val - i1.val) % b
              have hshift_eq : cycShift hb1 p (b - sv) = i1 := by
                apply Fin.ext; simp only [cycShift]
                have hpv := p.isLt; have hi1v := i1.isLt
                have hsv : sv < b := Nat.mod_lt _ hb1
                by_cases hge : i1.val ≤ p.val
                · have : sv = p.val - i1.val := by
                    dsimp only [sv]; rw [show b + p.val - i1.val = (p.val - i1.val) + 1 * b by omega,
                      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                  rw [this, show p.val + (b - (p.val - i1.val)) = i1.val + 1 * b by omega,
                      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1v]
                · have : sv = b + p.val - i1.val := Nat.mod_eq_of_lt (by omega)
                  rw [this, show p.val + (b - (b + p.val - i1.val)) = i1.val by omega, Nat.mod_eq_of_lt hi1v]
              obtain ⟨q0, hq0n, hq1e, hq2e⟩ := hfind b p hpe.1 hpe.2
                ⟨⟨sv, Nat.mod_lt _ hb1⟩, Nat.mod_lt _ hb1, by rw [hshift_eq]; intro hc; rw [hc] at hi1_nf; cases hi1_nf⟩
              have hq0_nf : Mk.isNonFixed (u q0) := by
                cases h : u q0 with
                | bot | top => have := hua q0; rw [h] at this; cases this
                | neut => exact absurd h hq0n
                | atom _ _ => trivial
              apply hkill_nf q0 hq0_nf
              refine ⟨_, hF_mem q0, ?_⟩
              simp only [evalTerm, (hZ_ok q0).1]
              change Mk.join (u q0) (Mk.meet (Mk.invP (u q0)) (Mk.join (u _) (u _))) = u q0
              rw [hq1e, hq2e, Mk.join_self, Mk.meet_ne_atoms _ .neut
                  (Mk.isCarrierAtom_of_nonFixed (Mk.isNonFixed_invP hq0_nf)) trivial
                  (fun hc => by have := Mk.isNonFixed_invP hq0_nf; rw [hc] at this; cases this),
                  Mk.join_bot_right]
        · have hex_same : ∃ c ∈ List.finRange b, (!(decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = u c))) = false := by
            rcases all_true_or_false (fun c => !(decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = u c))) (List.finRange b) with hall | hex
            · exact absurd (List.all_eq_true.mpr hall) (by rw [ha_same]; decide)
            · exact hex
          obtain ⟨c, _, hc_same⟩ := hex_same
          have hc_t : (decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = u c)) = true := by cases h' : decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = u c) <;> rw [h'] at hc_same <;> simp at hc_same ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_t
          obtain ⟨⟨hne, hnf_b⟩, huc⟩ := hc_t
          have hnf := (Mk.isNonFixed_iff_bool _).mpr hnf_b
          have hnn : ∃ f ∈ facs, evalTerm (embed x) f = Mk.invP (u a) := by
            by_cases hlt : a.val < c.val
            · exact ⟨_, hNN_mem a c hlt, by simp only [evalTerm]; change Mk.join (Mk.invP (u a)) (Mk.invP (u c)) = _; rw [← huc, Mk.join_self]⟩
            · have hlt' : c.val < a.val := by have : a.val ≠ c.val := fun e => hne (Fin.ext e); omega
              exact ⟨_, hNN_mem c a hlt', by simp only [evalTerm]; change Mk.join (Mk.invP (u c)) (Mk.invP (u a)) = _; rw [← huc, Mk.join_self]⟩
          have hkill_j : ∀ j r : Fin b, j ≠ a → r ≠ a →
              (∃ f ∈ facs, evalTerm (embed x) f = Mk.join (u j) (Mk.meet (Mk.invP (u r)) (u a))) →
              evalTerm (embed x) (gammaUnivEmb g hb E) = .bot := by
            intro j r hja hra ⟨f, hf, hfe⟩
            have hne_r : Mk.invP (u r) ≠ u a := fun e => hno_opp' a r hra.symm hnf e.symm
            have hne_j : u j ≠ Mk.invP (u a) := by
              intro e
              cases hj : u j with
              | bot | top => have := hua j; rw [hj] at this; cases this
              | neut => rw [hj] at e; have := Mk.isNonFixed_invP hnf; rw [← e] at this; cases this
              | atom _ _ => exact hno_opp' j a hja (by rw [hj]; trivial) e
            rw [Mk.meet_ne_atoms _ _ ((Mk.isCarrierAtom_invP_iff _).mpr (hua r)) (hua a) hne_r, Mk.join_bot_right] at hfe
            exact htwo_of x (Mk.invP (u a)) (u j) ((Mk.isCarrierAtom_invP_iff _).mpr (hua a)) (hua j) hne_j.symm hnn ⟨f, hf, hfe⟩
          by_cases h1 : cycShift hb1 a 1 = c
          · let j := cycPred hb1 a
            have hja : j ≠ a := fun e => cycShift_ne_of_lt hb1 a (by omega : 1 ≤ 1) (by omega : 1 < b) ((congrArg (cycShift hb1 · 1) e.symm).trans (cycShift_cycPred hb1 a))
            exact hkill_j j j hja hja ⟨_, hF_mem j, by
              simp only [evalTerm, (hZ_ok j).1, j, cycShift_cycPred,
                show cycShift hb1 (cycPred hb1 a) 2 = c by rw [show (2 : Nat) = 1 + 1 from rfl, ← cycShift_add, cycShift_cycPred, h1]]
              change Mk.join (u (cycPred hb1 a)) (Mk.meet (Mk.invP (u (cycPred hb1 a))) (Mk.join (u a) (u c))) = _; rw [← huc, Mk.join_self]⟩
          · by_cases h2 : cycShift hb1 c 1 = a
            · let j := cycPred hb1 c
              have hja : j ≠ a := fun e => by
                have h2' : cycShift hb1 a 1 = c := by rw [← e]; exact cycShift_cycPred hb1 c
                exact cycShift_ne_of_lt hb1 c (by omega : 1 ≤ 2) (by omega : 2 < b)
                  (by rw [show (2 : Nat) = 1 + 1 from rfl, ← cycShift_add, h2, h2'])
              exact hkill_j j j hja hja ⟨_, hF_mem j, by
                simp only [evalTerm, (hZ_ok j).1, j, cycShift_cycPred,
                  show cycShift hb1 (cycPred hb1 c) 2 = a by rw [show (2 : Nat) = 1 + 1 from rfl, ← cycShift_add, cycShift_cycPred, h2]]
                change Mk.join (u (cycPred hb1 c)) (Mk.meet (Mk.invP (u (cycPred hb1 c))) (Mk.join (u c) (u a))) = _; rw [← huc, Mk.join_self]⟩
            · have hna : isAdjFin hb1 a c = false := by simp [isAdjFin, h1, h2]
              have hne_a1 : cycShift hb1 a 1 ≠ a := cycShift_ne_of_lt hb1 a (by omega) (by omega)
              have hne_c1 : cycShift hb1 c 1 ≠ a := h2
              by_cases hlt : a.val < c.val
              · exact hkill_j (cycShift hb1 a 1) (cycShift hb1 c 1) hne_a1 hne_c1 ⟨_, hC_mem a c hlt hna, by
                  simp only [evalTerm]; change Mk.join _ (Mk.meet _ (Mk.join (u a) (u c))) = _; rw [← huc, Mk.join_self]⟩
              · have hlt' : c.val < a.val := by have : a.val ≠ c.val := fun e => hne (Fin.ext e); omega
                have hna' : isAdjFin hb1 c a = false := by simp only [isAdjFin, decide_eq_false_iff_not] at hna ⊢; exact fun h => hna h.symm
                exact hkill_j (cycShift hb1 c 1) (cycShift hb1 a 1) hne_c1 hne_a1 ⟨_, hC_mem c a hlt' hna', by
                  simp only [evalTerm]; change Mk.join _ (Mk.meet _ (Mk.join (u c) (u a))) = _; rw [← huc, Mk.join_self]⟩
      · have hex_opp : ∃ c ∈ List.finRange b, (!(decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = Mk.invP (u c)))) = false := by
          rcases all_true_or_false (fun c => !(decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = Mk.invP (u c)))) (List.finRange b) with hall | hex
          · exact absurd (List.all_eq_true.mpr hall) (by rw [ha_opp]; decide)
          · exact hex
        obtain ⟨c, _, hc_opp⟩ := hex_opp
        have hc_t : (decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = Mk.invP (u c))) = true := by cases h' : decide (a ≠ c) && (u a).isNonFixedBool && decide (u a = Mk.invP (u c)) <;> rw [h'] at hc_opp <;> simp at hc_opp ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_t
        obtain ⟨⟨hne, hnf_b⟩, huc⟩ := hc_t
        have hnf := (Mk.isNonFixed_iff_bool _).mpr hnf_b
        have hca : u c = Mk.invP (u a) := by rw [huc, Mk.invP_invP]
        have hnfc : Mk.isNonFixed (u c) := hca ▸ Mk.isNonFixed_invP hnf
        exact htwo_of x (u a) (u c) (hua a) (hua c) (by rw [hca]; exact (Mk.invP_ne_self_of_nonFixed _ hnf).symm)
          (hpm_cover a c hne hnf huc) (hpm_cover c a hne.symm hnfc hca)
    · apply hbot_of x; refine ⟨_, hF_mem i, ?_⟩
      have hb' : evalTerm (embed x) (blockConj g i) = .bot := by simpa using hi_bad
      simp [evalTerm, hb', Mk.invP, Mk.meet_bot_left, Mk.join_self]

/-- **Theorem D (Syntactic Exactness)**: `gammaUnivEmb` for `WeakAdmissibleE`. -/
theorem gammaUnivEmb_exact {k n q : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks)
    (hq3 : 3 ≤ q) (hqb : q ≤ g.blocks) (E : Fin q → CloneTerm n)
    (hE : WeakAdmissibleE g.inB q E) :
    IsExactGuardFor g (gammaUnivEmb g hb E) :=
  gammaUnivEmb_exact_semantic g hb hq3 hqb E hE.2.1

/-! ### 6. Row-Based Weak Admissibility Builders, `K_q`, Theorem E (`E1–E5`), and Theorem A -/

/-- Build a `WeakAdmissibleE` family from explicit nonempty `B`-literal lists via deletion check. -/
theorem weakAdmissible_of_rows {n q : Nat} (inB : Fin n → Bool) (hq : 3 ≤ q)
    (specs : Fin q → (Fin n × Bool) × List (Fin n × Bool))
    (hinB : ∀ r, inB (specs r).1.1 = true ∧ ∀ p ∈ (specs r).2, inB p.1 = true)
    (hdel : ∀ (k : Nat) (x : Word k n) (rBad : Fin q),
      (∀ r : Fin q, r ≠ rBad → ∃ c : Mk k, Mk.isCarrierAtom c ∧
        Mk.invPBool (specs r).1.2 (embed x (specs r).1.1) = c ∧
        ∀ p ∈ (specs r).2, Mk.invPBool p.2 (embed x p.1) = c) →
      ∀ v, inB v = true → x v = none) :
    let E : Fin q → CloneTerm n := fun r => lconj (specs r).2 (litTerm (specs r).1.1 (specs r).1.2)
    WeakAdmissibleE inB q E ∧
    sumNat (fun r => leafCount (E r)) (List.finRange q) =
      sumNat (fun r => 1 + (specs r).2.length) (List.finRange q) := by
  intro E
  have hmem : ∀ (k : Nat) (x : Word k n) (r : Fin q),
      (Mk.isCarrierAtom (evalTerm (embed x) (E r)) ∨ evalTerm (embed x) (E r) = .bot) ∧
      (∀ c, Mk.isCarrierAtom c → (evalTerm (embed x) (E r) = c ↔
        Mk.invPBool (specs r).1.2 (embed x (specs r).1.1) = c ∧
        ∀ p ∈ (specs r).2, Mk.invPBool p.2 (embed x p.1) = c)) := by
    intro k x r
    have hhd : Mk.isCarrierAtom (evalTerm (embed x) (litTerm (specs r).1.1 (specs r).1.2)) := by
      rw [evalTerm_litTerm, embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
    obtain ⟨h1, h2⟩ := lconj_spec x (specs r).2 (litTerm (specs r).1.1 (specs r).1.2) (Or.inl hhd)
    exact ⟨h1, fun c hc => by rw [show E r = _ from rfl, h2 c hc, evalTerm_litTerm]⟩
  refine ⟨⟨hq, ⟨?_, ?_⟩, fun r => lconj_bconj inB (specs r).2 (litTerm (specs r).1.1 (specs r).1.2)
    (.lit _ _ (hinB r).1) (hinB r).2⟩, ?_⟩
  · intro k x hB r
    rw [(hmem k x r).2 .neut trivial]
    exact ⟨by simp [embed, hB _ (hinB r).1, embedAtom, Mk.invPBool_neut],
           fun p hp => by simp [embed, hB _ ((hinB r).2 p hp), embedAtom, Mk.invPBool_neut]⟩
  · intro k x ⟨v, hvB, hxv⟩
    rcases all_true_or_false (fun r : Fin q => !decide (evalTerm (embed x) (E r) = .bot)) (List.finRange q) with h0 | ⟨r1, _, hr1⟩
    · exfalso
      let rBad : Fin q := ⟨0, by omega⟩
      have hnone := hdel k x rBad (fun r _ => by
        rcases (hmem k x r).1 with ha | hb
        · exact ⟨evalTerm (embed x) (E r), ha, ((hmem k x r).2 _ ha).mp rfl⟩
        · have := h0 r (List.mem_finRange r); simp [hb] at this) v hvB
      exact hxv hnone
    · have hb1 : evalTerm (embed x) (E r1) = .bot := by simpa using hr1
      rcases all_true_or_false (fun r : Fin q => decide (r = r1) || !decide (evalTerm (embed x) (E r) = .bot)) (List.finRange q) with h1 | ⟨r2, _, hr2⟩
      · exfalso
        have hnone := hdel k x r1 (fun r hne => by
          rcases (hmem k x r).1 with ha | hb
          · exact ⟨evalTerm (embed x) (E r), ha, ((hmem k x r).2 _ ha).mp rfl⟩
          · have := h1 r (List.mem_finRange r); simp [hne, hb] at this) v hvB
        exact hxv hnone
      · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at hr2
        exact ⟨r1, r2, fun h => hr2.1 h.symm, hb1, hr2.2⟩
  · apply sumNat_congr; intro r _; simp [E, lconj_leafCount, leafCount_litTerm]

/-- Append one extra neutral variable `v0` positively to two distinct rows `r1 ≠ r2`. -/
def appendOneVar {n q : Nat} (E : Fin q → CloneTerm n) (v0 : Fin n) (r1 r2 : Fin q) :
    Fin q → CloneTerm n :=
  fun r => if decide (r = r1) || decide (r = r2) then .meet (E r) (litTerm v0 false) else E r

private theorem appendOneVar_weak {n q : Nat} (inB inB' : Fin n → Bool) (v0 : Fin n)
    (r1 r2 : Fin q) (hne : r1 ≠ r2) (E : Fin q → CloneTerm n) (hE : WeakAdmissibleE inB q E)
    (hsub : ∀ v, inB v = true → inB' v = true) (hv0 : inB' v0 = true)
    (hcov : ∀ v, inB' v = true → inB v = true ∨ v = v0) :
    WeakAdmissibleE inB' q (appendOneVar E v0 r1 r2) ∧
    sumNat (fun r => leafCount (appendOneVar E v0 r1 r2 r)) (List.finRange q) =
      sumNat (fun r => leafCount (E r)) (List.finRange q) + 2 := by
  have hbconj_mono : ∀ t, BConj inB t → BConj inB' t := by
    intro t ht; induction ht with
    | lit v f hv => exact .lit v f (hsub v hv)
    | meet _ _ i1 i2 => exact .meet i1 i2
  refine ⟨⟨hE.1, ⟨?_, ?_⟩, fun r => ?_⟩, ?_⟩
  · intro k x hB' r
    have hEr := hE.2.1.1 k x (fun v hv => hB' v (hsub v hv)) r
    unfold appendOneVar; cases decide (r = r1) || decide (r = r2)
    · exact hEr
    · simp [evalTerm, hEr, litTerm, embed, hB' v0 hv0, embedAtom, Mk.meet_self]
  · intro k x ⟨v, hvB', hxv⟩
    rcases all_true_or_false (fun w => !inB w || (x w).isNone) (List.finRange n) with hold | ⟨w, _, hw⟩
    · have hB0 : ∀ u, inB u = true → x u = none := fun u hu => by
        have := hold u (List.mem_finRange u); simp only [hu, Bool.not_true, Bool.false_or] at this
        exact Option.isNone_iff_eq_none.mp this
      have hveq : v = v0 := by rcases hcov v hvB' with h | h; exact absurd (hB0 v h) hxv; exact h
      subst hveq
      have hbot_at : ∀ r : Fin q, r = r1 ∨ r = r2 → evalTerm (embed x) (appendOneVar E v r1 r2 r) = .bot := by
        intro r hr
        have hEr := hE.2.1.1 k x hB0 r
        have hfl : (decide (r = r1) || decide (r = r2)) = true := by rcases hr with rfl | rfl <;> simp
        simp only [appendOneVar, hfl, ite_true, evalTerm, hEr, litTerm, Bool.false_eq_true, ite_false, embed]
        cases hxv' : x v with
        | none => exact absurd hxv' hxv
        | some ob => exact Mk.meet_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => by cases h)
      exact ⟨r1, r2, hne, hbot_at r1 (Or.inl rfl), hbot_at r2 (Or.inr rfl)⟩
    · have hBw : ∃ u, inB u = true ∧ x u ≠ none := by
        cases h : inB w <;> simp only [h, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hw
        · cases hw
        · exact ⟨w, h, fun hn => by simp [hn] at hw⟩
      obtain ⟨a, c, hne', ha, hc⟩ := hE.2.1.2 k x hBw
      have hkeep : ∀ r, evalTerm (embed x) (E r) = .bot → evalTerm (embed x) (appendOneVar E v0 r1 r2 r) = .bot := by
        intro r hr; unfold appendOneVar; cases decide (r = r1) || decide (r = r2)
        · exact hr
        · simp [evalTerm, hr, Mk.meet_bot_left]
      exact ⟨a, c, hne', hkeep a ha, hkeep c hc⟩
  · unfold appendOneVar; cases decide (r = r1) || decide (r = r2)
    · exact hbconj_mono _ (hE.2.2 r)
    · exact .meet (hbconj_mono _ (hE.2.2 r)) (.lit v0 false hv0)
  · rw [sumNat_congr _ (fun r => leafCount (E r) + (if r = r1 then 1 else 0) + (if r = r2 then 1 else 0)) _
      (fun r _ => by
        unfold appendOneVar
        by_cases h1 : r = r1
        · subst h1; simp [hne, litTerm, leafCount]
        · by_cases h2 : r = r2
          · subst h2; simp [h1, litTerm, leafCount]
          · simp [h1, h2]),
      sumNat_add, sumNat_add, sumNat_ite_eq r1 1 _ (List.nodup_finRange q),
      sumNat_ite_eq r2 1 _ (List.nodup_finRange q),
      if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)]

/-- Append each variable of `extra` positively to both row `0` and row `1`. -/
def appendExtraVars {n q : Nat} (hq : 3 ≤ q) (extra : List (Fin n))
    (E : Fin q → CloneTerm n) : Fin q → CloneTerm n :=
  match extra with
  | [] => E
  | v :: vs => appendOneVar (appendExtraVars hq vs E) v ⟨0, by omega⟩ ⟨1, by omega⟩

private theorem appendExtraVars_spec {n q : Nat} (hq : 3 ≤ q) (base extra : List (Fin n))
    (E : Fin q → CloneTerm n) (hE : WeakAdmissibleE (fun v => memDecList v base) q E) :
    WeakAdmissibleE (fun v => memDecList v (extra ++ base)) q (appendExtraVars hq extra E) ∧
    sumNat (fun r => leafCount (appendExtraVars hq extra E r)) (List.finRange q) =
      sumNat (fun r => leafCount (E r)) (List.finRange q) + 2 * extra.length := by
  induction extra with
  | nil => exact ⟨hE, by simp [appendExtraVars]⟩
  | cons v vs ih =>
      obtain ⟨hE1, hl1⟩ := ih
      let r1 : Fin q := ⟨0, by omega⟩; let r2 : Fin q := ⟨1, by omega⟩
      have hne : r1 ≠ r2 := fun h => by have := congrArg Fin.val h; dsimp [r1, r2] at this; omega
      have ⟨hE2, hl2⟩ := appendOneVar_weak (fun w => memDecList w (vs ++ base))
        (fun w => memDecList w ((v :: vs) ++ base)) v r1 r2 hne (appendExtraVars hq vs E) hE1
        (fun w hw => (memDecList_eq_true w _).mpr (List.Mem.tail _ ((memDecList_eq_true w _).mp hw)))
        ((memDecList_eq_true v _).mpr (List.Mem.head _))
        (fun w hw => by
          cases (memDecList_eq_true w _).mp hw with
          | head => exact Or.inr rfl
          | tail _ hm => exact Or.inl ((memDecList_eq_true w _).mpr hm))
      exact ⟨hE2, by
        rw [show appendExtraVars hq (v :: vs) E = appendOneVar (appendExtraVars hq vs E) v r1 r2 from rfl,
            hl2, hl1, List.length_cons]; omega⟩

/-- **Theorem E5 (Extra-variable append)**: given a weak family over `base : List (Fin n)`,
    append each variable of `extra` to two distinct rows, adding `2 * extra.length` leaves. -/
theorem appendExtraVars_weak {n q : Nat} (hq : 3 ≤ q) (base extra : List (Fin n))
    (E : Fin q → CloneTerm n) (hE : WeakAdmissibleE (fun v => memDecList v base) q E) :
    ∃ E' : Fin q → CloneTerm n,
      WeakAdmissibleE (fun v => memDecList v (extra ++ base)) q E' ∧
      sumNat (fun r => leafCount (E' r)) (List.finRange q) =
        sumNat (fun r => leafCount (E r)) (List.finRange q) + 2 * extra.length :=
  ⟨appendExtraVars hq extra E, appendExtraVars_spec hq base extra E hE⟩

private theorem list_take_drop_mem {α : Type} [DecidableEq α] (l : List α) (m : Nat) :
    ∀ v, memDecList v (l.drop m ++ l.take m) = memDecList v l := by
  intro v; by_cases hm : v ∈ l
  · rw [(memDecList_eq_true v l).mpr hm, (memDecList_eq_true v _).mpr]
    have hm' : v ∈ l.take m ++ l.drop m := by rwa [List.take_append_drop]
    rcases List.mem_append.mp hm' with h | h
    · exact List.mem_append.mpr (Or.inr h)
    · exact List.mem_append.mpr (Or.inl h)
  · rw [memDecList_eq_false v l |>.mpr hm, memDecList_eq_false v _ |>.mpr]
    intro h; apply hm; rw [← List.take_append_drop m l]
    rcases List.mem_append.mp h with h1 | h2
    · exact List.mem_append.mpr (Or.inr h1)
    · exact List.mem_append.mpr (Or.inl h2)

/-- Transfer `WeakAdmissibleE` from `memDecList · vs` to `g.inB` when `vs.length = g.hLen` and `vs = g.neutralList`. -/
private theorem weakAdm_of_prefix {k n q m s0 : Nat} (g : Cell k n) (hq : 3 ≤ q) (hm : m ≤ g.hLen)
    (hpref : ∀ (vs : List (Fin n)) (hlen : vs.length = m),
      ∃ E : Fin q → CloneTerm n, WeakAdmissibleE (fun v => memDecList v vs) q E ∧
        sumNat (fun r => leafCount (E r)) (List.finRange q) = s0) :
    ∃ E : Fin q → CloneTerm n, WeakAdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = s0 + 2 * (g.hLen - m) := by
  obtain ⟨E, hE, hl⟩ := hpref (g.neutralList.take m) (by rw [List.length_take]; unfold Cell.hLen at hm; omega)
  obtain ⟨E', hE', hl'⟩ := appendExtraVars_weak hq (g.neutralList.take m) (g.neutralList.drop m) E hE
  have hpred : (fun v => memDecList v (g.neutralList.drop m ++ g.neutralList.take m)) = g.inB := by
    funext v; rw [list_take_drop_mem g.neutralList m v]
    cases hb : g.inB v with
    | true => exact (memDecList_eq_true v _).mpr ((mem_inB_of_neutralList g v).mpr hb)
    | false => exact (memDecList_eq_false v _).mpr (fun hm' => by rw [(mem_inB_of_neutralList g v).mp hm'] at hb; cases hb)
  rw [hpred] at hE'
  exact ⟨E', hE', by rw [hl', hl, List.length_drop]; rfl⟩

private theorem embed_eq_neut_imp_none {k n : Nat} {x : Word k n} {v : Fin n}
    (h : embed x v = .neut) : x v = none := by
  cases hx : x v with
  | none => rfl
  | some ob => simp [embed, hx, embedAtom] at h

/-- Pair each element of a list with its `0`-based (shifted by `i`) positional index. -/
def idxOf {α : Type} : List α → Nat → List (α × Nat)
  | [], _ => []
  | a :: as, i => (a, i) :: idxOf as (i + 1)

/-- Signed literal list for row `r` of the all-negative complete-graph family `K_q` on the
    `choose q 2` variables `vs`: positive literals `x_{r, r'}` (`r < r'`) first, followed by
    `P`-negated literals `P x_{r', r}` (`r' < r`). Empty groups are omitted automatically. -/
def kqCoreLiterals {n : Nat} (q : Nat) (vs : List (Fin n)) (r : Fin q) : List (Fin n × Bool) :=
  let indexed := idxOf (allPairs (List.finRange q)) 0
  indexed.flatMap (fun pi =>
    if hlt : pi.2 < vs.length then
      if pi.1.1 = r then [(vs[pi.2]'hlt, false)] else []
    else []) ++
  indexed.flatMap (fun pi =>
    if hlt : pi.2 < vs.length then
      if pi.1.2 = r then [(vs[pi.2]'hlt, true)] else []
    else [])

/-- Core `K_q` term family on the first `choose q 2` neutral variables of `g`:
    `E_r = (⋀_{r' > r} x_{r,r'}) ∧ (⋀_{r' < r} P x_{r',r})`. -/
def kqCoreFamily {k n q : Nat} (g : Cell k n) (hq : 4 ≤ q) (hh : choose q 2 ≤ g.hLen) :
    Fin q → CloneTerm n :=
  let vs := g.neutralList.take (choose q 2)
  let v0 : Fin n := g.neutralList[0]'(by
    have h2 : 12 ≤ q * (q - 1) := Nat.mul_le_mul hq (show 3 ≤ q - 1 by omega)
    have _ := choose_two_mul_two q
    unfold Cell.hLen at hh; omega)
  fun r =>
    match kqCoreLiterals q vs r with
    | [] => litTerm v0 false
    | hd :: tl => lconj tl (litTerm hd.1 hd.2)

/-- **All-negative complete-graph family `K_q`**: assigns one neutral variable `x_{r,r'}`
    (from `g.neutralList.take (choose q 2)`) to each pair `0 ≤ r < r' < q` positively in
    row `r` and `P`-negated in row `r'` (positive group first, negated group second), and
    appends the remaining `h - choose q 2` neutral variables positively to both row `0`
    and row `1`. -/
def kqFamily {k n q : Nat} (g : Cell k n) (hq : 4 ≤ q) (hh : choose q 2 ≤ g.hLen) :
    Fin q → CloneTerm n :=
  appendExtraVars (by omega : 3 ≤ q) (g.neutralList.drop (choose q 2)) (kqCoreFamily g hq hh)

private theorem kqCore_spec {n q : Nat} (hq : 4 ≤ q) (vs : List (Fin n))
    (hlen : vs.length = choose q 2) (v0 : Fin n) :
    let E : Fin q → CloneTerm n := fun r =>
      match kqCoreLiterals q vs r with
      | [] => litTerm v0 false
      | hd :: tl => lconj tl (litTerm hd.1 hd.2)
    WeakAdmissibleE (fun v => memDecList v vs) q E ∧
    sumNat (fun r => leafCount (E r)) (List.finRange q) = 2 * choose q 2 := by
  intro E
  let _ : BEq (Fin q) := ⟨fun a b => decide (a.val = b.val)⟩
  have _ : LawfulBEq (Fin q) := { eq_of_beq := fun h => Fin.ext (of_decide_eq_true h), rfl := decide_eq_true rfl }
  let pairs := allPairs (List.finRange q)
  have hplen : pairs.length = choose q 2 := by simp [pairs, allPairs_length]
  have hidx_spec : ∀ (l : List (Fin q × Fin q)) (s : Nat),
      (idxOf l s).length = l.length ∧
      (∀ p i, (p, i) ∈ idxOf l s → p ∈ l ∧ s ≤ i ∧ i < s + l.length) ∧
      (∀ p ∈ l, ∃ i, s ≤ i ∧ i < s + l.length ∧ (p, i) ∈ idxOf l s) ∧
      (∀ i, s ≤ i → i < s + l.length → ∃ p ∈ l, (p, i) ∈ idxOf l s) := by
    intro l; induction l with
    | nil => intro s; exact ⟨rfl, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h1 h2 => by simp at h2; omega)⟩
    | cons a as ih =>
        intro s; obtain ⟨h1, h2, h3, h4⟩ := ih (s + 1)
        refine ⟨by simp [idxOf, h1], fun p i hm => ?_, fun p hp => ?_, fun i hi1 hi2 => ?_⟩
        · cases hm with
          | head => exact ⟨List.Mem.head _, Nat.le_refl s, by simp⟩
          | tail _ hm' => obtain ⟨hp, hle, hlt⟩ := h2 p i hm'; exact ⟨List.Mem.tail _ hp, by omega, by simp; omega⟩
        · cases hp with
          | head => exact ⟨s, Nat.le_refl s, by simp, List.Mem.head _⟩
          | tail _ hp' => obtain ⟨i, hle, hlt, hm⟩ := h3 p hp'; exact ⟨i, by omega, by simp; omega, List.Mem.tail _ hm⟩
        · by_cases he : i = s
          · subst he; exact ⟨a, List.Mem.head _, List.Mem.head _⟩
          · obtain ⟨p, hp, hm⟩ := h4 i (by omega) (by simp at hi2; omega)
            exact ⟨p, List.Mem.tail _ hp, List.Mem.tail _ hm⟩
  obtain ⟨hi_len, hi_mem, hi_of_p, hi_of_i⟩ := hidx_spec pairs 0
  let rowList (r : Fin q) : List (Fin n × Bool) := kqCoreLiterals q vs r
  let specs (r : Fin q) : (Fin n × Bool) × List (Fin n × Bool) :=
    match rowList r with
    | [] => ((v0, false), [])
    | hd :: tl => (hd, tl)
  have hrl_ne : ∀ r : Fin q, 1 ≤ (rowList r).length := by
    intro r
    let r' : Fin q := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : r ≠ r' := fun h => by have hv := congrArg Fin.val h; dsimp [r'] at hv; split at hv <;> simp_all
    have hop : ordPair r r' ∈ pairs := by
      unfold ordPair; by_cases hlt : r.val < r'.val
      · simp only [hlt, ite_true]; exact mem_allPairs_of_lt _ (finRange_pairwise q) (List.mem_finRange _) (List.mem_finRange _) hlt
      · simp only [hlt, ite_false]; exact mem_allPairs_of_lt _ (finRange_pairwise q) (List.mem_finRange _) (List.mem_finRange _) (by have : r.val ≠ r'.val := fun e => hne (Fin.ext e); omega)
    obtain ⟨i, _, hilt, him⟩ := hi_of_p (ordPair r r') hop
    have hlt_v : i < vs.length := by omega
    have hmem_e : ∃ f, (vs[i]'hlt_v, f) ∈ rowList r := by
      unfold ordPair at him
      by_cases hlt : r.val < r'.val
      · simp only [hlt, ite_true] at him
        exact ⟨false, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨((r, r'), i), him, by simp [hlt_v]⟩))⟩
      · simp only [hlt, ite_false] at him
        exact ⟨true, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨((r', r), i), him, by simp [hlt_v]⟩))⟩
    obtain ⟨f, hf⟩ := hmem_e
    cases hl : rowList r with
    | nil => rw [hl] at hf; cases hf
    | cons _ _ => simp
  have hrl_in_specs : ∀ r p, p ∈ rowList r ↔ p = (specs r).1 ∨ p ∈ (specs r).2 := by
    intro r p; dsimp only [specs]
    cases hl : rowList r with
    | nil => exfalso; have := hrl_ne r; rw [hl] at this; cases this
    | cons hd tl => simp
  have hspecs_len : ∀ r, 1 + (specs r).2.length = (rowList r).length := by
    intro r; dsimp only [specs]
    cases hl : rowList r with
    | nil => exfalso; have := hrl_ne r; rw [hl] at this; cases this
    | cons hd tl => simp; omega
  obtain ⟨hW, hsum⟩ := weakAdmissible_of_rows (fun v => memDecList v vs) (by omega) specs
    (fun r => by
      have hall : ∀ p ∈ rowList r, memDecList p.1 vs = true := fun p hp => by
        rcases List.mem_append.mp hp with hp' | hp'
        · obtain ⟨pi, _, hpi⟩ := List.mem_flatMap.mp hp'
          by_cases hlt : pi.2 < vs.length
          · simp only [hlt, dite_true] at hpi
            by_cases h1 : pi.1.1 = r
            · simp only [h1, ite_true, List.mem_singleton] at hpi; subst hpi; exact (memDecList_eq_true _ _).mpr (List.getElem_mem hlt)
            · simp [h1] at hpi
          · simp [hlt] at hpi
        · obtain ⟨pi, _, hpi⟩ := List.mem_flatMap.mp hp'
          by_cases hlt : pi.2 < vs.length
          · simp only [hlt, dite_true] at hpi
            by_cases h2 : pi.1.2 = r
            · simp only [h2, ite_true, List.mem_singleton] at hpi; subst hpi; exact (memDecList_eq_true _ _).mpr (List.getElem_mem hlt)
            · simp [h2] at hpi
          · simp [hlt] at hpi
      exact ⟨hall _ ((hrl_in_specs r _).mpr (Or.inl rfl)), fun p hp => hall p ((hrl_in_specs r _).mpr (Or.inr hp))⟩)
    (fun k' x rBad hok v hv => by
      have hedge : ∀ a b : Fin q, a.val < b.val → ∃ (i : Nat) (hlt : i < vs.length),
          (vs[i]'hlt, false) ∈ rowList a ∧ (vs[i]'hlt, true) ∈ rowList b := by
        intro a b hab
        obtain ⟨i, _, hilt, him⟩ := hi_of_p (a, b) (mem_allPairs_of_lt _ (finRange_pairwise q) (List.mem_finRange a) (List.mem_finRange b) hab)
        have hlt : i < vs.length := by omega
        exact ⟨i, hlt,
          List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨((a, b), i), him, by simp [hlt]⟩)),
          List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨((a, b), i), him, by simp [hlt]⟩))⟩
      have hne_rel : ∀ a b : Fin q, a ≠ b → a ≠ rBad → b ≠ rBad →
          ∀ ca cb : Mk k', (∀ p ∈ rowList a, Mk.invPBool p.2 (embed x p.1) = ca) →
          (∀ p ∈ rowList b, Mk.invPBool p.2 (embed x p.1) = cb) → cb = Mk.invP ca := by
        intro a b hab _ _ ca cb ha hb
        by_cases hlt : a.val < b.val
        · obtain ⟨i, hlt', ma, mb⟩ := hedge a b hlt
          have e1 := ha _ ma; have e2 := hb _ mb
          simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at e1 e2; rw [← e2, e1]
        · have hlt' : b.val < a.val := by have : a.val ≠ b.val := fun e => hab (Fin.ext e); omega
          obtain ⟨i, hlt'', mb, ma⟩ := hedge b a hlt'
          have e1 := ha _ ma; have e2 := hb _ mb
          simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at e1 e2; rw [← e1, e2, Mk.invP_invP]
      have hrow_neut : ∀ a : Fin q, a ≠ rBad → ∀ p ∈ rowList a, embed x p.1 = .neut := by
        intro a ha
        obtain ⟨ca, hca, hca1, hca2⟩ := hok a ha
        have hca_all : ∀ p ∈ rowList a, Mk.invPBool p.2 (embed x p.1) = ca := fun p hp => by
          rcases (hrl_in_specs a p).mp hp with rfl | hm; exact hca1; exact hca2 p hm
        have h2 : 2 ≤ (List.finRange q).countP (fun r => decide (r ≠ a ∧ r ≠ rBad)) := by
          have := countP_add_not (fun r : Fin q => decide (r ≠ a ∧ r ≠ rBad)) (List.finRange q)
          have hbad : (List.finRange q).countP (fun r => !decide (r ≠ a ∧ r ≠ rBad)) ≤ 2 := by
            have h1 := countP_le_of_imp (fun r : Fin q => !decide (r ≠ a ∧ r ≠ rBad)) (fun r => decide (r = a) || decide (r = rBad)) (List.finRange q)
              (fun r _ hr => by by_cases e1 : r = a <;> by_cases e2 : r = rBad <;> simp [e1, e2] at hr ⊢)
            have hor := countP_or_add_and (fun r : Fin q => decide (r = a)) (fun r => decide (r = rBad)) (List.finRange q)
            rw [countP_eq_beq a _ (List.nodup_finRange q), countP_eq_beq rBad _ (List.nodup_finRange q),
                if_pos (List.mem_finRange a), if_pos (List.mem_finRange rBad)] at hor
            omega
          rw [List.length_finRange] at this; omega
        obtain ⟨b, c, _, _, hbc, hb_, hc_⟩ := exists_two_of_countP_ge_two _ _ (List.nodup_finRange q) h2
        obtain ⟨hba, hbr⟩ := decide_eq_true_iff.mp hb_
        obtain ⟨hca', hcr⟩ := decide_eq_true_iff.mp hc_
        obtain ⟨cb, _, hcb1, hcb2⟩ := hok b hbr
        obtain ⟨cc, _, hcc1, hcc2⟩ := hok c hcr
        have hcb_all : ∀ p ∈ rowList b, Mk.invPBool p.2 (embed x p.1) = cb := fun p hp => by rcases (hrl_in_specs b p).mp hp with rfl | hm; exact hcb1; exact hcb2 p hm
        have hcc_all : ∀ p ∈ rowList c, Mk.invPBool p.2 (embed x p.1) = cc := fun p hp => by rcases (hrl_in_specs c p).mp hp with rfl | hm; exact hcc1; exact hcc2 p hm
        have e1 := hne_rel a b hba.symm ha hbr ca cb hca_all hcb_all
        have e2 := hne_rel a c hca'.symm ha hcr ca cc hca_all hcc_all
        have e3 := hne_rel b c hbc hbr hcr cb cc hcb_all hcc_all
        rw [e1, e2, Mk.invP_invP] at e3
        have hcn : ca = .neut := atom_eq_invP_imp_neut hca e3
        intro p hp; have ep := hca_all p hp; rw [hcn] at ep
        cases hp2 : p.2 with
        | false => simp only [hp2, Mk.invPBool, Bool.false_eq_true, ite_false] at ep; exact ep
        | true => simp only [hp2, Mk.invPBool, ite_true] at ep; exact Mk.invP_inj ep
      obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs ((memDecList_eq_true v vs).mp hv)
      have hi : i.val < vs.length := i.isLt
      obtain ⟨pr, hpr, him⟩ := hi_of_i i.val (Nat.zero_le _) (by omega)
      have hltp := allPairs_lt_of_pairwise _ (finRange_pairwise q) hpr
      by_cases h1 : pr.1 = rBad
      · have h2 : pr.2 ≠ rBad := fun e => by have := congrArg Fin.val (h1.trans e.symm); omega
        exact embed_eq_neut_imp_none (hrow_neut pr.2 h2 (vs[i.val]'hi, true)
          (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(pr, i.val), him, by simp [hi]⟩))))
      · exact embed_eq_neut_imp_none (hrow_neut pr.1 h1 (vs[i.val]'hi, false)
          (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨(pr, i.val), him, by simp [hi]⟩)))))
  have hEeq : (fun r => lconj (specs r).2 (litTerm (specs r).1.1 (specs r).1.2)) = E :=
    funext fun r => by dsimp only [specs, rowList, E]; cases kqCoreLiterals q vs r <;> rfl
  rw [hEeq] at hW hsum
  refine ⟨hW, ?_⟩
  rw [hsum, sumNat_congr _ (fun r => (rowList r).length) _ (fun r _ => hspecs_len r)]
  have hgo : ∀ (sel : Fin q × Fin q → Fin q) (sg : Bool) (l : List ((Fin q × Fin q) × Nat)),
      (∀ pi ∈ l, pi.2 < vs.length) →
      sumNat (fun r : Fin q => (l.flatMap fun pi =>
        if hlt : pi.2 < vs.length then
          if sel pi.1 = r then [(vs[pi.2]'hlt, sg)] else []
        else []).length) (List.finRange q) = l.length := by
    intro sel sg l; induction l with
    | nil => intro _; simp [sumNat_const]
    | cons pi ps ih =>
        intro hall; have hlt := hall pi (List.Mem.head _)
        rw [sumNat_congr _ (fun r : Fin q =>
            (if r = sel pi.1 then 1 else 0) +
            (ps.flatMap fun pi' => if hlt' : pi'.2 < vs.length then
              if sel pi'.1 = r then [(vs[pi'.2]'hlt', sg)] else [] else []).length) _
          (fun r _ => by
            simp only [List.flatMap_cons, List.length_append, hlt, dite_true]
            by_cases e1 : r = sel pi.1
            · subst e1; simp
            · simp [e1, Ne.symm e1]),
          sumNat_add, ih (fun x hx => hall x (List.Mem.tail _ hx)),
          sumNat_ite_eq (sel pi.1) 1 _ (List.nodup_finRange q),
          if_pos (List.mem_finRange _), List.length_cons]; omega
  have hbound : ∀ pi ∈ idxOf (allPairs (List.finRange q)) 0, pi.2 < vs.length := fun pi hpi => by
    obtain ⟨_, _, hilt⟩ := hi_mem pi.1 pi.2 hpi; omega
  rw [sumNat_congr _ (fun r : Fin q =>
        ((idxOf (allPairs (List.finRange q)) 0).flatMap fun pi => if hlt : pi.2 < vs.length then if pi.1.1 = r then [(vs[pi.2]'hlt, false)] else [] else []).length +
        ((idxOf (allPairs (List.finRange q)) 0).flatMap fun pi => if hlt : pi.2 < vs.length then if pi.1.2 = r then [(vs[pi.2]'hlt, true)] else [] else []).length) _
      (fun r _ => by dsimp only [rowList, kqCoreLiterals]; exact List.length_append),
    sumNat_add, hgo Prod.fst false _ hbound, hgo Prod.snd true _ hbound, hi_len, hplen]; omega

private theorem kqFamily_spec {k n q : Nat} (g : Cell k n) (hq : 4 ≤ q) (hh : choose q 2 ≤ g.hLen) :
    WeakAdmissibleE g.inB q (kqFamily g hq hh) ∧
    sumNat (fun r => leafCount (kqFamily g hq hh r)) (List.finRange q) = 2 * g.hLen := by
  have hlen : (g.neutralList.take (choose q 2)).length = choose q 2 := by
    rw [List.length_take]; unfold Cell.hLen at hh; omega
  let v0 : Fin n := g.neutralList[0]'(by
    have h2 : 12 ≤ q * (q - 1) := Nat.mul_le_mul hq (show 3 ≤ q - 1 by omega)
    have _ := choose_two_mul_two q
    unfold Cell.hLen at hh; omega)
  obtain ⟨hcoreW, hcoreL⟩ := kqCore_spec hq (g.neutralList.take (choose q 2)) hlen v0
  obtain ⟨hW, hL⟩ := appendExtraVars_spec (by omega : 3 ≤ q)
    (g.neutralList.take (choose q 2)) (g.neutralList.drop (choose q 2)) (kqCoreFamily g hq hh) hcoreW
  have hpred : (fun v => memDecList v (g.neutralList.drop (choose q 2) ++ g.neutralList.take (choose q 2))) = g.inB := by
    funext v; rw [list_take_drop_mem g.neutralList (choose q 2) v]
    cases hb : g.inB v with
    | true => exact (memDecList_eq_true v _).mpr ((mem_inB_of_neutralList g v).mpr hb)
    | false => exact (memDecList_eq_false v _).mpr (fun hm' => by rw [(mem_inB_of_neutralList g v).mp hm'] at hb; cases hb)
  rw [hpred] at hW
  refine ⟨hW, ?_⟩
  change sumNat (fun r => leafCount (appendExtraVars (by omega : 3 ≤ q) (g.neutralList.drop (choose q 2)) (kqCoreFamily g hq hh) r)) (List.finRange q) = 2 * g.hLen
  rw [hL, List.length_drop]; change sumNat (fun r => leafCount (kqCoreFamily g hq hh r)) (List.finRange q) + 2 * (g.hLen - choose q 2) = 2 * g.hLen
  have hcoreL' : sumNat (fun r => leafCount (kqCoreFamily g hq hh r)) (List.finRange q) = 2 * choose q 2 := hcoreL
  omega

/-- **Theorem D Corollary (`K_q` weak admissibility — explicit family)**:
    `kqFamily g hq hh` is weakly `q`-admissible on `g.inB`. -/
theorem kqFamily_weak_admissible {k n q : Nat} (g : Cell k n) (hq : 4 ≤ q)
    (hh : choose q 2 ≤ g.hLen) :
    WeakAdmissibleE g.inB q (kqFamily g hq hh) :=
  (kqFamily_spec g hq hh).1

/-- **Theorem D Corollary (`K_q` total leaf count — explicit family)**:
    `kqFamily g hq hh` has exact total leaf count `2 * g.hLen`. -/
theorem kqFamily_leafCount {k n q : Nat} (g : Cell k n) (hq : 4 ≤ q)
    (hh : choose q 2 ≤ g.hLen) :
    sumNat (fun r => leafCount (kqFamily g hq hh r)) (List.finRange q) = 2 * g.hLen :=
  (kqFamily_spec g hq hh).2

/-- **Theorem D Corollary (`K_q` weak admissibility)**: for `q ≥ 4` and `h ≥ choose q 2`,
    the all-negative complete-graph family `kqFamily` is weakly admissible of total length `2h`. -/
theorem kq_weak_admissible {k n q : Nat} (g : Cell k n) (hq : 4 ≤ q) (hh : choose q 2 ≤ g.hLen) :
    ∃ E : Fin q → CloneTerm n, WeakAdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = 2 * g.hLen :=
  ⟨kqFamily g hq hh, kqFamily_weak_admissible g hq hh, kqFamily_leafCount g hq hh⟩

/-- Extract literal list from a `CloneTerm n` literal conjunction. -/
def bconjLits {n : Nat} : CloneTerm n → List (Fin n × Bool)
  | .var v => [(v, false)]
  | .invP (.var v) => [(v, true)]
  | .meet u v => bconjLits u ++ bconjLits v
  | _ => []

theorem bconjLits_spec {n : Nat} {inB : Fin n → Bool} :
    {t : CloneTerm n} → BConj inB t →
    (bconjLits t).length = leafCount t ∧
    1 ≤ (bconjLits t).length ∧
    (∀ p ∈ bconjLits t, inB p.1 = true) ∧
    (∀ (k : Nat) (x : Word k n), eCoreVal x (bconjLits t) = evalTerm (embed x) t)
  | _, .lit v f hv => by
      cases f <;> refine ⟨rfl, Nat.le_refl 1, ?_, fun _ x => ?_⟩
      · intro p hp; cases hp with | head => exact hv | tail _ hc => cases hc
      · simp [litTerm, bconjLits, eCoreVal, Mk.meet_top_right, evalTerm, Mk.invPBool]
      · intro p hp; cases hp with | head => exact hv | tail _ hc => cases hc
      · simp [litTerm, bconjLits, eCoreVal, Mk.meet_top_right, evalTerm, Mk.invPBool]
  | _, .meet h1 h2 => by
      obtain ⟨l1, p1, b1, e1⟩ := bconjLits_spec h1
      obtain ⟨l2, p2, b2, e2⟩ := bconjLits_spec h2
      exact ⟨(by simp [bconjLits, leafCount, l1, l2]), (by simp [bconjLits]; omega),
        (fun p hp => by simp only [bconjLits] at hp; rcases List.mem_append.mp hp with h | h; exact b1 p h; exact b2 p h),
        (fun k x => by simp [bconjLits, eCoreVal_append, evalTerm, e1, e2])⟩

/-- Exact minimum total length of a `WeakAdmissibleE` family of `q` rows over `h` neutral vars. -/
def sWeak (q h : Nat) : Nat := 2 * h + q - eta q h

private theorem e1_exists {n q h : Nat} (hq : 3 ≤ q) (hh1 : 1 ≤ h) (hhq : h < q)
    (vs : List (Fin n)) (hlen : vs.length = h) :
    ∃ E : Fin q → CloneTerm n, WeakAdmissibleE (fun v => memDecList v vs) q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = h + q + 1 := by
  let v (i : Nat) (hi : i < h) : Fin n := vs[i]'(by omega)
  let specs (r : Fin q) : (Fin n × Bool) × List (Fin n × Bool) :=
    if h0 : r.val = 0 then ((v 0 (by omega), false), [(v 0 (by omega), true)])
    else if hlt : r.val < h then ((v (r.val - 1) (by omega), false), [(v r.val hlt, false)])
    else if heq : r.val = h then ((v (h - 1) (by omega), false), [(v (h - 1) (by omega), true)])
    else ((v 0 (by omega), false), [])
  obtain ⟨hW, hsum⟩ := weakAdmissible_of_rows (fun w => memDecList w vs) hq specs
    (fun r => by
      dsimp only [specs]
      split
      · exact ⟨(memDecList_eq_true _ _).mpr (List.getElem_mem _), fun p hp => by cases hp with | head => exact (memDecList_eq_true _ _).mpr (List.getElem_mem _) | tail _ hc => cases hc⟩
      · split
        · exact ⟨(memDecList_eq_true _ _).mpr (List.getElem_mem _), fun p hp => by cases hp with | head => exact (memDecList_eq_true _ _).mpr (List.getElem_mem _) | tail _ hc => cases hc⟩
        · split
          · exact ⟨(memDecList_eq_true _ _).mpr (List.getElem_mem _), fun p hp => by cases hp with | head => exact (memDecList_eq_true _ _).mpr (List.getElem_mem _) | tail _ hc => cases hc⟩
          · exact ⟨(memDecList_eq_true _ _).mpr (List.getElem_mem _), fun _ hp => by cases hp⟩)
    (fun k x rBad hok w hw => by
      have hleft : ∀ i (hi : i < h), i < rBad.val → embed x (v i hi) = .neut := by
        intro i; induction i with
        | zero =>
            intro hi hr
            obtain ⟨c, hc, h1, h2⟩ := hok ⟨0, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
            simp only [specs, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at h1 h2
            have e2 := h2 (v 0 (by omega), true) (List.Mem.head _); simp only [Bool.false_eq_true, ite_false, ite_true] at e2
            rw [h1] at e2; exact h1.trans (atom_eq_invP_imp_neut hc e2)
        | succ i ih =>
            intro hi hr
            have hp := ih (by omega) (by omega)
            obtain ⟨c, _, h1, h2⟩ := hok ⟨i + 1, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
            simp only [specs, show i + 1 ≠ 0 by omega, show i + 1 < h by omega, dite_false, dite_true,
              Nat.add_sub_cancel, Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
            have e2 := h2 (v (i + 1) hi, false) (List.Mem.head _); simp only [Bool.false_eq_true, ite_false, ite_true] at e2
            rw [hp] at h1; exact e2.trans h1.symm
      have hright : ∀ d (i : Nat) (hi : i < h), i + d = h - 1 → rBad.val ≤ i → embed x (v i hi) = .neut := by
        intro d; induction d with
        | zero =>
            intro i hi hid hr
            have hie : i = h - 1 := by omega
            obtain ⟨c, hc, h1, h2⟩ := hok ⟨h, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
            simp only [specs, show h ≠ 0 by omega, show ¬ h < h by omega, dite_false, dite_true,
              Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at h1 h2
            have e2 := h2 (v (h - 1) (by omega), true) (List.Mem.head _); simp only [Bool.false_eq_true, ite_false, ite_true] at e2
            rw [h1] at e2
            have : v i hi = v (h - 1) (by omega) := by dsimp only [v]; congr 1
            rw [this]; exact h1.trans (atom_eq_invP_imp_neut hc e2)
        | succ d ih =>
            intro i hi hid hr
            have hn := ih (i + 1) (by omega) (by omega) (by omega)
            obtain ⟨c, _, h1, h2⟩ := hok ⟨i + 1, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
            simp only [specs, show i + 1 ≠ 0 by omega, show i + 1 < h by omega, dite_false, dite_true,
              Nat.add_sub_cancel, Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
            have e2 := h2 (v (i + 1) (by omega), false) (List.Mem.head _); simp only [Bool.false_eq_true, ite_false, ite_true] at e2
            rw [hn] at e2; exact h1.trans e2.symm
      obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs ((memDecList_eq_true w vs).mp hw); have hi := i.isLt
      apply embed_eq_neut_imp_none
      by_cases hlt : i.val < rBad.val
      · exact hleft i.val (by omega) hlt
      · exact hright (h - 1 - i.val) i.val (by omega) (by omega) (by omega))
  refine ⟨_, hW, ?_⟩
  rw [hsum, sumNat_congr _ (fun r : Fin q => 1 + (if decide (r.val < h + 1) then 1 else 0)) _
    (fun r _ => by
      dsimp only [specs]
      by_cases h0 : r.val = 0
      · rw [dif_pos h0, if_pos (decide_eq_true (by omega))]; rfl
      · by_cases h1 : r.val < h
        · rw [dif_neg h0, dif_pos h1, if_pos (decide_eq_true (by omega))]; rfl
        · by_cases h2 : r.val = h
          · rw [dif_neg h0, dif_neg h1, dif_pos h2, if_pos (decide_eq_true (by omega))]; rfl
          · rw [dif_neg h0, dif_neg h1, dif_neg h2, if_neg (by simp; omega)]; rfl),
    sumNat_add, sumNat_const, Nat.one_mul, List.length_finRange, ← countP_eq_sumNat]
  have hcnt : ∀ m c, c ≤ m → (List.finRange m).countP (fun r : Fin m => decide (r.val < c)) = c := by
    intro m; induction m with
    | zero => intro c hc; have hc0 : c = 0 := (by omega); subst hc0; rfl
    | succ m ih =>
        intro c hc
        rw [List.finRange_succ_last, List.countP_append, List.countP_singleton, List.countP_map]
        simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
        by_cases hle : c ≤ m
        · rw [ih c hle]; simp [show ¬ m < c by omega]
        · have : c = m + 1 := by omega
          subst this
          rw [List.countP_eq_length.mpr (fun r _ => decide_eq_true (Nat.lt_succ_of_lt r.isLt)), List.length_finRange]; simp
  rw [hcnt q (h + 1) (by omega)]; omega

private theorem e3_exists {n q : Nat} (hq : 3 ≤ q)
    (vs : List (Fin n)) (hlen : vs.length = q + 1) :
    ∃ E : Fin q → CloneTerm n, WeakAdmissibleE (fun v => memDecList v vs) q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = 2 * q + 3 := by
  let v (i : Nat) (hi : i < q + 1) : Fin n := vs[i]'(by omega)
  let specs (r : Fin q) : (Fin n × Bool) × List (Fin n × Bool) :=
    if h0 : r.val = 0 then ((v 0 (by omega), false), [(v 1 (by omega), false), (v 2 (by omega), false)])
    else if h1 : r.val = 1 then ((v 0 (by omega), false), [(v 1 (by omega), true), (v 3 (by omega), false)])
    else if h2 : r.val = 2 then ((v 2 (by omega), false), [(v 2 (by omega), true), (v q (by omega), false)])
    else ((v r.val (by omega), false), [(v (r.val + 1) (by omega), false)])
  obtain ⟨hW, hsum⟩ := weakAdmissible_of_rows (fun w => memDecList w vs) hq specs
    (fun r => by
      dsimp only [specs]
      split <;> (try split) <;> (try split) <;>
        exact ⟨(memDecList_eq_true _ _).mpr (List.getElem_mem _), fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)⟩)
    (fun k x rBad hok w hw => by
      have hr2_ok : rBad.val ≠ 2 → embed x (v 2 (by omega)) = .neut ∧ embed x (v q (by omega)) = .neut := by
        intro hne
        obtain ⟨c, hc, h1, h2⟩ := hok ⟨2, by omega⟩ (fun e => hne (congrArg Fin.val e).symm)
        dsimp only [specs] at h1 h2
        rw [dif_neg (by omega : (2 : Nat) ≠ 0), dif_neg (by omega : (2 : Nat) ≠ 1), dif_pos rfl] at h1 h2
        simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at h1 h2
        have ea := h2 (v 2 (by omega), true) (List.Mem.head _)
        have eb := h2 (v q (by omega), false) (List.Mem.tail _ (List.Mem.head _))
        simp only [Bool.false_eq_true, ite_false, ite_true] at ea eb
        rw [h1] at ea; have hcn := atom_eq_invP_imp_neut hc ea
        rw [hcn] at h1 eb; exact ⟨h1, eb⟩
      have hr01_ok : rBad.val ≠ 0 → rBad.val ≠ 1 →
          embed x (v 0 (by omega)) = .neut ∧ embed x (v 1 (by omega)) = .neut ∧
          embed x (v 2 (by omega)) = .neut ∧ embed x (v 3 (by omega)) = .neut := by
        intro hn0 hn1
        obtain ⟨c0, hc0, a0, b0⟩ := hok ⟨0, by omega⟩ (fun e => hn0 (congrArg Fin.val e).symm)
        obtain ⟨c1, _, a1, b1⟩ := hok ⟨1, by omega⟩ (fun e => hn1 (congrArg Fin.val e).symm)
        simp only [specs, (by omega : (1 : Nat) ≠ 0), dite_false, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a0 b0 a1 b1
        have e01 := b0 (v 1 (by omega), false) (List.Mem.head _)
        have e02 := b0 (v 2 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
        have e11 := b1 (v 1 (by omega), true) (List.Mem.head _)
        have e13 := b1 (v 3 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
        simp only [Bool.false_eq_true, ite_false, ite_true] at e01 e02 e11 e13
        have hc01 : c0 = c1 := a0.symm.trans a1
        rw [e01, ← hc01] at e11
        have hcn := atom_eq_invP_imp_neut hc0 e11
        rw [hcn] at a0 e01 e02 hc01; rw [← hc01] at e13
        exact ⟨a0, e01, e02, e13⟩
      have hchain_dn : ∀ d i (hi : 3 ≤ i) (hiq : i ≤ q), i + d = q → rBad.val < i →
          embed x (v q (by omega)) = .neut → embed x (v i (by omega)) = .neut := by
        intro d; induction d with
        | zero => intro i _ _ hid _ hq'; have he : i = q := (by omega); subst he; exact hq'
        | succ d ih =>
            intro i hi hiq hid hr hq'
            have hn := ih (i + 1) (by omega) (by omega) (by omega) (by omega) hq'
            obtain ⟨c, _, h1, h2⟩ := hok ⟨i, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
            simp only [specs, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
              dite_false, Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
            have e2 := h2 (v (i + 1) (by omega), false) (List.Mem.head _); simp only [Bool.false_eq_true, ite_false, ite_true] at e2
            rw [hn] at e2; exact h1.trans e2.symm
      have hchain_up : ∀ i (hi : 3 ≤ i) (hiq : i ≤ q), (∀ j, 3 ≤ j → j < i → rBad.val ≠ j) →
          embed x (v 3 (by omega)) = .neut → embed x (v i (by omega)) = .neut := by
        intro i; induction i with
        | zero => intro h; cases h
        | succ i ih =>
            intro hi hiq hno h3
            by_cases h3e : i + 1 = 3
            · rw [show v (i + 1) (by omega) = v 3 (by omega) by dsimp only [v]; congr 1]; exact h3
            · have hp := ih (by omega) (by omega) (fun j hj1 hj2 => hno j hj1 (by omega)) h3
              obtain ⟨c, _, h1, h2⟩ := hok ⟨i, by omega⟩ (fun e => hno i (by omega) (by omega) (congrArg Fin.val e).symm)
              simp only [specs, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega,
                dite_false, Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
              have e2 := h2 (v (i + 1) (by omega), false) (List.Mem.head _)
              rw [hp] at h1; exact e2.trans h1.symm
      obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs ((memDecList_eq_true w vs).mp hw); have hi := i.isLt
      apply embed_eq_neut_imp_none
      have hiv : i.val < q + 1 := by omega
      change embed x (v i.val hiv) = .neut
      by_cases hb0 : rBad.val = 0
      · obtain ⟨hv2, hvq⟩ := hr2_ok (by omega)
        have h3n := hchain_dn (q - 3) 3 (by omega) (by omega) (by omega) (by omega) hvq
        obtain ⟨c1, _, a1, b1⟩ := hok ⟨1, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
        dsimp only [specs] at a1 b1; rw [dif_neg (by omega : (1 : Nat) ≠ 0), dif_pos rfl] at a1 b1
        simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a1 b1
        have e11 := b1 (v 1 (by omega), true) (List.Mem.head _)
        have e13 := b1 (v 3 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
        simp only [Bool.false_eq_true, ite_false, ite_true] at e11 e13
        rw [h3n] at e13; rw [← e13] at a1 e11
        generalize i.val = m at hiv
        match m with
        | 0 => exact a1
        | 1 => exact Mk.invP_inj e11
        | 2 => exact hv2
        | m + 3 => exact hchain_dn (q - (m + 3)) (m + 3) (by omega) (by omega) (by omega) (by omega) hvq
      · by_cases hb1 : rBad.val = 1
        · obtain ⟨hv2, hvq⟩ := hr2_ok (by omega)
          obtain ⟨c0, _, a0, b0⟩ := hok ⟨0, by omega⟩ (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega)
          dsimp only [specs] at a0 b0; rw [dif_pos rfl] at a0 b0
          simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a0 b0
          have e01 := b0 (v 1 (by omega), false) (List.Mem.head _)
          have e02 := b0 (v 2 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
          simp only [Bool.false_eq_true, ite_false, ite_true] at e01 e02
          rw [hv2] at e02; rw [← e02] at a0 e01
          generalize i.val = m at hiv
          match m with
          | 0 => exact a0
          | 1 => exact e01
          | 2 => exact hv2
          | m + 3 => exact hchain_dn (q - (m + 3)) (m + 3) (by omega) (by omega) (by omega) (by omega) hvq
        · obtain ⟨hv0, hv1, hv2, hv3⟩ := hr01_ok hb0 hb1
          by_cases hb2 : rBad.val = 2
          · generalize i.val = m at hiv
            match m with
            | 0 => exact hv0
            | 1 => exact hv1
            | 2 => exact hv2
            | m + 3 => exact hchain_up (m + 3) (by omega) (by omega) (fun j hj _ => by omega) hv3
          · obtain ⟨_, hvq⟩ := hr2_ok hb2
            generalize i.val = m at hiv
            match m with
            | 0 => exact hv0
            | 1 => exact hv1
            | 2 => exact hv2
            | m + 3 =>
                by_cases hle : m + 3 ≤ rBad.val
                · exact hchain_up (m + 3) (by omega) (by omega) (fun j _ hj2 => by omega) hv3
                · exact hchain_dn (q - (m + 3)) (m + 3) (by omega) (by omega) (by omega) (by omega) hvq)
  refine ⟨_, hW, ?_⟩
  rw [hsum, sumNat_congr _ (fun r : Fin q => 2 + (if decide (r.val < 3) then 1 else 0)) _
    (fun r _ => by
      dsimp only [specs]
      by_cases h0 : r.val = 0
      · rw [dif_pos h0, if_pos (decide_eq_true (by omega))]; rfl
      · by_cases h1 : r.val = 1
        · rw [dif_neg h0, dif_pos h1, if_pos (decide_eq_true (by omega))]; rfl
        · by_cases h2 : r.val = 2
          · rw [dif_neg h0, dif_neg h1, dif_pos h2, if_pos (decide_eq_true (by omega))]; rfl
          · rw [dif_neg h0, dif_neg h1, dif_neg h2, if_neg (by simp; omega)]; rfl),
    sumNat_add, sumNat_const, List.length_finRange, ← countP_eq_sumNat]
  have hcnt : ∀ m c, c ≤ m → (List.finRange m).countP (fun r : Fin m => decide (r.val < c)) = c := by
    intro m; induction m with
    | zero => intro c hc; have hc0 : c = 0 := (by omega); subst hc0; rfl
    | succ m ih =>
        intro c hc
        rw [List.finRange_succ_last, List.countP_append, List.countP_singleton, List.countP_map]
        simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
        by_cases hle : c ≤ m
        · rw [ih c hle]; simp [show ¬ m < c by omega]
        · have : c = m + 1 := by omega
          subst this
          rw [List.countP_eq_length.mpr (fun r _ => decide_eq_true (Nat.lt_succ_of_lt r.isLt)), List.length_finRange]; simp
  rw [hcnt q 3 hq]

private theorem e4_exists {n q : Nat} (hq : 4 ≤ q)
    (vs : List (Fin n)) (hlen : vs.length = q + 2) :
    ∃ E : Fin q → CloneTerm n, WeakAdmissibleE (fun v => memDecList v vs) q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = 2 * q + 4 := by
  let v (i : Nat) (hi : i < q + 2) : Fin n := vs[i]'(by omega)
  let specs (r : Fin q) : (Fin n × Bool) × List (Fin n × Bool) :=
    if h0 : r.val = 0 then ((v 0 (by omega), false), [(v 1 (by omega), false), (v 2 (by omega), false)])
    else if h1 : r.val = 1 then ((v 0 (by omega), true), [(v 3 (by omega), false), (v 4 (by omega), false)])
    else if h2 : r.val = 2 then ((v 1 (by omega), true), [(v 3 (by omega), true), (v 5 (by omega), false)])
    else if h3 : r.val = 3 then ((v 2 (by omega), true), [(v 4 (by omega), true), (v (q + 1) (by omega), true)])
    else ((v (r.val + 1) (by omega), false), [(v (r.val + 2) (by omega), false)])
  obtain ⟨hW, hsum⟩ := weakAdmissible_of_rows (fun w => memDecList w vs) (by omega) specs
    (fun r => by
      dsimp only [specs]
      split <;> (try split) <;> (try split) <;> (try split) <;>
        exact ⟨(memDecList_eq_true _ _).mpr (List.getElem_mem _), fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)⟩)
    (fun k x rBad hok w hw => by
      have hp_up : ∀ i (hi : 5 ≤ i) (hiq : i ≤ q + 1), (∀ j, 4 ≤ j → j + 2 ≤ i → rBad.val ≠ j) →
          embed x (v i (by omega)) = embed x (v 5 (by omega)) := by
        intro i; induction i with
        | zero => intro h; cases h
        | succ i ih =>
            intro hi hiq hno
            by_cases h5 : i + 1 = 5
            · dsimp only [v]; exact congrArg (embed x) (by congr 1)
            · have hp := ih (by omega) (by omega) (fun j hj1 hj2 => hno j hj1 (by omega))
              obtain ⟨c, _, h1, h2⟩ := hok ⟨i - 1, by omega⟩ (fun e => hno (i - 1) (by omega) (by omega) (congrArg Fin.val e).symm)
              simp only [specs, show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega, show i - 1 ≠ 2 by omega, show i - 1 ≠ 3 by omega,
                dite_false, show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
                Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
              have e2 := h2 (v (i + 1) (by omega), false) (List.Mem.head _)
              exact (e2.trans h1.symm).trans hp
      have hp_dn : ∀ d i (hi : 5 ≤ i) (hiq : i ≤ q + 1), i + d = q + 1 →
          (∀ j, 4 ≤ j → i ≤ j + 1 → j < q → rBad.val ≠ j) →
          embed x (v i (by omega)) = embed x (v (q + 1) (by omega)) := by
        intro d; induction d with
        | zero => intro i _ _ hid _; have he : i = q + 1 := (by omega); subst he; rfl
        | succ d ih =>
            intro i hi hiq hid hno
            have hn := ih (i + 1) (by omega) (by omega) (by omega) (fun j hj1 hj2 hj3 => hno j hj1 (by omega) hj3)
            obtain ⟨c, _, h1, h2⟩ := hok ⟨i - 1, by omega⟩ (fun e => hno (i - 1) (by omega) (by omega) (by omega) (congrArg Fin.val e).symm)
            simp only [specs, show i - 1 ≠ 0 by omega, show i - 1 ≠ 1 by omega, show i - 1 ≠ 2 by omega, show i - 1 ≠ 3 by omega,
              dite_false, show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega,
              Mk.invPBool, Bool.false_eq_true, ite_false] at h1 h2
            have e2 := h2 (v (i + 1) (by omega), false) (List.Mem.head _)
            exact (h1.trans e2.symm).trans hn
      have hget : ∀ (r : Fin q), rBad.val ≠ r.val → ∃ c, Mk.isCarrierAtom c ∧
          Mk.invPBool (specs r).1.2 (embed x (specs r).1.1) = c ∧
          ∀ p ∈ (specs r).2, Mk.invPBool p.2 (embed x p.1) = c := fun r hr =>
        hok r (fun e => hr (congrArg Fin.val e).symm)
      have hall_v : ∀ i (hi : i < q + 2), embed x (v i hi) = .neut := by
        by_cases hb0 : rBad.val = 0
        · obtain ⟨c1, hc1, a1, b1⟩ := hget ⟨1, by omega⟩ (by dsimp; omega)
          obtain ⟨c2, _, a2, b2⟩ := hget ⟨2, by omega⟩ (by dsimp; omega)
          obtain ⟨c3, _, a3, b3⟩ := hget ⟨3, by omega⟩ (by dsimp; omega)
          simp only [specs, (by omega : (1 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 0), (by omega : (3 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 2), dite_false, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a1 b1 a2 b2 a3 b3
          have e13 := b1 (v 3 (by omega), false) (List.Mem.head _)
          have e14 := b1 (v 4 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
          have e23 := b2 (v 3 (by omega), true) (List.Mem.head _)
          have e25 := b2 (v 5 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
          have e34 := b3 (v 4 (by omega), true) (List.Mem.head _)
          have e3q := b3 (v (q + 1) (by omega), true) (List.Mem.tail _ (List.Mem.head _))
          have hp5q := hp_up (q + 1) (by omega) (Nat.le_refl _) (fun j hj _ => by omega)
          simp only [Bool.false_eq_true, ite_false, ite_true] at e13 e14 e23 e25 e34 e3q
          have h1 : Mk.invP c1 = c2 := e13 ▸ e23
          have h2 : Mk.invP c1 = c3 := e14 ▸ e34
          rw [hp5q, e25, ← h1, ← h2] at e3q
          have hc1n := atom_eq_invP_imp_neut hc1 (by rw [← e3q, Mk.invP_invP])
          rw [hc1n] at h1 h2 a1 e13 e14; simp only [Mk.invP] at h1 h2
          rw [← h1] at a2 e25; rw [← h2] at a3
          intro i hi; match i with
          | 0 => exact Mk.invP_inj a1
          | 1 => exact Mk.invP_inj a2
          | 2 => exact Mk.invP_inj a3
          | 3 => exact e13
          | 4 => exact e14
          | m + 5 => exact (hp_up (m + 5) (by omega) (by omega) (fun j hj _ => by omega)).trans e25
        · by_cases hb1 : rBad.val = 1
          · obtain ⟨c0, hc0, a0, b0⟩ := hget ⟨0, by omega⟩ (by dsimp; omega)
            obtain ⟨c2, _, a2, b2⟩ := hget ⟨2, by omega⟩ (by dsimp; omega)
            obtain ⟨c3, _, a3, b3⟩ := hget ⟨3, by omega⟩ (by dsimp; omega)
            simp only [specs, (by omega : (1 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 0), (by omega : (3 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 2), dite_false, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a0 b0 a2 b2 a3 b3
            have e01 := b0 (v 1 (by omega), false) (List.Mem.head _)
            have e02 := b0 (v 2 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
            have e23 := b2 (v 3 (by omega), true) (List.Mem.head _)
            have e25 := b2 (v 5 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
            have e34 := b3 (v 4 (by omega), true) (List.Mem.head _)
            have e3q := b3 (v (q + 1) (by omega), true) (List.Mem.tail _ (List.Mem.head _))
            have hp5q := hp_up (q + 1) (by omega) (Nat.le_refl _) (fun j hj _ => by omega)
            simp only [Bool.false_eq_true, ite_false, ite_true] at e01 e02 e23 e25 e34 e3q
            have h1 : Mk.invP c0 = c2 := e01 ▸ a2
            have h2 : Mk.invP c0 = c3 := e02 ▸ a3
            rw [hp5q, e25, ← h1, ← h2] at e3q
            have hc0n := atom_eq_invP_imp_neut hc0 (by rw [← e3q, Mk.invP_invP])
            rw [hc0n] at h1 h2 a0 e01 e02; simp only [Mk.invP] at h1 h2
            rw [← h1] at e23 e25; rw [← h2] at e34
            intro i hi; match i with
            | 0 => exact a0
            | 1 => exact e01
            | 2 => exact e02
            | 3 => exact Mk.invP_inj e23
            | 4 => exact Mk.invP_inj e34
            | m + 5 => exact (hp_up (m + 5) (by omega) (by omega) (fun j hj _ => by omega)).trans e25
          · by_cases hb2 : rBad.val = 2
            · obtain ⟨c0, hc0, a0, b0⟩ := hget ⟨0, by omega⟩ (by dsimp; omega)
              obtain ⟨c1, _, a1, b1⟩ := hget ⟨1, by omega⟩ (by dsimp; omega)
              obtain ⟨c3, _, a3, b3⟩ := hget ⟨3, by omega⟩ (by dsimp; omega)
              simp only [specs, (by omega : (1 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 0), (by omega : (3 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 2), dite_false, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a0 b0 a1 b1 a3 b3
              have e01 := b0 (v 1 (by omega), false) (List.Mem.head _)
              have e02 := b0 (v 2 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
              have e13 := b1 (v 3 (by omega), false) (List.Mem.head _)
              have e14 := b1 (v 4 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
              have e34 := b3 (v 4 (by omega), true) (List.Mem.head _)
              have e3q := b3 (v (q + 1) (by omega), true) (List.Mem.tail _ (List.Mem.head _))
              simp only [Bool.false_eq_true, ite_false, ite_true] at e01 e02 e13 e14 e34 e3q
              have h1 : Mk.invP c0 = c1 := a0 ▸ a1
              have h2 : Mk.invP c0 = c3 := e02 ▸ a3
              rw [e14, ← h1, ← h2] at e34
              have hc0n := atom_eq_invP_imp_neut hc0 (by rw [← e34, Mk.invP_invP])
              rw [hc0n] at h1 h2 a0 e01 e02; simp only [Mk.invP] at h1 h2
              rw [← h1] at e13 e14; rw [← h2] at e3q
              have hvq : embed x (v (q + 1) (by omega)) = .neut := Mk.invP_inj (e3q.trans (rfl : Mk.neut = Mk.neut.invP))
              intro i hi; match i with
              | 0 => exact a0
              | 1 => exact e01
              | 2 => exact e02
              | 3 => exact e13
              | 4 => exact e14
              | m + 5 => exact (hp_dn (q + 1 - (m + 5)) (m + 5) (by omega) (by omega) (by omega) (fun j hj _ _ => by omega)).trans hvq
            · obtain ⟨c0, hc0, a0, b0⟩ := hget ⟨0, by omega⟩ (by omega)
              obtain ⟨c1, _, a1, b1⟩ := hget ⟨1, by omega⟩ (by omega)
              obtain ⟨c2, _, a2, b2⟩ := hget ⟨2, by omega⟩ (by omega)
              simp only [specs, (by omega : (1 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 0), (by omega : (2 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 0), (by omega : (3 : Nat) ≠ 1), (by omega : (3 : Nat) ≠ 2), dite_false, dite_true, Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a0 b0 a1 b1 a2 b2
              have e01 := b0 (v 1 (by omega), false) (List.Mem.head _)
              have e02 := b0 (v 2 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
              have e13 := b1 (v 3 (by omega), false) (List.Mem.head _)
              have e14 := b1 (v 4 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
              have e23 := b2 (v 3 (by omega), true) (List.Mem.head _)
              have e25 := b2 (v 5 (by omega), false) (List.Mem.tail _ (List.Mem.head _))
              simp only [Bool.false_eq_true, ite_false, ite_true] at e01 e02 e13 e14 e23 e25
              have h1 : Mk.invP c0 = c1 := a0 ▸ a1
              have h2 : Mk.invP c0 = c2 := e01 ▸ a2
              rw [e13, ← h1, ← h2] at e23
              have hc0n := atom_eq_invP_imp_neut hc0 (by rw [← e23, Mk.invP_invP])
              rw [hc0n] at h1 h2 a0 e01 e02; simp only [Mk.invP] at h1 h2
              rw [← h1] at e13 e14; rw [← h2] at e25
              intro i hi; match i with
              | 0 => exact a0
              | 1 => exact e01
              | 2 => exact e02
              | 3 => exact e13
              | 4 => exact e14
              | m + 5 =>
                  by_cases hb3 : rBad.val = 3
                  · exact (hp_up (m + 5) (by omega) (by omega) (fun j hj _ => by omega)).trans e25
                  · by_cases hle : m + 5 ≤ rBad.val + 1
                    · exact (hp_up (m + 5) (by omega) (by omega) (fun j _ hj2 => by omega)).trans e25
                    · obtain ⟨c3, _, a3, b3⟩ := hget ⟨3, by omega⟩ hb3
                      dsimp only [specs] at a3 b3
                      rw [dif_neg (by omega : (3 : Nat) ≠ 0), dif_neg (by omega : (3 : Nat) ≠ 1), dif_neg (by omega : (3 : Nat) ≠ 2), dif_pos rfl] at a3 b3
                      simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at a3 b3
                      have e3q := b3 (v (q + 1) (by omega), true) (List.Mem.tail _ (List.Mem.head _))
                      simp only [Bool.false_eq_true, ite_false, ite_true] at e3q
                      rw [e02] at a3; simp only [Mk.invP] at a3; rw [← a3] at e3q
                      exact (hp_dn (q + 1 - (m + 5)) (m + 5) (by omega) (by omega) (by omega) (fun j _ hj2 _ => by omega)).trans (Mk.invP_inj (e3q.trans (rfl : Mk.neut = Mk.neut.invP)))
      obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs ((memDecList_eq_true w vs).mp hw); have hi := i.isLt
      exact embed_eq_neut_imp_none (hall_v i.val (by omega)))
  refine ⟨_, hW, ?_⟩
  rw [hsum, sumNat_congr _ (fun r : Fin q => 2 + (if decide (r.val < 4) then 1 else 0)) _
    (fun r _ => by
      dsimp only [specs]
      by_cases h0 : r.val = 0
      · rw [dif_pos h0, if_pos (decide_eq_true (by omega))]; rfl
      · by_cases h1 : r.val = 1
        · rw [dif_neg h0, dif_pos h1, if_pos (decide_eq_true (by omega))]; rfl
        · by_cases h2 : r.val = 2
          · rw [dif_neg h0, dif_neg h1, dif_pos h2, if_pos (decide_eq_true (by omega))]; rfl
          · by_cases h3 : r.val = 3
            · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3, if_pos (decide_eq_true (by omega))]; rfl
            · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, if_neg (by simp; omega)]; rfl),
    sumNat_add, sumNat_const, List.length_finRange, ← countP_eq_sumNat]
  have hcnt : ∀ m c, c ≤ m → (List.finRange m).countP (fun r : Fin m => decide (r.val < c)) = c := by
    intro m; induction m with
    | zero => intro c hc; have hc0 : c = 0 := (by omega); subst hc0; rfl
    | succ m ih =>
        intro c hc
        rw [List.finRange_succ_last, List.countP_append, List.countP_singleton, List.countP_map]
        simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
        by_cases hle : c ≤ m
        · rw [ih c hle]; simp [show ¬ m < c by omega]
        · have : c = m + 1 := by omega
          subst this
          rw [List.countP_eq_length.mpr (fun r _ => decide_eq_true (Nat.lt_succ_of_lt r.isLt)), List.length_finRange]; simp
  rw [hcnt q 4 hq]

/-- **Theorem E (Upper bound / Attainment)**: for every cell `g`, `q ≥ 3`, and `h ≥ 1`, there exists
    a `WeakAdmissibleE` family of exact total length `sWeak q h = 2h + q - eta q h`. -/
theorem exists_weakAdmissibleE_opt {k n q : Nat} (g : Cell k n) (hq : 3 ≤ q) (hh : 1 ≤ g.hLen) :
    ∃ E : Fin q → CloneTerm n, WeakAdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = sWeak q g.hLen := by
  unfold sWeak eta
  by_cases hlt : g.hLen < q
  · have h := weakAdm_of_prefix g hq (Nat.le_refl g.hLen) (fun vs hl => e1_exists hq hh hlt vs hl)
    obtain ⟨E, hE, hl⟩ := h; exact ⟨E, hE, by simp [show g.hLen ≠ 0 by omega, hlt]; omega⟩
  · by_cases heq : g.hLen = q
    · have h := weakAdm_of_prefix g hq (show q - 1 ≤ g.hLen by omega)
        (fun vs hl => e1_exists hq (by omega) (by omega) vs hl)
      obtain ⟨E, hE, hl⟩ := h; exact ⟨E, hE, by rw [heq]; simp only [show q ≠ 0 by omega, show ¬ q < q by omega, Nat.le_succ, ite_false, ite_true]; omega⟩
    · by_cases h1 : g.hLen = q + 1
      · have h := weakAdm_of_prefix g hq (show q + 1 ≤ g.hLen by omega)
          (fun vs hl => e3_exists hq vs hl)
        obtain ⟨E, hE, hl⟩ := h; exact ⟨E, hE, by simp [show g.hLen ≠ 0 by omega, hlt, show g.hLen ≤ q + 1 by omega]; omega⟩
      · by_cases hq3 : q = 3
        · subst hq3
          by_cases h5 : g.hLen = 5
          · obtain ⟨E, hE, hl⟩ := exists_admissibleE_h5 g h5
            exact ⟨E, admissibleE_to_weak hE, by simp [h5]; omega⟩
          · obtain ⟨E, hE, hl⟩ := exists_admissibleE_general g (Nat.le_refl 3) (by omega)
            exact ⟨E, admissibleE_to_weak hE, by simp [show g.hLen ≠ 0 by omega, show ¬ g.hLen < 3 by omega, show ¬ g.hLen ≤ 4 by omega, h5]; omega⟩
        · have h := weakAdm_of_prefix g hq (show q + 2 ≤ g.hLen by omega)
            (fun vs hl => e4_exists (by omega) vs hl)
          obtain ⟨E, hE, hl⟩ := h
          exact ⟨E, hE, by simp [show g.hLen ≠ 0 by omega, hlt, show ¬ g.hLen ≤ q + 1 by omega, hq3]; omega⟩

/-- **Theorem E (Lower bound)**: every `WeakAdmissibleE` family of `q ≥ 3` rows over `h ≥ 1`
    neutral variables has total length at least `sWeak q h = 2h + q - eta q h`. -/
theorem weakAdmissibleE_lower {n q : Nat} (inB : Fin n → Bool) (hq : 3 ≤ q)
    (hh : 1 ≤ (List.finRange n).countP inB) (E : Fin q → CloneTerm n)
    (hE : WeakAdmissibleE inB q E) :
    sWeak q ((List.finRange n).countP inB) ≤ sumNat (fun r => leafCount (E r)) (List.finRange q) := by
  let h := (List.finRange n).countP inB
  let rows : List (NeutRow q n) := (List.finRange q).map fun r => ((r, false), bconjLits (E r))
  have hr_len : rows.length = q := by simp [rows]
  have hw : ∀ row ∈ rows, 1 ≤ row.2.length ∧ ∀ p ∈ row.2, inB p.1 = true := by
    intro row hr; rcases List.mem_map.mp hr with ⟨r, _, rfl⟩
    obtain ⟨_, hp, hb, _⟩ := bconjLits_spec (hE.2.2 r); exact ⟨hp, hb⟩
  have hdef : ∀ x : Word q n, (∀ v, false = true → x v = none) →
      (∃ v, inB v = true ∧ x v ≠ none) → 2 ≤ rows.countP (isDefective x) := by
    intro x _ hx
    obtain ⟨r1, r2, hne, hb1, hb2⟩ := hE.2.1.2 q x hx
    rw [List.countP_map]
    have h1 := countP_le_of_imp (fun r => decide (r = r1) || decide (r = r2))
      (isDefective x ∘ fun r : Fin q => ((r, false), bconjLits (E r))) (List.finRange q)
      (fun r _ hr => by
        rcases Bool.or_eq_true _ _ |>.mp hr with e | e <;> rw [decide_eq_true_iff.mp e]
        · simp [Function.comp_def, isDefective, (bconjLits_spec (hE.2.2 r1)).2.2.2 q x, hb1]
        · simp [Function.comp_def, isDefective, (bconjLits_spec (hE.2.2 r2)).2.2.2 q x, hb2])
    have hor := countP_or_add_and (fun r : Fin q => decide (r = r1)) (fun r => decide (r = r2)) (List.finRange q)
    have hand : (List.finRange q).countP (fun r => decide (r = r1) && decide (r = r2)) = 0 := by
      rw [countP_eq_zero_iff]; intro r _; by_cases e : r = r1 <;> simp [e, hne]
    rw [countP_eq_beq r1 _ (List.nodup_finRange q), countP_eq_beq r2 _ (List.nodup_finRange q),
        if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)] at hor
    omega
  have hh_eq : (List.finRange n).countP (fun v => inB v && !false) = h := by
    dsimp only [h]; rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro v _; simp
  obtain ⟨_, hsvar, hdel, _⟩ := rows_defective_bounds inB (fun _ => false) (by omega) rows hw (fun _ hc => by cases hc) hdef
  obtain ⟨_, hob3⟩ := rows_small_q_obstruction inB (fun _ => false) (by omega) rows hw (fun _ hc => by cases hc) hdef
  rw [hh_eq] at hsvar hdel hob3
  have hs_eq : sumNat (fun row => row.2.length) rows = sumNat (fun r => leafCount (E r)) (List.finRange q) := by
    simp only [rows, sumNat_map]; apply sumNat_congr; intro r _; exact (bconjLits_spec (hE.2.2 r)).1
  have hsv_eq : sumNat (fun row => row.2.countP (fun _ => !false)) rows = sumNat (fun row => row.2.length) rows := by
    apply sumNat_congr; intro row _; simp
  have hA_eq : sumNat (fun row => row.2.length - 1) rows + q = sumNat (fun row => row.2.length) rows := by
    have hgo : ∀ rs : List (NeutRow q n), (∀ r ∈ rs, 1 ≤ r.2.length) →
        sumNat (fun r => r.2.length - 1) rs + rs.length = sumNat (fun r => r.2.length) rs := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons r rt ih => intro hr; have := hr r (List.Mem.head _); have := ih (fun u hu => hr u (List.Mem.tail _ hu)); simp only [sumNat, List.length_cons]; omega
    have := hgo rows (fun r hr => (hw r hr).1); omega
  have ho_uniq : ∀ o : Fin q, rows.countP (fun row => decide (row.1.1 = o)) ≤ 1 := by
    intro o; rw [List.countP_map]; simp only [Function.comp_def]
    rw [countP_eq_beq o _ (List.nodup_finRange q), if_pos (List.mem_finRange o)]; exact Nat.le_refl 1
  have hdel_all : ∀ r : Fin q, h + (leafCount (E r) - 1) ≤ sumNat (fun row => row.2.length - 1) rows := by
    intro r
    have h1 := hdel r.val (by omega) ⟨⟨0, by omega⟩, ho_uniq _⟩
    have hget : (rows[r.val]'(by omega)).2.length = leafCount (E r) := by
      simp only [rows, List.getElem_map, List.getElem_finRange]
      exact (bconjLits_spec (hE.2.2 r)).1
    rwa [hget] at h1
  let s := sumNat (fun r => leafCount (E r)) (List.finRange q)
  let A := sumNat (fun row => row.2.length - 1) rows
  have h2h : 2 * h ≤ s := by omega
  have hAh1 : h + 1 ≤ A := by
    have := hdel_all ⟨0, by omega⟩
    by_cases hAe : A = h
    · exfalso
      have hall1 : ∀ r : Fin q, leafCount (E r) = 1 := by
        intro r; have := hdel_all r; have := leafCount_pos (E r); omega
      have : s = q := by
        dsimp only [s]; rw [sumNat_congr _ (fun _ => 1) _ (fun r _ => hall1 r), sumNat_const, Nat.one_mul, List.length_finRange]
      omega
    · omega
  have hAh2 : q ≤ h → h + 2 ≤ A := by
    intro hqh
    by_cases hAe : A = h + 1
    · exfalso
      have hall2 : ∀ r : Fin q, leafCount (E r) ≤ 2 := by intro r; have := hdel_all r; omega
      have hsq : s ≤ 2 * q := by
        have := sumNat_le (fun r => leafCount (E r)) (fun _ => 2) (List.finRange q) (fun r _ => hall2 r)
        rw [sumNat_const, List.length_finRange] at this; exact this
      omega
    · omega
  change sWeak q h ≤ s; unfold sWeak eta
  by_cases hlt : h < q
  · simp only [show h ≠ 0 by omega, hlt, ite_false, ite_true]; omega
  · by_cases hle : h ≤ q + 1
    · have := hAh2 (by omega); simp only [show h ≠ 0 by omega, hlt, hle, ite_false, ite_true]; omega
    · by_cases h35 : q = 3 ∧ h = 5
      · have := hob3 (by omega) (by omega) hh (by omega)
        simp only [h35.1, h35.2, show ¬ (5 : Nat) = 0 by omega, show ¬ (5 : Nat) < 3 by omega,
          show ¬ (5 : Nat) ≤ 3 + 1 by omega, and_self, ite_false, ite_true]; omega
      · simp only [show h ≠ 0 by omega, hlt, hle, h35, ite_false]; omega

/-- **Theorem A (Complete Raw-Leaf Classification)**: for ALL `k, n` and ALL admissible cells
    `g : Cell k n`, `exactMinLeaves g` is attained and is a universal lower bound. -/
theorem theorem_A_complete_classification {k n : Nat} (g : Cell k n) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t = exactMinLeaves g ∧
      ∀ t' : CloneTerm n, IsExactGuardFor g t' → exactMinLeaves g ≤ leafCount t' := by
  have hbpos := g.hblocks_pos; have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  unfold exactMinLeaves
  by_cases hb1 : g.blocks = 1
  · simp only [hb1, ite_true]
    by_cases hh0 : g.hLen = 0
    · simp only [hh0, ite_true]; obtain ⟨hlb, t, ht, hl⟩ := theorem_T1_even g hb1 hh0; exact ⟨t, ht, hl, hlb⟩
    · simp only [hh0, ite_false]
      by_cases hc1 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
      · simp only [hc1, ite_true]; obtain ⟨hlb, t, ht, hl⟩ := theorem_T1_mixed_single g hb1 (by omega) hc1; exact ⟨t, ht, hl, hlb⟩
      · simp only [hc1, ite_false]; have := g.blockSize_pos ⟨0, g.hblocks_pos⟩
        obtain ⟨hlb, t, ht, hl⟩ := theorem_T1_mixed_multi g hb1 (by omega) (by omega); exact ⟨t, ht, hl, hlb⟩
  · simp only [hb1, ite_false]
    by_cases hb2 : g.blocks = 2
    · simp only [hb2, ite_true]
      by_cases h5 : g.hLen ≤ 5
      · simp only [h5, ite_true]; obtain ⟨hlb, t, ht, hl⟩ := theorem_T5_exact_b2_h_le5 g hb2 h5; exact ⟨t, ht, hl, hlb⟩
      · simp only [h5, ite_false]; obtain ⟨hlb, t, ht, hl⟩ := theorem_B_b2_h_ge6_exact g hb2 (by omega); exact ⟨t, ht, hl, hlb⟩
    · simp only [hb2, ite_false]
      have hb3 : 3 ≤ g.blocks := by omega
      by_cases hh0 : g.hLen = 0
      · simp only [eta, hh0, ite_true, Nat.sub_zero]
        obtain ⟨hlb, t, ht, hl⟩ := theorem_T2_h0 g (by omega) hh0; exact ⟨t, ht, hl, hlb⟩
      · have hh1 : 1 ≤ g.hLen := by omega
        obtain ⟨E, hE, hsE⟩ := exists_weakAdmissibleE_opt g hb3 hh1
        refine ⟨gammaUnivEmb g hb3 E, gammaUnivEmb_exact g hb3 hb3 (Nat.le_refl _) E hE, ?_, fun t' ht' => ?_⟩
        · rw [gammaUnivEmb_leafCount g hb3 (Nat.le_refl _) E, hsE]; unfold sWeak eta
          by_cases hlt : g.hLen < g.blocks
          · simp [hh0, hlt]; omega
          · by_cases hle : g.hLen ≤ g.blocks + 1
            · simp [hh0, hlt, hle]; omega
            · by_cases h35 : g.blocks = 3 ∧ g.hLen = 5
              · simp [h35.1, h35.2]; omega
              · simp [hh0, hlt, hle, h35]; omega
        · have hc5 := improved_neutral_budget g (by omega) hh1 t' ht'
          by_cases hlt : g.hLen < g.blocks
          · simp only [eta, hh0, hlt, ite_false, ite_true] at hc5 ⊢; omega
          · by_cases hle : g.hLen ≤ g.blocks + 1
            · simp only [eta, hh0, hlt, hle, ite_false, ite_true] at hc5 ⊢; omega
            · by_cases h35 : g.blocks = 3 ∧ g.hLen = 5
              · have ht3 := (theorem_T3_lower_b3 g h35.1 hh1 t' ht').1 (by omega)
                rw [h35.1] at hbm ⊢; rw [h35.2]; simp [eta]; omega
              · simp only [eta, hh0, hlt, hle, h35, ite_false]
                by_cases hb3e : g.blocks = 3
                · have hh5ne : g.hLen ≠ 5 := fun h5 => h35 ⟨hb3e, h5⟩
                  have ht3 := (theorem_T3_lower_b3 g hb3e hh1 t' ht').2 (by clear h35; omega)
                  rw [hb3e] at hbm ⊢; clear h35; omega
                · have ht4 := theorem_T3_lower_b_ge4 g (by omega) hh1 t' ht'; omega

/-- **Theorem A Corollary (Exact Full-Saving Threshold)**: for `b ≥ 3`,
    `L_min(k, g) = 4b^2 + 2n - 3b ↔ (b = 3 ∧ h ≥ 6) ∨ (b ≥ 4 ∧ h ≥ b + 2)`. -/
theorem theorem_A_full_saving_threshold {k n : Nat} (g : Cell k n) (hb : 3 ≤ g.blocks) :
    exactMinLeaves g = 4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks ↔
      (g.blocks = 3 ∧ 6 ≤ g.hLen) ∨ (4 ≤ g.blocks ∧ g.blocks + 2 ≤ g.hLen) := by
  have hbm := g.blocks_le_mLen; have hmn := g.hLen_add_mLen
  unfold exactMinLeaves eta
  simp only [show g.blocks ≠ 1 by omega, show g.blocks ≠ 2 by omega, ite_false]
  have hX : 3 * g.blocks ≤ 4 * g.blocks * g.blocks := by
    have : 1 * g.blocks ≤ g.blocks * g.blocks := Nat.mul_le_mul_right g.blocks (by omega)
    rw [Nat.mul_assoc]; omega
  generalize 4 * g.blocks * g.blocks = X at hX ⊢
  have hiff_d : ∀ d : Nat, d ≤ g.blocks → (X + 2 * (n - g.blocks) - d = X + 2 * n - 3 * g.blocks ↔ d = g.blocks) :=
    fun d _ => ⟨fun h => by omega, fun h => by omega⟩
  by_cases h0 : g.hLen = 0
  · simp only [h0, ite_true, hiff_d 0 (Nat.zero_le _)]; exact ⟨fun h => absurd h (by omega), fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exfalso <;> omega⟩
  · by_cases h1 : g.hLen < g.blocks
    · simp only [h0, h1, ite_false, ite_true, hiff_d (g.hLen - 1) (by omega)]; exact ⟨fun h => absurd h (by omega), fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exfalso <;> omega⟩
    · by_cases h2 : g.hLen ≤ g.blocks + 1
      · simp only [h0, h1, h2, ite_false, ite_true, hiff_d (g.hLen - 2) (by omega)]; exact ⟨fun h => absurd h (by omega), fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exfalso <;> omega⟩
      · by_cases h35 : g.blocks = 3 ∧ g.hLen = 5
        · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h35, hiff_d 2 (by omega)]; exact ⟨fun h => absurd h (by omega), fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exfalso <;> omega⟩
        · simp only [h0, h1, h2, h35, ite_false, hiff_d g.blocks (Nat.le_refl _), true_iff]
          by_cases hb3 : g.blocks = 3
          · have hh5ne : g.hLen ≠ 5 := fun h5 => h35 ⟨hb3, h5⟩
            exact Or.inl ⟨hb3, by clear h35; omega⟩
          · exact Or.inr ⟨by omega, by omega⟩

/-- **Theorem E (Combined Exact Formula)** for cells `g` with `q ≥ 3, h ≥ 1`. -/
theorem theorem_E_sWeak_exact {k n q : Nat} (g : Cell k n) (hq : 3 ≤ q) (hh : 1 ≤ g.hLen) :
    (∀ E : Fin q → CloneTerm n, WeakAdmissibleE g.inB q E →
      sWeak q g.hLen ≤ sumNat (fun r => leafCount (E r)) (List.finRange q)) ∧
    (∃ E : Fin q → CloneTerm n, WeakAdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = sWeak q g.hLen) := by
  have hh_eq : (List.finRange n).countP g.inB = g.hLen := by
    unfold Cell.hLen Cell.neutralList; rw [length_filter_eq_countP]
  exact ⟨fun E hE => hh_eq ▸ weakAdmissibleE_lower g.inB hq (hh_eq.symm ▸ hh) E hE,
         exists_weakAdmissibleE_opt g hq hh⟩

/-! ### 7. Theorem F: Exact Cost of Strict `(P0)–(P1)` Admissibility -/

/-- Exact minimum total length `s_strict(q, h)` of a strictly admissible `q`-row family (`q ≥ 3, h ≥ 1`). -/
def sStrictFormula (q h : Nat) : Nat :=
  if h = 1 then 2 * q - 1
  else max (2 * q) (2 * h + (q - h / (q - 1)))

/-- **Theorem F (Quadratic Threshold)**: `sStrictFormula q h = 2h ↔ h ≥ q(q - 1)` for `q ≥ 3, h ≥ 1`. -/
theorem theorem_F_strict_threshold {q h : Nat} (hq : 3 ≤ q) (hh : 1 ≤ h) :
    sStrictFormula q h = 2 * h ↔ q * (q - 1) ≤ h := by
  unfold sStrictFormula
  have hdiv : q ≤ h / (q - 1) ↔ q * (q - 1) ≤ h := Nat.le_div_iff_mul_le (by omega)
  have hqle : q * 2 ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
  by_cases h1 : h = 1
  · subst h1; simp only [ite_true]; exact ⟨fun h => by omega, fun h => by omega⟩
  · simp only [h1, ite_false]; constructor
    · intro he; exact hdiv.mp (by omega)
    · intro hge; have := hdiv.mpr hge; omega

/-- Helper: double-count `choose (countP p l) 2 = countP (p ·.1 && p ·.2) (allPairs l)`. -/
private theorem countP_allPairs_and {α : Type} (p : α → Bool) :
    (l : List α) → (allPairs l).countP (fun pr => p pr.1 && p pr.2) = choose (l.countP p) 2
  | [] => rfl
  | a :: as => by
      have ih := countP_allPairs_and p as
      simp only [allPairs, List.countP_append, List.countP_map, ih, List.countP_cons]
      cases hpa : p a with
      | false =>
          have hz : as.countP ((fun pr => p pr.1 && p pr.2) ∘ fun y => (a, y)) = 0 := by
            rw [countP_eq_zero_iff]; intro y _; simp [hpa]
          simp [hz]
      | true =>
          have h1 : as.countP ((fun pr => p pr.1 && p pr.2) ∘ fun y => (a, y)) = as.countP p := by
            rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro y _; simp [hpa]
          rw [h1]; simp only [ite_true]; rw [show choose (as.countP p + 1) 2 = choose (as.countP p) 1 + choose (as.countP p) 2 from rfl, choose_one]

private theorem countP_finRange_lt (m c : Nat) (hc : c ≤ m) :
    (List.finRange m).countP (fun r : Fin m => decide (r.val < c)) = c := by
  induction m with
  | zero => have hc0 : c = 0 := (by omega); subst hc0; rfl
  | succ m ih =>
      rw [List.finRange_succ_last, List.countP_append, List.countP_singleton, List.countP_map]
      simp only [Function.comp_def, Fin.val_castSucc, Fin.val_last]
      by_cases hle : c ≤ m
      · rw [ih hle]; simp [show ¬ m < c by omega]
      · have : c = m + 1 := by omega
        subst this
        rw [List.countP_eq_length.mpr (fun r _ => decide_eq_true (Nat.lt_succ_of_lt r.isLt)), List.length_finRange]; simp

/-- **Theorem F (Lower bound)**: every `AdmissibleE inB q E` (`q ≥ 3, h ≥ 1`) satisfies
    `sStrictFormula q h ≤ ∑ L(E_r)`. -/
theorem sStrict_lower {n q : Nat} (inB : Fin n → Bool) (hq : 3 ≤ q)
    (hh : 1 ≤ (List.finRange n).countP inB) (E : Fin q → CloneTerm n)
    (hE : AdmissibleE inB q E) :
    sStrictFormula q ((List.finRange n).countP inB) ≤
      sumNat (fun r => leafCount (E r)) (List.finRange q) := by
  let h := (List.finRange n).countP inB
  let s := sumNat (fun r => leafCount (E r)) (List.finRange q)
  let L (r : Fin q) : List (Fin n × Bool) := bconjLits (E r)
  have hL_spec : ∀ r, (L r).length = leafCount (E r) ∧ 1 ≤ (L r).length ∧
      (∀ p ∈ L r, inB p.1 = true) ∧ (∀ (k : Nat) (x : Word k n), eCoreVal x (L r) = evalTerm (embed x) (E r)) :=
    fun r => bconjLits_spec (hE.2 r)
  let has (r : Fin q) (v : Fin n) : Bool := (L r).any (fun p => decide (p.1 = v))
  let isDead (r : Fin q) : Bool :=
    (List.finRange n).any (fun v => (L r).any (fun p => decide (p = (v, false))) && (L r).any (fun p => decide (p = (v, true))))
  have hlive_uniq : ∀ r, isDead r = false → ∀ v f1 f2, (v, f1) ∈ L r → (v, f2) ∈ L r → f1 = f2 := by
    intro r hd v f1 f2 h1 h2
    cases f1 <;> cases f2
    · rfl
    · exfalso; have : isDead r = true := List.any_eq_true.mpr ⟨v, List.mem_finRange v, Bool.and_eq_true _ _ |>.mpr ⟨List.any_eq_true.mpr ⟨(v, false), h1, decide_eq_true rfl⟩, List.any_eq_true.mpr ⟨(v, true), h2, decide_eq_true rfl⟩⟩⟩; rw [hd] at this; cases this
    · exfalso; have : isDead r = true := List.any_eq_true.mpr ⟨v, List.mem_finRange v, Bool.and_eq_true _ _ |>.mpr ⟨List.any_eq_true.mpr ⟨(v, false), h2, decide_eq_true rfl⟩, List.any_eq_true.mpr ⟨(v, true), h1, decide_eq_true rfl⟩⟩⟩; rw [hd] at this; cases this
    · rfl
  have hdead_extra : ∀ r, (List.finRange n).countP (has r) + (if isDead r then 1 else 0) ≤ leafCount (E r) := by
    intro r; rw [← (hL_spec r).1]
    obtain ⟨h1, h2⟩ := countP_distinct_vars_le (L r)
    cases hd : isDead r with
    | false => exact h1
    | true =>
        simp only [ite_true]
        by_cases he : (List.finRange n).countP (has r) = (L r).length
        · exfalso; obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hd
          simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨_, hm1, he1⟩, ⟨_, hm2, he2⟩⟩ := hv
          have := h2 he v false true (he1 ▸ hm1) (he2 ▸ hm2); cases this
        · dsimp only [has] at he ⊢; omega
  have hdead_ge2 : ∀ r, isDead r = true → 2 ≤ leafCount (E r) := by
    intro r hd; obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hd
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨_, hm1, he1⟩, _⟩ := hv
    have hpos : 1 ≤ (List.finRange n).countP (has r) :=
      (countP_pos_iff_exists _ _).mpr ⟨v, List.mem_finRange v, List.any_eq_true.mpr ⟨(v, false), he1 ▸ hm1, decide_eq_true rfl⟩⟩
    have := hdead_extra r; simp [hd] at this; omega
  have hcov : ∀ v, inB v = true → 2 ≤ (List.finRange q).countP (fun r => has r v) := by
    intro v hvB
    let x : Word 1 n := fun w => if w = v then some (⟨0, by omega⟩, false) else none
    obtain ⟨r1, r2, hne, hb1, hb2⟩ := (weakSelector_of_strict hE.1).2 1 x ⟨v, hvB, by simp [x]⟩
    have hmem_of : ∀ r, evalTerm (embed x) (E r) = .bot → has r v = true := by
      intro r hrb
      by_cases ha : has r v = true
      · exact ha
      · exfalso; rw [← (hL_spec r).2.2.2 1 x] at hrb
        have he : eCoreVal x (L r) = .neut := by
          rw [eCoreVal_eq_atom_iff x .neut trivial (L r) (hL_spec r).2.1]
          intro p hp
          have hne' : p.1 ≠ v := fun e => ha (List.any_eq_true.mpr ⟨p, hp, decide_eq_true e⟩)
          simp [embed, x, hne', embedAtom, Mk.invPBool_neut]
        rw [he] at hrb; cases hrb
    have h1 := countP_le_of_imp (fun r => decide (r = r1) || decide (r = r2)) (fun r => has r v) (List.finRange q)
      (fun r _ hr => by rcases Bool.or_eq_true _ _ |>.mp hr with e | e <;> rw [decide_eq_true_iff.mp e]; exact hmem_of r1 hb1; exact hmem_of r2 hb2)
    have hor := countP_or_add_and (fun r : Fin q => decide (r = r1)) (fun r => decide (r = r2)) (List.finRange q)
    have hand : (List.finRange q).countP (fun r => decide (r = r1) && decide (r = r2)) = 0 := by
      rw [countP_eq_zero_iff]; intro r _; by_cases e : r = r1 <;> simp [e, hne]
    rw [countP_eq_beq r1 _ (List.nodup_finRange q), countP_eq_beq r2 _ (List.nodup_finRange q),
        if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)] at hor
    omega
  have hlive_dead : ∀ ra rb : Fin q, ra ≠ rb → isDead ra = false →
      1 ≤ (List.finRange n).countP (fun v => has ra v && has rb v) := by
    intro ra rb hne hda
    by_cases hz : (List.finRange n).countP (fun v => has ra v && has rb v) = 0
    · exfalso
      let x : Word 1 n := fun v => match findSign v (L ra) with
        | none => none | some f => some (⟨0, by omega⟩, f)
      have hxa : evalTerm (embed x) (E ra) = .atom ⟨0, by omega⟩ false := by
        rw [← (hL_spec ra).2.2.2 1 x]
        exact read_once_align (L ra) (hL_spec ra).2.1 (hlive_uniq ra hda) ⟨0, by omega⟩ false x
          (fun v f hf => by simp [x, hf])
      have hxb : evalTerm (embed x) (E rb) = .neut := by
        rw [← (hL_spec rb).2.2.2 1 x, eCoreVal_eq_atom_iff x .neut trivial (L rb) (hL_spec rb).2.1]
        intro ⟨v, f⟩ hm
        have hbT : has rb v = true := List.any_eq_true.mpr ⟨(v, f), hm, decide_eq_true rfl⟩
        have haF : has ra v = false := by
          have := (countP_eq_zero_iff _ _).mp hz v (List.mem_finRange v); simp [hbT] at this; exact this
        have hfn : findSign v (L ra) = none := (findSign_none_iff v (L ra)).mpr fun f' hm' => by
          have ht : has ra v = true := List.any_eq_true.mpr ⟨(v, f'), hm', decide_eq_true rfl⟩; rw [ht] at haF; cases haF
        simp [embed, x, hfn, embedAtom, Mk.invPBool_neut]
      have hx_ex : ∃ v, inB v = true ∧ x v ≠ none := by
        cases hl : L ra with
        | nil => have := (hL_spec ra).2.1; rw [hl] at this; cases this
        | cons p0 _ => exact ⟨p0.1, (hL_spec ra).2.2.1 p0 (hl ▸ List.Mem.head _), by simp [x, hl, findSign]⟩
      rcases hE.1.2.2 1 x hx_ex with ⟨r, _, hall⟩ | ⟨hnb, _⟩
      · by_cases hrr : ra = r
        · subst hrr; have := hall rb hne.symm; rw [hxb] at this; cases this
        · have := hall ra hrr; rw [hxa] at this; cases this
      · rcases hnb ra with hc | hc <;> (rw [hxa] at hc; cases hc)
    · omega
  have hlive_live : ∀ ra rb : Fin q, ra ≠ rb → isDead ra = false → isDead rb = false →
      2 ≤ (List.finRange n).countP (fun v => has ra v && has rb v) := by
    intro ra rb hne hda hdb
    have hge1 := hlive_dead ra rb hne hda
    by_cases h1 : (List.finRange n).countP (fun v => has ra v && has rb v) = 1
    · exfalso
      obtain ⟨v0, _, hv0⟩ := (countP_pos_iff_exists _ _).mp hge1
      simp only [Bool.and_eq_true] at hv0
      obtain ⟨pa, hpa, hpav⟩ := List.any_eq_true.mp hv0.1
      obtain ⟨pb, hpb, hpbv⟩ := List.any_eq_true.mp hv0.2
      have hpa' : (v0, pa.2) ∈ L ra := (decide_eq_true_iff.mp hpav) ▸ hpa
      have hpb' : (v0, pb.2) ∈ L rb := (decide_eq_true_iff.mp hpbv) ▸ hpb
      let d := xor pa.2 pb.2
      let x : Word 1 n := fun v =>
        match findSign v (L ra) with
        | some fa => some (⟨0, by omega⟩, fa)
        | none => match findSign v (L rb) with
          | some fb => some (⟨0, by omega⟩, xor d fb)
          | none => none
      have hxa : evalTerm (embed x) (E ra) = .atom ⟨0, by omega⟩ false := by
        rw [← (hL_spec ra).2.2.2 1 x]
        exact read_once_align (L ra) (hL_spec ra).2.1 (hlive_uniq ra hda) ⟨0, by omega⟩ false x
          (fun v fa hfa => by simp [x, hfa])
      have hxb : evalTerm (embed x) (E rb) = .atom ⟨0, by omega⟩ d := by
        rw [← (hL_spec rb).2.2.2 1 x]
        exact read_once_align (L rb) (hL_spec rb).2.1 (hlive_uniq rb hdb) ⟨0, by omega⟩ d x (fun v fb hfb => by
          simp only [x]; cases hfa : findSign v (L ra) with
          | none => simp [hfb]
          | some fa =>
              have mA := findSign_mem v (L ra) fa hfa
              have mB := findSign_mem v (L rb) fb hfb
              have hveq : v = v0 := by
                by_cases hne' : v = v0
                · exact hne'
                · exfalso
                  have haT : has ra v = true := List.any_eq_true.mpr ⟨(v, fa), mA, decide_eq_true rfl⟩
                  have hbT : has rb v = true := List.any_eq_true.mpr ⟨(v, fb), mB, decide_eq_true rfl⟩
                  have hg := countP_le_of_imp (fun w => decide (w = v) || decide (w = v0)) (fun w => has ra w && has rb w) (List.finRange n)
                    (fun w _ hw => by rcases Bool.or_eq_true _ _ |>.mp hw with e | e <;> rw [decide_eq_true_iff.mp e]; simp [haT, hbT]; simp [hv0.1, hv0.2])
                  have hor := countP_or_add_and (fun w : Fin n => decide (w = v)) (fun w => decide (w = v0)) (List.finRange n)
                  have hand : (List.finRange n).countP (fun w => decide (w = v) && decide (w = v0)) = 0 := by
                    rw [countP_eq_zero_iff]; intro w _; by_cases e : w = v <;> simp [e, hne']
                  rw [countP_eq_beq v _ (List.nodup_finRange n), countP_eq_beq v0 _ (List.nodup_finRange n),
                      if_pos (List.mem_finRange v), if_pos (List.mem_finRange v0)] at hor
                  omega
              subst hveq
              rw [hlive_uniq ra hda v fa pa.2 mA hpa', hlive_uniq rb hdb v fb pb.2 mB hpb']
              congr 2; dsimp only [d]; cases pa.2 <;> cases pb.2 <;> rfl)
      have hx_ex : ∃ v, inB v = true ∧ x v ≠ none := by
        exact ⟨v0, (hL_spec ra).2.2.1 _ hpa', by
          cases hf : findSign v0 (L ra) with
          | none => exact absurd hpa' ((findSign_none_iff v0 (L ra)).mp hf pa.2)
          | some _ => simp [x, hf]⟩
      rcases hE.1.2.2 1 x hx_ex with ⟨r, _, hall⟩ | ⟨hnb, _⟩
      · by_cases hrr : ra = r
        · subst hrr; have := hall rb hne.symm; rw [hxb] at this; cases this
        · have := hall ra hrr; rw [hxa] at this; cases this
      · rcases hnb ra with hc | hc <;> (rw [hxa] at hc; cases hc)
    · omega
  let d := (List.finRange q).countP isDead
  let l := (List.finRange q).countP (fun r => !isDead r)
  have hdl : d + l = q := by
    have := countP_add_not isDead (List.finRange q); rwa [List.length_finRange] at this
  have h2h_eq : 2 * h + (q - h / (q - 1)) ≤ s := by
    let dv (v : Fin n) : Nat := (List.finRange q).countP (fun r => has r v)
    have hsum_dv : sumNat (fun v => if inB v then dv v else 0) (List.finRange n) + d ≤ s := by
      have hsw : sumNat (fun v => if inB v then dv v else 0) (List.finRange n) =
          sumNat (fun r => (List.finRange n).countP (fun v => inB v && has r v)) (List.finRange q) := by
        have h1 : sumNat (fun v => if inB v then dv v else 0) (List.finRange n) =
            sumNat (fun v => sumNat (fun r => if inB v && has r v then 1 else 0) (List.finRange q)) (List.finRange n) := by
          apply sumNat_congr; intro v _; dsimp only [dv]; rw [countP_eq_sumNat]
          cases inB v <;> simp [sumNat_const]
        rw [h1, sumNat_swap]; apply sumNat_congr; intro r _; rw [countP_eq_sumNat]
      rw [hsw]
      have hd_eq : d = sumNat (fun r => if isDead r then 1 else 0) (List.finRange q) := countP_eq_sumNat _ _
      rw [hd_eq, ← sumNat_add]
      apply sumNat_le; intro r _
      have := countP_le_of_imp (fun v => inB v && has r v) (has r) (List.finRange n)
        (fun v _ hv => (Bool.and_eq_true _ _ |>.mp hv).2)
      have := hdead_extra r; omega
    have hsum_ch_eq : sumNat (fun v => if inB v then choose (dv v) 2 else 0) (List.finRange n) =
        sumNat (fun pr => (List.finRange n).countP (fun v => inB v && has pr.1 v && has pr.2 v)) (allPairs (List.finRange q)) := by
      have h1 : sumNat (fun v => if inB v then choose (dv v) 2 else 0) (List.finRange n) =
          sumNat (fun v => sumNat (fun pr => if inB v && has pr.1 v && has pr.2 v then 1 else 0) (allPairs (List.finRange q))) (List.finRange n) := by
        apply sumNat_congr; intro v _; rw [← countP_allPairs_and (fun r => has r v)]
        rw [countP_eq_sumNat]; cases inB v <;> simp [sumNat_const, Bool.and_assoc]
      rw [h1, sumNat_swap]; apply sumNat_congr; intro pr _; rw [countP_eq_sumNat]
    have hlow_ch : l * (q - 1) ≤ sumNat (fun v => if inB v then choose (dv v) 2 else 0) (List.finRange n) := by
      rw [hsum_ch_eq]
      let w (pr : Fin q × Fin q) : Nat :=
        (if !isDead pr.1 then 1 else 0) + (if !isDead pr.2 then 1 else 0)
      have hle_w : sumNat w (allPairs (List.finRange q)) ≤
          sumNat (fun pr => (List.finRange n).countP (fun v => inB v && has pr.1 v && has pr.2 v)) (allPairs (List.finRange q)) := by
        apply sumNat_le; intro pr hpr
        have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise q) hpr
        have hne : pr.1 ≠ pr.2 := fun e => by have := congrArg Fin.val e; omega
        have heq_inB : (List.finRange n).countP (fun v => inB v && has pr.1 v && has pr.2 v) =
            (List.finRange n).countP (fun v => has pr.1 v && has pr.2 v) := by
          rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro v _
          cases h1 : has pr.1 v with
          | false => simp
          | true =>
              obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp h1
              have hvB : inB v = true := (decide_eq_true_iff.mp hpv) ▸ (hL_spec pr.1).2.2.1 p hp
              simp [hvB]
        rw [heq_inB]; dsimp only [w]
        cases d1 : isDead pr.1 <;> cases d2 : isDead pr.2
        · exact hlive_live pr.1 pr.2 hne d1 d2
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero]; exact hlive_dead pr.1 pr.2 hne d1
        · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, Nat.zero_add]; have := hlive_dead pr.2 pr.1 hne.symm d2
          have hcm : (List.finRange n).countP (fun v => has pr.1 v && has pr.2 v) =
              (List.finRange n).countP (fun v => has pr.2 v && has pr.1 v) := by
            rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro v _; simp [Bool.and_comm]
          omega
        · exact Nat.zero_le _
      have hsum_w : ∀ (p : Fin q → Bool) (ls : List (Fin q)),
          sumNat (fun pr => (if p pr.1 then 1 else 0) + (if p pr.2 then 1 else 0)) (allPairs ls) =
          ls.countP p * (ls.length - 1) := by
        intro p ls; induction ls with
        | nil => rfl
        | cons a as ih =>
            simp only [allPairs, sumNat_append, sumNat_map, ih, List.countP_cons, List.length_cons, Nat.add_sub_cancel]
            have h1 : sumNat (fun y => (if p a then 1 else 0) + (if p y then 1 else 0)) as =
                (if p a then as.length else 0) + as.countP p := by
              rw [sumNat_add, sumNat_const, ← countP_eq_sumNat]; cases p a <;> simp
            rw [h1]
            cases as with
            | nil => cases p a <;> simp
            | cons _ _ =>
                simp only [List.length_cons, Nat.add_sub_cancel]
                cases hpa : p a <;> simp only [hpa, Bool.false_eq_true, ite_true, ite_false, List.length_cons, Nat.add_mul, Nat.mul_add] <;> omega
      have hw_eq := hsum_w (fun r => !isDead r) (List.finRange q)
      rw [List.length_finRange] at hw_eq
      dsimp only [w] at hle_w; dsimp only [l]; omega
    have hhi_ch : sumNat (fun v => if inB v then choose (dv v) 2 else 0) (List.finRange n) ≤
        h + (q - 1) * (sumNat (fun v => if inB v then dv v else 0) (List.finRange n) - 2 * h) := by
      have hpt : ∀ v : Fin n, inB v = true → choose (dv v) 2 ≤ 1 + (q - 1) * (dv v - 2) := by
        intro v hvB
        have h2 : 2 ≤ dv v := hcov v hvB
        have hq' : dv v ≤ q := by have := List.countP_le_length (p := fun r => has r v) (l := List.finRange q); rwa [List.length_finRange] at this
        have hch := choose_two_mul_two (dv v)
        have h1 : dv v * (dv v - 1) ≤ (dv v - 2) * (2 * q - 2) + 2 := by
          let t := dv v - 2
          have hdve : dv v = t + 2 := by omega
          rw [hdve, show t + 2 - 1 = t + 1 by omega, show t + 2 - 2 = t by omega]
          have ht : t + 3 ≤ 2 * q - 2 := by omega
          have hm := Nat.mul_le_mul_left t ht
          have hexp : (t + 2) * (t + 1) = t * (t + 3) + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
          omega
        have h2q : (dv v - 2) * (2 * q - 2) = 2 * ((q - 1) * (dv v - 2)) := by rw [show 2 * q - 2 = (q - 1) * 2 by omega, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_comm (dv v - 2)]
        omega
      have hle := sumNat_le (fun v => if inB v then choose (dv v) 2 else 0) (fun v => if inB v then 1 + (q - 1) * (dv v - 2) else 0) (List.finRange n)
        (fun v _ => by cases hB : inB v; exact Nat.zero_le 0; exact hpt v hB)
      have hsp : sumNat (fun v => if inB v then 1 + (q - 1) * (dv v - 2) else 0) (List.finRange n) =
          h + (q - 1) * sumNat (fun v => if inB v then dv v - 2 else 0) (List.finRange n) := by
        rw [sumNat_congr _ (fun v => (if inB v then 1 else 0) + (q - 1) * (if inB v then dv v - 2 else 0)) _
          (fun v _ => by cases inB v <;> simp), sumNat_add, ← countP_eq_sumNat, sumNat_mul_left]
      have h2s : sumNat (fun v => if inB v then dv v - 2 else 0) (List.finRange n) + 2 * h =
          sumNat (fun v => if inB v then dv v else 0) (List.finRange n) := by
        rw [show 2 * h = sumNat (fun v => if inB v then 2 else 0) (List.finRange n) by
          dsimp only [h]; rw [countP_eq_sumNat, ← sumNat_mul_left]; apply sumNat_congr; intro v _; cases inB v <;> simp,
          ← sumNat_add]
        apply sumNat_congr; intro v _; cases hB : inB v
        · simp
        · have := hcov v hB; dsimp only [dv]; simp; omega
      have hsub_eq : sumNat (fun v => if inB v then dv v - 2 else 0) (List.finRange n) = sumNat (fun v => if inB v then dv v else 0) (List.finRange n) - 2 * h := by omega
      rw [hsp, hsub_eq] at hle; exact hle
    have h2hs : 2 * h + d ≤ s := by
      have hge : 2 * h ≤ sumNat (fun v => if inB v then dv v else 0) (List.finRange n) := by
        rw [show 2 * h = sumNat (fun v => if inB v then 2 else 0) (List.finRange n) by
          dsimp only [h]; rw [countP_eq_sumNat, ← sumNat_mul_left]; apply sumNat_congr; intro v _; cases inB v <;> simp]
        apply sumNat_le; intro v _; cases hB : inB v; exact Nat.zero_le 0; exact hcov v hB
      omega
    have hsub_le : (q - 1) * (sumNat (fun v => if inB v then dv v else 0) (List.finRange n) - 2 * h) ≤
        (q - 1) * (s - 2 * h - d) := Nat.mul_le_mul_left (q - 1) (by omega)
    have hcomb : q * (q - 1) ≤ h + (s - 2 * h) * (q - 1) := by
      have ha : l * (q - 1) + d * (q - 1) = q * (q - 1) := by rw [← Nat.add_mul, Nat.add_comm, hdl]
      have hb : (s - 2 * h - d) * (q - 1) + d * (q - 1) = (s - 2 * h) * (q - 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm (q - 1)] at hsub_le hhi_ch; rw [Nat.mul_comm (q - 1)] at hsub_le; omega
    have hdiv_ge : q ≤ h / (q - 1) + (s - 2 * h) := by
      have h1 : (h / (q - 1) + (s - 2 * h)) * (q - 1) = (h / (q - 1)) * (q - 1) + (s - 2 * h) * (q - 1) := Nat.add_mul _ _ _
      have h2 := Nat.div_add_mod h (q - 1)
      have h3 := Nat.mod_lt h (by omega : 0 < q - 1)
      by_cases hgt : h / (q - 1) + (s - 2 * h) < q
      · exfalso
        have hle' : (h / (q - 1) + (s - 2 * h) + 1) * (q - 1) ≤ q * (q - 1) := Nat.mul_le_mul_right (q - 1) hgt
        rw [Nat.add_mul, Nat.one_mul, h1, Nat.mul_comm (h / (q - 1))] at hle'; omega
      · omega
    omega
  change sStrictFormula q h ≤ s; unfold sStrictFormula
  by_cases h1 : h = 1
  · simp only [h1, ite_true]
    have hl1 : l ≤ 1 := by
      by_cases h2 : 2 ≤ l
      · exfalso
        obtain ⟨ra, rb, _, _, hne, ha, hb⟩ := exists_two_of_countP_ge_two _ _ (List.nodup_finRange q) h2
        have hsh := hlive_live ra rb hne (by simpa using ha) (by simpa using hb)
        have hle := countP_le_of_imp (fun v => has ra v && has rb v) inB (List.finRange n)
          (fun v _ hv => by
            obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp hv).1
            exact (decide_eq_true_iff.mp hpv) ▸ (hL_spec ra).2.2.1 p hp)
        omega
      · omega
    have hsum_d : sumNat (fun r => 1 + if isDead r then 1 else 0) (List.finRange q) ≤ s := by
      apply sumNat_le; intro r _; cases hd : isDead r
      · simp; exact leafCount_pos (E r)
      · simp; exact hdead_ge2 r hd
    rw [sumNat_add, sumNat_const, Nat.one_mul, List.length_finRange, ← countP_eq_sumNat] at hsum_d
    omega
  · simp only [h1, ite_false]
    have h2q : 2 * q ≤ s := by
      by_cases hl0 : l = 0
      · have hle := sumNat_le (fun _ => 2) (fun r => leafCount (E r)) (List.finRange q)
          (fun r _ => hdead_ge2 r (by have := (countP_eq_zero_iff _ _).mp hl0 r (List.mem_finRange r); simpa using this))
        rw [sumNat_const, List.length_finRange] at hle; exact hle
      · by_cases hl2 : 2 ≤ l
        · have hle := sumNat_le (fun _ => 2) (fun r => leafCount (E r)) (List.finRange q) (fun r _ => by
            cases hd : isDead r with
            | true => exact hdead_ge2 r hd
            | false =>
                obtain ⟨ra, rb, _, _, hne, ha, hb⟩ := exists_two_of_countP_ge_two _ _ (List.nodup_finRange q) hl2
                have hother : ∃ r' : Fin q, r' ≠ r ∧ isDead r' = false := by
                  by_cases e : ra = r
                  · exact ⟨rb, e ▸ hne.symm, by simpa using hb⟩
                  · exact ⟨ra, e, by simpa using ha⟩
                obtain ⟨r', hne', hd'⟩ := hother
                have hsh := hlive_live r r' hne'.symm hd hd'
                have := countP_le_of_imp (fun v => has r v && has r' v) (has r) (List.finRange n)
                  (fun v _ hv => (Bool.and_eq_true _ _ |>.mp hv).1)
                have := hdead_extra r; simp [hd] at this; omega)
          rw [sumNat_const, List.length_finRange] at hle; exact hle
        · obtain ⟨r0, _, hr0⟩ := (countP_pos_iff_exists _ _).mp (by omega : 0 < l)
          have hr0d : isDead r0 = false := by simpa using hr0
          by_cases hc0 : 2 ≤ leafCount (E r0)
          · have hle := sumNat_le (fun _ => 2) (fun r => leafCount (E r)) (List.finRange q) (fun r _ => by
              cases hd : isDead r with
              | true => exact hdead_ge2 r hd
              | false =>
                  have he : r = r0 := by
                    by_cases hne : r = r0
                    · exact hne
                    · exfalso
                      have hg := countP_le_of_imp (fun a => decide (a = r) || decide (a = r0)) (fun a => !isDead a) (List.finRange q)
                        (fun a _ ha => by rcases Bool.or_eq_true _ _ |>.mp ha with e | e <;> rw [decide_eq_true_iff.mp e]; simp [hd]; simp [hr0d])
                      have hor := countP_or_add_and (fun a : Fin q => decide (a = r)) (fun a => decide (a = r0)) (List.finRange q)
                      have hand : (List.finRange q).countP (fun a => decide (a = r) && decide (a = r0)) = 0 := by
                        rw [countP_eq_zero_iff]; intro a _; by_cases e : a = r <;> simp [e, hne]
                      rw [countP_eq_beq r _ (List.nodup_finRange q), countP_eq_beq r0 _ (List.nodup_finRange q),
                          if_pos (List.mem_finRange r), if_pos (List.mem_finRange r0)] at hor
                      omega
                  subst he; exact hc0)
            rw [sumNat_const, List.length_finRange] at hle; exact hle
          · cases hlr0 : L r0 with
            | nil => have := (hL_spec r0).2.1; rw [hlr0] at this; cases this
            | cons p0 ps => cases ps with
              | cons _ _ => have := (hL_spec r0).1; rw [hlr0] at this; simp at this; omega
              | nil =>
                  have hge2h : 2 ≤ h := by omega
                  obtain ⟨va, vb, _, _, hvne, hva, hvb⟩ := exists_two_of_countP_ge_two inB _ (List.nodup_finRange n) hge2h
                  have hv1_ex : ∃ v1 : Fin n, inB v1 = true ∧ v1 ≠ p0.1 := by
                    by_cases e : va = p0.1
                    · exact ⟨vb, hvb, e ▸ hvne.symm⟩
                    · exact ⟨va, hva, e⟩
                  obtain ⟨v1, hv1B, hv1ne⟩ := hv1_ex
                  have hr0_no_v1 : has r0 v1 = false := by simp [has, hlr0, hv1ne.symm]
                  obtain ⟨r1, r2, _, _, hrne, hr1v, hr2v⟩ := exists_two_of_countP_ge_two (fun r => has r v1) _ (List.nodup_finRange q) (hcov v1 hv1B)
                  have hr1ne0 : r1 ≠ r0 := fun e => by rw [e, hr0_no_v1] at hr1v; cases hr1v
                  have hr2ne0 : r2 ≠ r0 := fun e => by rw [e, hr0_no_v1] at hr2v; cases hr2v
                  have hdead_ne0 : ∀ r : Fin q, r ≠ r0 → isDead r = true := by
                    intro r hne; cases hd : isDead r with
                    | true => rfl
                    | false =>
                        exfalso
                        have hg := countP_le_of_imp (fun a => decide (a = r) || decide (a = r0)) (fun a => !isDead a) (List.finRange q)
                          (fun a _ ha => by rcases Bool.or_eq_true _ _ |>.mp ha with e | e <;> rw [decide_eq_true_iff.mp e]; simp [hd]; simp [hr0d])
                        have hor := countP_or_add_and (fun a : Fin q => decide (a = r)) (fun a => decide (a = r0)) (List.finRange q)
                        have hand : (List.finRange q).countP (fun a => decide (a = r) && decide (a = r0)) = 0 := by
                          rw [countP_eq_zero_iff]; intro a _; by_cases e : a = r <;> simp [e, hne]
                        rw [countP_eq_beq r _ (List.nodup_finRange q), countP_eq_beq r0 _ (List.nodup_finRange q),
                            if_pos (List.mem_finRange r), if_pos (List.mem_finRange r0)] at hor
                        omega
                  have hge3 : ∀ r : Fin q, r = r1 ∨ r = r2 → 3 ≤ leafCount (E r) := by
                    intro r hr
                    have hne0 : r ≠ r0 := by rcases hr with rfl | rfl; exact hr1ne0; exact hr2ne0
                    have hv1r : has r v1 = true := by rcases hr with rfl | rfl; exact hr1v; exact hr2v
                    obtain ⟨w, _, hw⟩ := (countP_pos_iff_exists _ _).mp (hlive_dead r0 r hne0.symm hr0d)
                    simp only [Bool.and_eq_true] at hw
                    have hwp0 : w = p0.1 := by simp [has, hlr0] at hw; exact hw.1.symm
                    have hp0r : has r p0.1 = true := hwp0 ▸ hw.2
                    have h2v : 2 ≤ (List.finRange n).countP (has r) := by
                      have hg := countP_le_of_imp (fun a => decide (a = p0.1) || decide (a = v1)) (has r) (List.finRange n)
                        (fun a _ ha => by rcases Bool.or_eq_true _ _ |>.mp ha with e | e <;> rw [decide_eq_true_iff.mp e]; exact hp0r; exact hv1r)
                      have hor := countP_or_add_and (fun a : Fin n => decide (a = p0.1)) (fun a => decide (a = v1)) (List.finRange n)
                      have hand : (List.finRange n).countP (fun a => decide (a = p0.1) && decide (a = v1)) = 0 := by
                        rw [countP_eq_zero_iff]; intro a _; by_cases e : a = p0.1 <;> simp [e, hv1ne.symm]
                      rw [countP_eq_beq p0.1 _ (List.nodup_finRange n), countP_eq_beq v1 _ (List.nodup_finRange n),
                          if_pos (List.mem_finRange p0.1), if_pos (List.mem_finRange v1)] at hor
                      omega
                    have := hdead_extra r; simp [hdead_ne0 r hne0] at this; omega
                  have hle := sumNat_le (fun r => if r = r0 then 1 else if r = r1 then 3 else if r = r2 then 3 else 2)
                    (fun r => leafCount (E r)) (List.finRange q) (fun r _ => by
                      by_cases e0 : r = r0
                      · subst e0; simp; exact leafCount_pos _
                      · by_cases e1 : r = r1
                        · subst e1; simp [e0]; exact hge3 _ (Or.inl rfl)
                        · by_cases e2 : r = r2
                          · subst e2; simp [e0, e1]; exact hge3 _ (Or.inr rfl)
                          · simp [e0, e1, e2]; exact hdead_ge2 r (hdead_ne0 r e0))
                  have hsum_ref : sumNat (fun r => (if r = r0 then 1 else if r = r1 then 3 else if r = r2 then 3 else 2) + (if r = r0 then 1 else 0)) (List.finRange q) =
                      2 * q + 2 := by
                    rw [sumNat_congr _ (fun r => 2 + (if r = r1 then 1 else 0) + (if r = r2 then 1 else 0)) _ (fun r _ => by
                          by_cases e0 : r = r0
                          · subst e0; simp [hr1ne0.symm, hr2ne0.symm]
                          · by_cases e1 : r = r1
                            · subst e1; simp [e0, hrne]
                            · by_cases e2 : r = r2
                              · subst e2; simp [e0, e1]
                              · simp [e0, e1, e2]),
                        sumNat_add, sumNat_add, sumNat_const, List.length_finRange,
                        sumNat_ite_eq r1 1 _ (List.nodup_finRange q), sumNat_ite_eq r2 1 _ (List.nodup_finRange q),
                        if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)]
                  rw [sumNat_add, sumNat_ite_eq r0 1 _ (List.nodup_finRange q), if_pos (List.mem_finRange r0)] at hsum_ref
                  omega
    omega

private theorem appendOneVar_strict {n q : Nat} (inB inB' : Fin n → Bool) (v0 : Fin n)
    (r1 r2 : Fin q) (hne : r1 ≠ r2) (E : Fin q → CloneTerm n) (hE : AdmissibleE inB q E)
    (hsub : ∀ v, inB v = true → inB' v = true) (hv0 : inB' v0 = true)
    (hcov : ∀ v, inB' v = true → inB v = true ∨ v = v0) :
    AdmissibleE inB' q (appendOneVar E v0 r1 r2) ∧
    sumNat (fun r => leafCount (appendOneVar E v0 r1 r2 r)) (List.finRange q) =
      sumNat (fun r => leafCount (E r)) (List.finRange q) + 2 := by
  have hbconj_mono : ∀ t, BConj inB t → BConj inB' t := by
    intro t ht; induction ht with
    | lit v f hv => exact .lit v f (hsub v hv)
    | meet _ _ i1 i2 => exact .meet i1 i2
  have hkeep_bot : ∀ (k : Nat) (x : Word k n) r, evalTerm (embed x) (E r) = .bot →
      evalTerm (embed x) (appendOneVar E v0 r1 r2 r) = .bot := fun k x r hr => by
    unfold appendOneVar; cases decide (r = r1) || decide (r = r2)
    · exact hr
    · simp [evalTerm, hr, Mk.meet_bot_left]
  refine ⟨⟨⟨hE.1.1, ?_, ?_⟩, fun r => by
      unfold appendOneVar; cases decide (r = r1) || decide (r = r2)
      · exact hbconj_mono _ (hE.2 r)
      · exact .meet (hbconj_mono _ (hE.2 r)) (.lit v0 false hv0)⟩,
    (appendOneVar_weak inB inB' v0 r1 r2 hne E (admissibleE_to_weak hE) hsub hv0 hcov).2⟩
  · exact (appendOneVar_weak inB inB' v0 r1 r2 hne E (admissibleE_to_weak hE) hsub hv0 hcov).1.2.1.1
  · intro k x ⟨v, hvB', hxv⟩
    rcases all_true_or_false (fun w => !inB w || (x w).isNone) (List.finRange n) with hold | ⟨w, _, hw⟩
    · have hB0 : ∀ u, inB u = true → x u = none := fun u hu => by
        have := hold u (List.mem_finRange u); simp only [hu, Bool.not_true, Bool.false_or] at this
        exact Option.isNone_iff_eq_none.mp this
      have hveq : v = v0 := by rcases hcov v hvB' with h | h; exact absurd (hB0 v h) hxv; exact h
      subst hveq
      right; refine ⟨fun r => ?_, ?_⟩
      · have hEr := hE.1.2.1 k x hB0 r
        unfold appendOneVar; cases hfl : (decide (r = r1) || decide (r = r2))
        · simp only [Bool.false_eq_true, ite_false]; exact Or.inl hEr
        · right; simp only [ite_true, evalTerm, hEr, litTerm, Bool.false_eq_true, ite_false, embed]
          cases hxv' : x v with
          | none => exact absurd hxv' hxv
          | some ob => exact Mk.meet_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => by cases h)
      · have h1 := countP_le_of_imp (fun r => decide (r = r1) || decide (r = r2))
          (fun r => decide (evalTerm (embed x) (appendOneVar E v r1 r2 r) = .bot)) (List.finRange q)
          (fun r _ hr => by
            have hEr := hE.1.2.1 k x hB0 r
            have hfl : (decide (r = r1) || decide (r = r2)) = true := by rcases Bool.or_eq_true _ _ |>.mp hr with e | e <;> rw [decide_eq_true_iff.mp e] <;> simp
            simp only [appendOneVar, hfl, ite_true, evalTerm, hEr, litTerm, Bool.false_eq_true, ite_false, embed, decide_eq_true_eq]
            cases hxv' : x v with
            | none => exact absurd hxv' hxv
            | some ob => exact Mk.meet_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => by cases h))
        have hor := countP_or_add_and (fun r : Fin q => decide (r = r1)) (fun r => decide (r = r2)) (List.finRange q)
        have hand : (List.finRange q).countP (fun r => decide (r = r1) && decide (r = r2)) = 0 := by
          rw [countP_eq_zero_iff]; intro r _; by_cases e : r = r1 <;> simp [e, hne]
        rw [countP_eq_beq r1 _ (List.nodup_finRange q), countP_eq_beq r2 _ (List.nodup_finRange q),
            if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)] at hor
        omega
    · have hBw : ∃ u, inB u = true ∧ x u ≠ none := by
        cases h : inB w <;> simp only [h, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or] at hw
        · cases hw
        · exact ⟨w, h, fun hn => by simp [hn] at hw⟩
      rcases hE.1.2.2 k x hBw with ⟨r, hnf, hall⟩ | ⟨hnb, hcnt⟩
      · cases hrv : evalTerm (embed x) (appendOneVar E v0 r1 r2 r) with
        | bot =>
            right
            have hall_b : ∀ s : Fin q, evalTerm (embed x) (appendOneVar E v0 r1 r2 s) = .bot := fun s => by
              by_cases e : s = r; exact e ▸ hrv; exact hkeep_bot k x s (hall s e)
            refine ⟨fun s => Or.inr (hall_b s), ?_⟩
            rw [List.countP_eq_length.mpr (fun s _ => decide_eq_true (hall_b s)), List.length_finRange]
            exact Nat.le_trans (by omega) hE.1.1
        | atom o s =>
            exact Or.inl ⟨r, by rw [hrv]; trivial, fun s hs => hkeep_bot k x s (hall s hs)⟩
        | neut | top =>
            exfalso; unfold appendOneVar at hrv; cases hfl : (decide (r = r1) || decide (r = r2)) <;> rw [hfl] at hrv
            · simp only [Bool.false_eq_true, ite_false] at hrv; rw [hrv] at hnf; cases hnf
            · simp only [ite_true, evalTerm, litTerm, Bool.false_eq_true, ite_false, embed] at hrv
              cases hEr : evalTerm (embed x) (E r) with
              | bot | top | neut => rw [hEr] at hnf; cases hnf
              | atom o s =>
                  rw [hEr] at hrv
                  cases hxv0 : x v0 with
                  | none => rw [hxv0, embedAtom, Mk.meet_ne_atoms (.atom o s) .neut trivial trivial (fun h => by cases h)] at hrv; cases hrv
                  | some ob =>
                      rw [hxv0, embedAtom] at hrv
                      by_cases he : Mk.atom o s = .atom ob.1 ob.2
                      · rw [he, Mk.meet_self] at hrv; cases hrv
                      · rw [Mk.meet_ne_atoms (.atom o s) (.atom ob.1 ob.2) trivial trivial he] at hrv; cases hrv
      · right; refine ⟨fun r => ?_, Nat.le_trans hcnt (countP_le_of_imp _ _ _ (fun r _ hr =>
            decide_eq_true (hkeep_bot k x r (decide_eq_true_iff.mp hr))))⟩
        rcases hnb r with hn | hb
        · unfold appendOneVar; cases hfl : (decide (r = r1) || decide (r = r2))
          · simp only [Bool.false_eq_true, ite_false]; exact Or.inl hn
          · simp only [ite_true, evalTerm, hn, litTerm, Bool.false_eq_true, ite_false, embed]
            cases hxv0 : x v0 with
            | none => exact Or.inl (Mk.meet_self _)
            | some ob => exact Or.inr (Mk.meet_ne_atoms .neut (.atom ob.1 ob.2) trivial trivial (fun h => by cases h))
        · exact Or.inr (hkeep_bot k x r hb)

private theorem strictAdm_of_prefix {k n q m s0 : Nat} (g : Cell k n) (hq : 3 ≤ q) (hm : m ≤ g.hLen)
    (hpref : ∀ (vs : List (Fin n)) (hlen : vs.length = m),
      ∃ E : Fin q → CloneTerm n, AdmissibleE (fun v => memDecList v vs) q E ∧
        sumNat (fun r => leafCount (E r)) (List.finRange q) = s0) :
    ∃ E : Fin q → CloneTerm n, AdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = s0 + 2 * (g.hLen - m) := by
  have happ : ∀ (base extra : List (Fin n)) (E : Fin q → CloneTerm n),
      AdmissibleE (fun v => memDecList v base) q E →
      ∃ E' : Fin q → CloneTerm n, AdmissibleE (fun v => memDecList v (extra ++ base)) q E' ∧
        sumNat (fun r => leafCount (E' r)) (List.finRange q) =
          sumNat (fun r => leafCount (E r)) (List.finRange q) + 2 * extra.length := by
    intro base extra; induction extra with
    | nil => intro E hE; exact ⟨E, hE, by simp⟩
    | cons v vs ih =>
        intro E hE; obtain ⟨E1, hE1, hl1⟩ := ih E hE
        let r1 : Fin q := ⟨0, by omega⟩; let r2 : Fin q := ⟨1, by omega⟩
        have ⟨hE2, hl2⟩ := appendOneVar_strict (fun w => memDecList w (vs ++ base))
          (fun w => memDecList w ((v :: vs) ++ base)) v r1 r2
          (fun h => by have := congrArg Fin.val h; dsimp [r1, r2] at this; omega) E1 hE1
          (fun w hw => (memDecList_eq_true w _).mpr (List.Mem.tail _ ((memDecList_eq_true w _).mp hw)))
          ((memDecList_eq_true v _).mpr (List.Mem.head _))
          (fun w hw => by cases (memDecList_eq_true w _).mp hw with
            | head => exact Or.inr rfl | tail _ hm' => exact Or.inl ((memDecList_eq_true w _).mpr hm'))
        exact ⟨appendOneVar E1 v r1 r2, hE2, by simp only [List.length_cons]; omega⟩
  obtain ⟨E, hE, hl⟩ := hpref (g.neutralList.take m) (by rw [List.length_take]; unfold Cell.hLen at hm; omega)
  obtain ⟨E', hE', hl'⟩ := happ (g.neutralList.take m) (g.neutralList.drop m) E hE
  have hpred : (fun v => memDecList v (g.neutralList.drop m ++ g.neutralList.take m)) = g.inB := by
    funext v; rw [list_take_drop_mem g.neutralList m v]
    cases hb : g.inB v with
    | true => exact (memDecList_eq_true v _).mpr ((mem_inB_of_neutralList g v).mpr hb)
    | false => exact (memDecList_eq_false v _).mpr (fun hm' => by rw [(mem_inB_of_neutralList g v).mp hm'] at hb; cases hb)
  rw [hpred] at hE'
  exact ⟨E', hE', by rw [hl', hl, List.length_drop]; rfl⟩

/-- **Theorem F (Attainment)** & **Combined Exact Formula**: for every cell `g`, `q ≥ 3, h ≥ 1`,
    `sStrictFormula q h` is the exact minimum total length of an `AdmissibleE` family. -/
theorem theorem_F_sStrict_exact {k n q : Nat} (g : Cell k n) (hq : 3 ≤ q) (hh : 1 ≤ g.hLen) :
    (∀ E : Fin q → CloneTerm n, AdmissibleE g.inB q E →
      sStrictFormula q g.hLen ≤ sumNat (fun r => leafCount (E r)) (List.finRange q)) ∧
    (∃ E : Fin q → CloneTerm n, AdmissibleE g.inB q E ∧
      sumNat (fun r => leafCount (E r)) (List.finRange q) = sStrictFormula q g.hLen) := by
  have hh_eq : (List.finRange n).countP g.inB = g.hLen := by
    unfold Cell.hLen Cell.neutralList; rw [length_filter_eq_countP]
  refine ⟨fun E hE => hh_eq ▸ sStrict_lower g.inB hq (hh_eq.symm ▸ hh) E hE, ?_⟩
  have hmk_strict : ∀ (vs : List (Fin n)) (l : Nat) (hl : l ≤ q)
      (rows : Fin q → List (Fin n × Bool)) (v0 : Fin n),
      (∀ r, 1 ≤ (rows r).length) →
      (∀ r, ∀ p ∈ rows r, memDecList p.1 vs = true) →
      (∀ r : Fin q, l ≤ r.val → ∃ w, (w, false) ∈ rows r ∧ (w, true) ∈ rows r) →
      (∀ r1 r2 : Fin q, r1 ≠ r2 → r1.val < l → r2.val < l →
        ∃ u w, (u, false) ∈ rows r1 ∧ (u, false) ∈ rows r2 ∧
          (((w, false) ∈ rows r1 ∧ (w, true) ∈ rows r2) ∨ ((w, true) ∈ rows r1 ∧ (w, false) ∈ rows r2))) →
      (∀ r1 r2 : Fin q, r1.val < l → l ≤ r2.val → ∃ w f, (w, f) ∈ rows r1 ∧ (w, f) ∈ rows r2) →
      (∀ w ∈ vs, ∃ r1 r2 : Fin q, r1 ≠ r2 ∧
        (∃ f1, (w, f1) ∈ rows r1) ∧ (∃ f2, (w, f2) ∈ rows r2)) →
      ∃ E : Fin q → CloneTerm n, AdmissibleE (fun w => memDecList w vs) q E ∧
        sumNat (fun r => leafCount (E r)) (List.finRange q) = sumNat (fun r => (rows r).length) (List.finRange q) := by
    intro vs l hl rows v0 hne hinB hdead hll hld hcov
    let E (r : Fin q) : CloneTerm n := match rows r with
      | [] => litTerm v0 false | hd :: tl => lconj tl (litTerm hd.1 hd.2)
    have hE_eq : ∀ r, leafCount (E r) = (rows r).length ∧ BConj (fun w => memDecList w vs) (E r) ∧
        ∀ (k' : Nat) (x : Word k' n), evalTerm (embed x) (E r) = eCoreVal x (rows r) := by
      intro r; dsimp only [E]
      cases hrr : rows r with
      | nil => exfalso; have := hne r; rw [hrr] at this; cases this
      | cons hd tl =>
          refine ⟨by simp [lconj_leafCount, leafCount_litTerm]; omega,
            lconj_bconj _ tl _ (.lit _ _ (hinB r hd (hrr ▸ List.Mem.head _)))
              (fun p hp => hinB r p (hrr ▸ List.Mem.tail _ hp)), fun k' x => ?_⟩
          have hhd : Mk.isCarrierAtom (evalTerm (embed x) (litTerm hd.1 hd.2)) := by
            rw [evalTerm_litTerm, embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
          obtain ⟨h1, h2⟩ := lconj_spec x tl (litTerm hd.1 hd.2) (Or.inl hhd)
          rcases eCoreVal_ne_top x (hd :: tl) (by simp) with ha | hb
          · rw [h2 _ ha]
            have hall := (eCoreVal_eq_atom_iff x _ ha (hd :: tl) (by simp)).mp rfl
            exact ⟨by rw [evalTerm_litTerm]; exact hall hd (List.Mem.head _),
              fun p hp => hall p (List.Mem.tail _ hp)⟩
          · rcases h1 with ha | hb'
            · exfalso; have hall := (h2 _ ha).mp rfl
              rw [evalTerm_litTerm] at hall
              have := (eCoreVal_eq_atom_iff x _ ha (hd :: tl) (by simp)).mpr (fun p hp => by
                cases hp with | head => exact hall.1 | tail _ hm => exact hall.2 p hm)
              rw [hb] at this; rw [← this] at ha; cases ha
            · exact hb'.trans hb.symm
    refine ⟨E, ⟨⟨hq, fun k' x hB r => ?_, fun k' x ⟨w, hwB, hxw⟩ => ?_⟩, fun r => (hE_eq r).2.1⟩,
      sumNat_congr _ _ _ (fun r _ => (hE_eq r).1)⟩
    · rw [(hE_eq r).2.2 k' x, eCoreVal_eq_atom_iff x .neut trivial (rows r) (hne r)]
      intro p hp; simp [embed, hB p.1 (hinB r p hp), embedAtom, Mk.invPBool_neut]
    · rcases all_true_or_false (fun r : Fin q => !(evalTerm (embed x) (E r)).isNonFixedBool) (List.finRange q) with hno | ⟨r, _, hrf⟩
      · right; refine ⟨fun r => ?_, ?_⟩
        · have hn : ¬ Mk.isNonFixed (evalTerm (embed x) (E r)) := fun h => by
            have := hno r (List.mem_finRange r); rw [(Mk.isNonFixed_iff_bool _).mp h] at this; cases this
          rw [(hE_eq r).2.2 k' x] at hn ⊢
          rcases eCoreVal_ne_top x (rows r) (hne r) with ha | hb
          · cases hc : eCoreVal x (rows r) with
            | bot | top => rw [hc] at ha; cases ha
            | neut => exact Or.inl rfl
            | atom _ _ => exact absurd (by rw [hc]; trivial) hn
          · exact Or.inr hb
        · obtain ⟨r1, r2, hne', ⟨f1, hm1⟩, ⟨f2, hm2⟩⟩ := hcov w ((memDecList_eq_true w vs).mp hwB)
          have hbot_of : ∀ r f, (w, f) ∈ rows r → evalTerm (embed x) (E r) = .bot := by
            intro r f hm; rw [(hE_eq r).2.2 k' x]
            have hn : ¬ Mk.isNonFixed (eCoreVal x (rows r)) := fun h => by
              have := hno r (List.mem_finRange r); rw [← (hE_eq r).2.2 k' x] at h
              rw [(Mk.isNonFixed_iff_bool _).mp h] at this; cases this
            rcases eCoreVal_ne_top x (rows r) (hne r) with ha | hb
            · exfalso; cases hc : eCoreVal x (rows r) with
              | bot | top => rw [hc] at ha; cases ha
              | atom _ _ => exact hn (by rw [hc]; trivial)
              | neut =>
                  have e := (eCoreVal_eq_atom_iff x .neut trivial (rows r) (hne r)).mp hc (w, f) hm
                  cases hxw' : x w with
                  | none => exact hxw hxw'
                  | some ob => simp [embed, hxw', embedAtom, Mk.invPBool_atom] at e
            · exact hb
          have h1 := countP_le_of_imp (fun r => decide (r = r1) || decide (r = r2))
            (fun r => decide (evalTerm (embed x) (E r) = .bot)) (List.finRange q)
            (fun r _ hr => by rcases Bool.or_eq_true _ _ |>.mp hr with e | e <;> rw [decide_eq_true_iff.mp e]; simp [hbot_of r1 f1 hm1]; simp [hbot_of r2 f2 hm2])
          have hor := countP_or_add_and (fun r : Fin q => decide (r = r1)) (fun r => decide (r = r2)) (List.finRange q)
          have hand : (List.finRange q).countP (fun r => decide (r = r1) && decide (r = r2)) = 0 := by
            rw [countP_eq_zero_iff]; intro r _; by_cases e : r = r1 <;> simp [e, hne']
          rw [countP_eq_beq r1 _ (List.nodup_finRange q), countP_eq_beq r2 _ (List.nodup_finRange q),
              if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)] at hor
          omega
      · have hnf : Mk.isNonFixed (evalTerm (embed x) (E r)) := (Mk.isNonFixed_iff_bool _).mpr (by simpa using hrf)
        have har := Mk.isCarrierAtom_of_nonFixed hnf
        have hall_r := (eCoreVal_eq_atom_iff x _ har (rows r) (hne r)).mp ((hE_eq r).2.2 k' x).symm
        have hr_live : r.val < l := by
          by_cases hge : l ≤ r.val
          · exfalso; obtain ⟨u, huF, huT⟩ := hdead r hge
            have eF := hall_r (u, false) huF; have eT := hall_r (u, true) huT
            simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at eF eT
            rw [eF] at eT
            have := atom_eq_invP_imp_neut har eT; rw [this] at hnf; cases hnf
          · omega
        left; refine ⟨r, hnf, fun s hs => ?_⟩
        rw [(hE_eq s).2.2 k' x]
        rcases eCoreVal_ne_top x (rows s) (hne s) with has_ | hbs
        · exfalso; have hall_s := (eCoreVal_eq_atom_iff x _ has_ (rows s) (hne s)).mp rfl
          by_cases hsl : s.val < l
          · obtain ⟨u, u2, hur, hus, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := hll r s hs.symm hr_live hsl
            · have eu : evalTerm (embed x) (E r) = eCoreVal x (rows s) := (hall_r _ hur).symm.trans (hall_s _ hus)
              have e1 := hall_r _ h1; have e2 := hall_s _ h2
              simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at e1 e2
              rw [e1, eu] at e2; have := atom_eq_invP_imp_neut has_ e2; rw [eu, this] at hnf; cases hnf
            · have eu : evalTerm (embed x) (E r) = eCoreVal x (rows s) := (hall_r _ hur).symm.trans (hall_s _ hus)
              have e1 := hall_r _ h1; have e2 := hall_s _ h2
              simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at e1 e2
              rw [e2, ← eu] at e1; have := atom_eq_invP_imp_neut har e1; rw [this] at hnf; cases hnf
          · obtain ⟨u, huF, huT⟩ := hdead s (by omega)
            have eF := hall_s (u, false) huF; have eT := hall_s (u, true) huT
            simp only [Mk.invPBool, Bool.false_eq_true, ite_false, ite_true] at eF eT
            rw [eF] at eT; have hsn := atom_eq_invP_imp_neut has_ eT
            obtain ⟨u2, f2, hr2, hs2⟩ := hld r s hr_live (by omega)
            have e1 := hall_r _ hr2; have e2 := hall_s _ hs2
            rw [e1, hsn] at e2; rw [e2] at hnf; cases hnf
        · exact hbs
  unfold sStrictFormula
  by_cases h1 : g.hLen = 1
  · simp only [h1, ite_true]
    have hres := strictAdm_of_prefix (s0 := 2 * q - 1) g hq (by omega) (fun vs hlen => by
      let v0 : Fin n := vs[0]'(by omega)
      have hv0m : memDecList v0 vs = true := (memDecList_eq_true _ _).mpr (List.getElem_mem _)
      let rows (r : Fin q) : List (Fin n × Bool) := if r.val = 0 then [(v0, false)] else [(v0, false), (v0, true)]
      obtain ⟨E, hE, hs⟩ := hmk_strict vs 1 (by omega) rows v0
        (fun r => by dsimp only [rows]; split <;> simp)
        (fun r p hp => by dsimp only [rows] at hp; split at hp <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;> (rcases hp with rfl | rfl <;> exact hv0m))
        (fun r hr => ⟨v0, by simp [rows, show r.val ≠ 0 by omega], by simp [rows, show r.val ≠ 0 by omega]⟩)
        (fun r1 r2 hne h1' h2' => by exfalso; exact hne (Fin.ext (by omega)))
        (fun r1 r2 h1' h2' => ⟨v0, false, by simp [rows, show r1.val = 0 by omega], by simp [rows, show r2.val ≠ 0 by omega]⟩)
        (fun w hw => by
          obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs hw; have hi := i.isLt
          have hi0 : i.val = 0 := by omega
          exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, (fun e => by have hv := congrArg Fin.val e; dsimp only at hv; omega),
            ⟨false, by simp [rows, v0, hi0]⟩, ⟨false, by simp [rows, v0, hi0]⟩⟩)
      refine ⟨E, hE, ?_⟩
      rw [hs, sumNat_congr _ (fun r : Fin q => 2 - if r = ⟨0, by omega⟩ then 1 else 0) _ (fun r _ => by
        by_cases e : r = ⟨0, by omega⟩
        · subst e; simp [rows]
        · simp [rows, e, show r.val ≠ 0 by intro h; exact e (Fin.ext h)])]
      have hsp : sumNat (fun r : Fin q => (2 - if r = ⟨0, by omega⟩ then 1 else 0) + (if r = ⟨0, by omega⟩ then 1 else 0)) (List.finRange q) = 2 * q := by
        rw [sumNat_congr _ (fun _ => 2) _ (fun r _ => by split <;> omega), sumNat_const, List.length_finRange, Nat.mul_comm]
      rw [sumNat_add, sumNat_ite_eq ⟨0, by omega⟩ 1 _ (List.nodup_finRange q), if_pos (List.mem_finRange _)] at hsp; omega)
    obtain ⟨E, hE, hl⟩ := hres; exact ⟨E, hE, by omega⟩
  · simp only [h1, ite_false]
    by_cases hbig : q - 1 ≤ g.hLen
    · let l := min q (g.hLen / (q - 1))
      have hl1 : 1 ≤ l := by
        have : 1 ≤ g.hLen / (q - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        dsimp only [l]; omega
      have hlq : l ≤ q := Nat.min_le_left _ _
      let m := l * (q - 1)
      have hmh : m ≤ g.hLen := (Nat.le_div_iff_mul_le (by omega)).mp (Nat.min_le_right _ _)
      have hres := strictAdm_of_prefix (s0 := 2 * m + (q - l)) g hq hmh (fun vs hlen => by
        let allAB := (List.finRange l).flatMap fun a : Fin l =>
          (List.finRange q).filterMap fun b : Fin q => if a.val ≠ b.val then some (a, b) else none
        have hab_len : allAB.length = m := by
          have hinner : ∀ a : Fin l, ((List.finRange q).filterMap fun b : Fin q => if a.val ≠ b.val then some (a, b) else none).length = q - 1 := by
            intro a
            have hgo : ∀ ls : List (Fin q), ls.Nodup → (∀ b ∈ ls, True) →
                (ls.filterMap fun b => if a.val ≠ b.val then some (a, b) else none).length =
                ls.countP (fun b => !decide (b = ⟨a.val, by omega⟩)) := by
              intro ls; induction ls with
              | nil => intro _ _; rfl
              | cons u us ih =>
                  intro hnd _; obtain ⟨_, hndu⟩ := List.nodup_cons.mp hnd
                  simp only [List.filterMap_cons, List.countP_cons]
                  by_cases e : a.val = u.val
                  · have hue : u = ⟨a.val, by omega⟩ := Fin.ext e.symm
                    rw [if_neg (fun h => h e), hue]; simp only [decide_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih hndu (fun _ _ => trivial)
                  · have hune : u ≠ ⟨a.val, by omega⟩ := fun h => e (congrArg Fin.val h).symm
                    rw [if_pos e]; simp only [hune, decide_false, Bool.not_false, ite_true, List.length_cons, ih hndu (fun _ _ => trivial)]
            rw [hgo _ (List.nodup_finRange q) (fun _ _ => trivial)]
            have ha := countP_add_not (fun b : Fin q => decide (b = ⟨a.val, by omega⟩)) (List.finRange q)
            rw [countP_eq_beq _ _ (List.nodup_finRange q), if_pos (List.mem_finRange _), List.length_finRange] at ha; omega
          have hfm : ∀ ls : List (Fin l), (ls.flatMap fun a => (List.finRange q).filterMap fun b => if a.val ≠ b.val then some (a, b) else none).length =
              ls.length * (q - 1) := by
            intro ls; induction ls with
            | nil => simp
            | cons a as ih => simp only [List.flatMap_cons, List.length_append, hinner a, ih, List.length_cons, Nat.succ_mul]; omega
          rw [hfm, List.length_finRange]
        have hmpos : 1 ≤ m := Nat.le_trans (by omega : 1 ≤ 1 * 2) (Nat.mul_le_mul hl1 (by omega))
        let v0 : Fin n := vs[0]'(by omega)
        let idxAB : Fin l → Fin q → Nat := fun a b =>
          a.val * (q - 1) + (if b.val < a.val then b.val else b.val - 1)
        have hidx_lt : ∀ (a : Fin l) (b : Fin q), a.val ≠ b.val → idxAB a b < m := by
          intro a b hne; dsimp only [idxAB, m]
          have ha := a.isLt; have hb := b.isLt
          have h1 : (a.val + 1) * (q - 1) ≤ l * (q - 1) := Nat.mul_le_mul_right (q - 1) ha
          rw [Nat.add_mul, Nat.one_mul] at h1
          by_cases hlt : b.val < a.val <;> simp only [hlt, ite_true, ite_false] <;> omega
        let baseRow (r : Fin q) : List (Fin n × Bool) :=
          (List.finRange l).flatMap fun a : Fin l =>
            (List.finRange q).flatMap fun b : Fin q =>
              if hne : a.val ≠ b.val then
                let w := vs[idxAB a b]'(by have := hidx_lt a b hne; omega)
                if a.val = r.val then [(w, false)]
                else if b.val = r.val then [(w, if b.val < l ∧ b.val < a.val then true else false)]
                else []
              else []
        let rows (r : Fin q) : List (Fin n × Bool) :=
          if hr : l ≤ r.val then
            (vs[idxAB ⟨0, hl1⟩ r]'(by have := hidx_lt ⟨0, hl1⟩ r (by omega); omega), true) :: baseRow r
          else baseRow r
        have hmem_base : ∀ (a : Fin l) (b : Fin q) (hne : a.val ≠ b.val),
            (vs[idxAB a b]'(by have := hidx_lt a b hne; omega), false) ∈ baseRow ⟨a.val, by omega⟩ ∧
            (vs[idxAB a b]'(by have := hidx_lt a b hne; omega), if b.val < l ∧ b.val < a.val then true else false) ∈ baseRow b := by
          intro a b hne; constructor
          · exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b, by simp [hne]⟩⟩
          · exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨b, List.mem_finRange b, by simp [hne]⟩⟩
        have hbase_sub : ∀ r p, p ∈ baseRow r → p ∈ rows r := by
          intro r p hp; dsimp only [rows]; split; exact List.Mem.tail _ hp; exact hp
        obtain ⟨E, hE, hs⟩ := hmk_strict vs l hlq rows v0
          (fun r => by
            by_cases hr : l ≤ r.val
            · simp [rows, hr]
            · let b' : Fin q := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
              have hm' := (hmem_base ⟨r.val, by omega⟩ b' (by dsimp [b']; split <;> simp_all <;> omega)).1
              have hmem := hbase_sub r _ hm'
              cases hrr : rows r with | nil => rw [hrr] at hmem; cases hmem | cons _ _ => simp)
          (fun r p hp => by
            dsimp only [rows] at hp
            have hb_in : ∀ p ∈ baseRow r, memDecList p.1 vs = true := fun p hp => by
              obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hp
              obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp ha
              by_cases hne : a.val ≠ b.val
              · simp only [hne, dite_true] at hb
                by_cases e1 : a.val = r.val
                · simp only [e1, ite_true] at hb; rw [dif_pos (show r.val ≠ b.val by omega), List.mem_singleton] at hb; subst hb; exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)
                · by_cases e2 : b.val = r.val
                  · simp only [e1, e2, ite_false, ite_true] at hb; rw [dif_pos (show a.val ≠ r.val by omega), List.mem_singleton] at hb; subst hb; exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)
                  · simp [e1, e2] at hb
              · simp [hne] at hb
            by_cases hr : l ≤ r.val
            · simp only [hr, dite_true] at hp; cases hp with
              | head => exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)
              | tail _ hm' => exact hb_in p hm'
            · simp only [hr, dite_false] at hp; exact hb_in p hp)
          (fun r hr => by
            have hne : (⟨0, hl1⟩ : Fin l).val ≠ r.val := by dsimp; omega
            have hmF := (hmem_base ⟨0, hl1⟩ r hne).2
            simp only [show ¬ (r.val < l ∧ r.val < 0) by omega, ite_false] at hmF
            exact ⟨_, hbase_sub r _ hmF, by simp [rows, hr]⟩)
          (fun r1 r2 hne h1' h2' => by
            by_cases hlt : r1.val < r2.val
            · have m1 := hmem_base ⟨r1.val, h1'⟩ r2 (by dsimp; omega)
              have m2 := hmem_base ⟨r2.val, h2'⟩ r1 (by dsimp; omega)
              simp only [show ¬ (r2.val < l ∧ r2.val < r1.val) by omega, ite_false] at m1
              simp only [show r1.val < l ∧ r1.val < r2.val from ⟨h1', hlt⟩, ite_true] at m2
              exact ⟨_, _, hbase_sub r1 _ m1.1, hbase_sub r2 _ m1.2, Or.inr ⟨hbase_sub r1 _ m2.2, hbase_sub r2 _ m2.1⟩⟩
            · have hlt' : r2.val < r1.val := by have : r1.val ≠ r2.val := fun e => hne (Fin.ext e); omega
              have m1 := hmem_base ⟨r2.val, h2'⟩ r1 (by dsimp; omega)
              have m2 := hmem_base ⟨r1.val, h1'⟩ r2 (by dsimp; omega)
              simp only [show ¬ (r1.val < l ∧ r1.val < r2.val) by omega, ite_false] at m1
              simp only [show r2.val < l ∧ r2.val < r1.val from ⟨h2', hlt'⟩, ite_true] at m2
              exact ⟨_, _, hbase_sub r1 _ m1.2, hbase_sub r2 _ m1.1, Or.inl ⟨hbase_sub r1 _ m2.1, hbase_sub r2 _ m2.2⟩⟩)
          (fun r1 r2 h1' h2' => by
            have m1 := hmem_base ⟨r1.val, h1'⟩ r2 (by dsimp; omega)
            simp only [show ¬ (r2.val < l ∧ r2.val < r1.val) by omega, ite_false] at m1
            exact ⟨_, false, hbase_sub r1 _ m1.1, hbase_sub r2 _ m1.2⟩)
          (fun w hw => by
            obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs hw; have hi := i.isLt
            have him : i.val < l * (q - 1) := by omega
            let av := i.val / (q - 1)
            let rv := i.val % (q - 1)
            have hav : av < l := nat_div_lt_of_lt_mul (by omega) (Nat.mul_comm l (q - 1) ▸ him)
            have hrv : rv < q - 1 := Nat.mod_lt _ (by omega)
            let bv := if rv < av then rv else rv + 1
            have hbv : bv < q := by dsimp only [bv]; split <;> omega
            have hne : av ≠ bv := by dsimp only [bv]; split <;> omega
            have hidx_eq : idxAB ⟨av, hav⟩ ⟨bv, hbv⟩ = i.val := by
              have hdm := Nat.div_add_mod i.val (q - 1)
              rw [Nat.mul_comm (q - 1)] at hdm
              dsimp only [idxAB, av, rv, bv]
              by_cases hlt : i.val % (q - 1) < i.val / (q - 1)
              · simp only [hlt, ite_true]; omega
              · simp only [hlt, ite_false, show ¬ (i.val % (q - 1) + 1 < i.val / (q - 1)) by omega]; omega
            have m1 := hmem_base ⟨av, hav⟩ ⟨bv, hbv⟩ hne
            have hveq : vs[idxAB ⟨av, hav⟩ ⟨bv, hbv⟩]'(by omega) = vs[i.val]'hi := by congr 1
            rw [hveq] at m1
            exact ⟨⟨av, by omega⟩, ⟨bv, hbv⟩, fun e => hne (congrArg Fin.val e),
              ⟨false, hbase_sub _ _ m1.1⟩, ⟨_, hbase_sub _ _ m1.2⟩⟩)
        refine ⟨E, hE, ?_⟩
        rw [hs, sumNat_congr _ (fun r => (baseRow r).length + (if l ≤ r.val then 1 else 0)) _ (fun r _ => by dsimp only [rows]; split <;> simp),
            sumNat_add]
        have hdead_cnt : sumNat (fun r : Fin q => if l ≤ r.val then 1 else 0) (List.finRange q) = q - l := by
          rw [sumNat_congr _ (fun r : Fin q => if !decide (r.val < l) then 1 else 0) _ (fun r _ => by by_cases hlt : r.val < l <;> simp [hlt, show ¬ l ≤ r.val ↔ r.val < l from ⟨fun h => by omega, fun h => by omega⟩]),
              ← countP_eq_sumNat]
          have ha := countP_add_not (fun r : Fin q => decide (r.val < l)) (List.finRange q)
          rw [countP_finRange_lt q l hlq, List.length_finRange] at ha; omega
        have hbase_len : sumNat (fun r => (baseRow r).length) (List.finRange q) = 2 * m := by
          have hfl_len : ∀ {α β : Type} (f : α → List β) (ls : List α), (ls.flatMap f).length = sumNat (fun a => (f a).length) ls := by
            intro α β f ls; induction ls with | nil => rfl | cons a as ih => simp [List.flatMap_cons, ih, sumNat]
          rw [sumNat_congr _ (fun r => sumNat (fun a : Fin l => sumNat (fun b : Fin q =>
                if a.val ≠ b.val then (if a.val = r.val then 1 else if b.val = r.val then 1 else 0) else 0) (List.finRange q)) (List.finRange l)) _
              (fun r _ => by dsimp only [baseRow]; rw [hfl_len]; apply sumNat_congr; intro a _; rw [hfl_len]; apply sumNat_congr; intro b _; split <;> (try split) <;> (try split) <;> rfl),
            sumNat_swap]
          rw [sumNat_congr _ (fun _ : Fin l => 2 * (q - 1)) _ (fun a _ => by
                rw [sumNat_swap]
                have hinner : sumNat (fun b : Fin q => if a.val ≠ b.val then 2 else 0) (List.finRange q) = 2 * (q - 1) := by
                  rw [sumNat_congr _ (fun b : Fin q => if !decide (b = ⟨a.val, by omega⟩) then 2 else 0) _
                    (fun b _ => by by_cases e : b = ⟨a.val, by omega⟩; subst e; simp; simp [e, show a.val ≠ b.val from fun h => e (Fin.ext h.symm)]),
                    sumNat_congr _ (fun b : Fin q => 2 * (if !decide (b = ⟨a.val, by omega⟩) then 1 else 0)) _ (fun b _ => by split <;> rfl),
                    sumNat_mul_left, ← countP_eq_sumNat]
                  have ha := countP_add_not (fun b : Fin q => decide (b = ⟨a.val, by omega⟩)) (List.finRange q)
                  rw [countP_eq_beq _ _ (List.nodup_finRange q), if_pos (List.mem_finRange _), List.length_finRange] at ha; omega
                rw [← hinner]; apply sumNat_congr; intro b _
                by_cases hne : a.val ≠ b.val
                · rw [if_pos hne]
                  rw [sumNat_congr _ (fun r : Fin q => (if r = ⟨a.val, by omega⟩ then 1 else 0) + (if r = b then 1 else 0)) _
                    (fun r _ => by
                      by_cases e1 : r = ⟨a.val, by omega⟩
                      · subst e1; simp [hne, show (⟨a.val, by omega⟩ : Fin q) ≠ b from fun h => hne (congrArg Fin.val h)]
                      · by_cases e2 : r = b
                        · subst e2; simp [e1, hne]
                        · simp [e1, e2, show a.val ≠ r.val from fun h => e1 (Fin.ext h.symm), show b.val ≠ r.val from fun h => e2 (Fin.ext h.symm)]),
                    sumNat_add, sumNat_ite_eq ⟨a.val, by omega⟩ 1 _ (List.nodup_finRange q),
                    sumNat_ite_eq b 1 _ (List.nodup_finRange q), if_pos (List.mem_finRange _), if_pos (List.mem_finRange _)]
                · simp [hne, sumNat_const]),
            sumNat_const, List.length_finRange, Nat.mul_comm (2 * (q - 1)) l, ← Nat.mul_assoc, Nat.mul_comm l 2, Nat.mul_assoc]
        omega)
      obtain ⟨E, hE, hl⟩ := hres
      have hge2q : 2 * q ≤ 2 * g.hLen + (q - g.hLen / (q - 1)) := by
        have hdl := Nat.div_le_self g.hLen (q - 1)
        by_cases he : g.hLen = q - 1
        · rw [he, Nat.div_self (by omega)]; omega
        · omega
      exact ⟨E, hE, by dsimp only [l] at hl; omega⟩
    · have hh_lt : g.hLen < q - 1 := by omega
      have hdiv0 : g.hLen / (q - 1) = 0 := Nat.div_eq_of_lt hh_lt
      have hres := strictAdm_of_prefix (s0 := max (2 * q) (2 * g.hLen + q)) g hq (Nat.le_refl g.hLen) (fun vs hlen => by
        let v0 : Fin n := vs[0]'(by omega)
        let baseRow (r : Fin q) : List (Fin n × Bool) :=
          ((List.finRange g.hLen).flatMap fun j : Fin g.hLen =>
            if (2 * j.val) % q = r.val ∨ (2 * j.val + 1) % q = r.val then [(vs[j.val]'(by omega), false)] else []) ++
          (if 2 * g.hLen ≤ r.val then [(v0, false)] else [])
        let rows (r : Fin q) : List (Fin n × Bool) :=
          match baseRow r with
          | [] => [(v0, true), (v0, false)]
          | (w, f) :: tl => (w, !f) :: (w, f) :: tl
        have hbase_ne : ∀ r : Fin q, 1 ≤ (baseRow r).length := by
          intro r; by_cases hlt : r.val < 2 * g.hLen
          · let jv := r.val / 2
            have hjv : jv < g.hLen := by omega
            have hor : (2 * jv) % q = r.val ∨ (2 * jv + 1) % q = r.val := by
              have hrq := r.isLt
              by_cases hev : r.val % 2 = 0
              · left; rw [show 2 * jv = r.val by omega, Nat.mod_eq_of_lt hrq]
              · right; rw [show 2 * jv + 1 = r.val by omega, Nat.mod_eq_of_lt hrq]
            have hm : (vs[jv]'(by omega), false) ∈ baseRow r :=
              List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨⟨jv, hjv⟩, List.mem_finRange _, by simp [hor]⟩))
            cases hbr : baseRow r with | nil => rw [hbr] at hm; cases hm | cons _ _ => simp
          · simp [baseRow, show 2 * g.hLen ≤ r.val by omega]
        obtain ⟨E, hE, hs⟩ := hmk_strict vs 0 (Nat.zero_le q) rows v0
          (fun r => by dsimp only [rows]; cases baseRow r <;> simp)
          (fun r p hp => by
            have hb_in : ∀ u ∈ baseRow r, memDecList u.1 vs = true := fun u hu => by
              rcases List.mem_append.mp hu with h' | h'
              · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h'; split at hj
                · simp only [List.mem_singleton] at hj; subst hj; exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)
                · cases hj
              · split at h'
                · simp only [List.mem_singleton] at h'; subst h'; exact (memDecList_eq_true _ _).mpr (List.getElem_mem _)
                · cases h'
            dsimp only [rows] at hp
            cases hbr : baseRow r with
            | nil => exfalso; have := hbase_ne r; rw [hbr] at this; cases this
            | cons hd tl =>
                rw [hbr] at hp; cases hp with
                | head => exact hb_in hd (hbr ▸ List.Mem.head _)
                | tail _ hm' => exact hb_in p (hbr ▸ hm'))
          (fun r _ => by
            dsimp only [rows]
            cases hbr : baseRow r with
            | nil => exfalso; have := hbase_ne r; rw [hbr] at this; cases this
            | cons hd tl =>
                cases hf : hd.2 with
                | false => exact ⟨hd.1, by simp [hf], by simp [hf]⟩
                | true => exact ⟨hd.1, by simp [hf], by simp [hf]⟩)
          (fun _ _ _ h1' _ => by cases h1')
          (fun _ _ h1' _ => by cases h1')
          (fun w hw => by
            obtain ⟨i, rfl⟩ := mem_exists_fin_getElem vs hw; have hi := i.isLt
            let j : Fin g.hLen := ⟨i.val, by omega⟩
            let r1 : Fin q := ⟨(2 * j.val) % q, Nat.mod_lt _ (by omega)⟩
            let r2 : Fin q := ⟨(2 * j.val + 1) % q, Nat.mod_lt _ (by omega)⟩
            have hne : r1 ≠ r2 := by
              intro e; have hv := congrArg Fin.val e; dsimp only [r1, r2] at hv
              have := cycShift_ne_of_lt (by omega : 1 ≤ q) r1 (by omega : 1 ≤ 1) (by omega : 1 < q)
              apply this; apply Fin.ext; simp only [cycShift, r1, Nat.mod_add_mod]; exact hv.symm
            have hsub_r : ∀ r p, p ∈ baseRow r → p ∈ rows r := by
              intro r p hp; dsimp only [rows]; cases hbr : baseRow r with
              | nil => rw [hbr] at hp; cases hp
              | cons _ _ => rw [hbr] at hp; exact List.Mem.tail _ hp
            exact ⟨r1, r2, hne,
              ⟨false, hsub_r r1 _ (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [r1, j]⟩)))⟩,
              ⟨false, hsub_r r2 _ (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, by simp [r2, j]⟩)))⟩⟩)
        refine ⟨E, hE, ?_⟩
        rw [hs, sumNat_congr _ (fun r => (baseRow r).length + 1) _ (fun r _ => by
              dsimp only [rows]; cases hbr : baseRow r with
              | nil => exfalso; have := hbase_ne r; rw [hbr] at this; cases this
              | cons _ _ => simp),
            sumNat_add, sumNat_const, Nat.one_mul, List.length_finRange]
        have hfl_len : ∀ {α β : Type} (f : α → List β) (ls : List α), (ls.flatMap f).length = sumNat (fun a => (f a).length) ls := by
          intro α β f ls; induction ls with | nil => rfl | cons a as ih => simp [List.flatMap_cons, ih, sumNat]
        have hbase_sum : sumNat (fun r => (baseRow r).length) (List.finRange q) = 2 * g.hLen + (q - 2 * g.hLen) := by
          rw [sumNat_congr _ (fun r : Fin q =>
                sumNat (fun j : Fin g.hLen => if (2 * j.val) % q = r.val ∨ (2 * j.val + 1) % q = r.val then 1 else 0) (List.finRange g.hLen) +
                (if 2 * g.hLen ≤ r.val then 1 else 0)) _
              (fun r _ => by dsimp only [baseRow]; rw [List.length_append, hfl_len]; congr 1
                             apply sumNat_congr; intro j _; split <;> rfl
                             split <;> rfl),
            sumNat_add, sumNat_swap]
          have h1 : sumNat (fun j : Fin g.hLen => sumNat (fun r : Fin q => if (2 * j.val) % q = r.val ∨ (2 * j.val + 1) % q = r.val then 1 else 0) (List.finRange q)) (List.finRange g.hLen) = 2 * g.hLen := by
            rw [sumNat_congr _ (fun _ => 2) _ (fun j _ => by
                  let r1 : Fin q := ⟨(2 * j.val) % q, Nat.mod_lt _ (by omega)⟩
                  let r2 : Fin q := ⟨(2 * j.val + 1) % q, Nat.mod_lt _ (by omega)⟩
                  have hne : r1 ≠ r2 := by
                    intro e; have := cycShift_ne_of_lt (by omega : 1 ≤ q) r1 (by omega : 1 ≤ 1) (by omega : 1 < q)
                    apply this; apply Fin.ext; simp only [cycShift, r1, Nat.mod_add_mod]; exact (congrArg Fin.val e).symm
                  rw [sumNat_congr _ (fun r : Fin q => (if r = r1 then 1 else 0) + (if r = r2 then 1 else 0)) _ (fun r _ => by
                        by_cases e1 : r = r1
                        · subst e1; simp [hne, r1]
                        · by_cases e2 : r = r2
                          · subst e2; simp [e1, r2]
                          · simp [e1, e2, show (2 * j.val) % q ≠ r.val from fun h => e1 (Fin.ext h.symm),
                              show (2 * j.val + 1) % q ≠ r.val from fun h => e2 (Fin.ext h.symm)]),
                      sumNat_add, sumNat_ite_eq r1 1 _ (List.nodup_finRange q),
                      sumNat_ite_eq r2 1 _ (List.nodup_finRange q), if_pos (List.mem_finRange r1), if_pos (List.mem_finRange r2)]),
                sumNat_const, List.length_finRange, Nat.mul_comm]
          have h2 : sumNat (fun r : Fin q => if 2 * g.hLen ≤ r.val then 1 else 0) (List.finRange q) = q - 2 * g.hLen := by
            rw [sumNat_congr _ (fun r : Fin q => if !decide (r.val < min q (2 * g.hLen)) then 1 else 0) _
              (fun r _ => by have := r.isLt; by_cases hlt : r.val < min q (2 * g.hLen) <;> simp [hlt, show ¬ 2 * g.hLen ≤ r.val ↔ r.val < min q (2 * g.hLen) from ⟨fun h => by omega, fun h => by omega⟩]),
              ← countP_eq_sumNat]
            have ha := countP_add_not (fun r : Fin q => decide (r.val < min q (2 * g.hLen))) (List.finRange q)
            rw [countP_finRange_lt q _ (Nat.min_le_left _ _), List.length_finRange] at ha; omega
          omega
        omega)
      obtain ⟨E, hE, hl⟩ := hres; exact ⟨E, hE, by rw [hdiv0]; omega⟩

/-! ### 8. Theorem G: Ambient-Rank Independence, Guard Counterexample, and No Retraction -/

/-- Lift a carrier element `Mk b` into `Mk (b + 1)` fixing `bot, top, neut` and old atoms. -/
def liftMk {b : Nat} : Mk b → Mk (b + 1)
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => .atom ⟨o.val, Nat.lt_succ_of_lt o.isLt⟩ s

def liftRAtom {b : Nat} : RAtom b → RAtom (b + 1)
  | none => none
  | some (o, s) => some (⟨o.val, Nat.lt_succ_of_lt o.isLt⟩, s)

private theorem liftMk_eval {b n : Nat} (x : Fin n → Mk b) (t : CloneTerm n) :
    evalTerm (fun i => liftMk (x i)) t = liftMk (evalTerm x t) := by
  induction t with
  | var _ => rfl
  | invP _ ih => simp only [evalTerm, ih]; cases evalTerm x _ <;> rfl
  | meet u v i1 i2 =>
      simp only [evalTerm, i1, i2]
      cases evalTerm x u <;> cases evalTerm x v <;> simp [liftMk, Mk.meet]
      rename_i o1 s1 o2 s2
      by_cases h1 : o1 = o2 <;> by_cases h2 : s1 = s2 <;> simp [h1, h2, show o1.val = o2.val ↔ o1 = o2 from ⟨Fin.ext, congrArg Fin.val⟩]
  | join u v i1 i2 =>
      simp only [evalTerm, i1, i2]
      cases evalTerm x u <;> cases evalTerm x v <;> simp [liftMk, Mk.join]
      rename_i o1 s1 o2 s2
      by_cases h1 : o1 = o2 <;> by_cases h2 : s1 = s2 <;> simp [h1, h2, show o1.val = o2.val ↔ o1 = o2 from ⟨Fin.ext, congrArg Fin.val⟩]

private theorem rgsCheckAux_map {k1 k2 n : Nat} (w1 : Word k1 n) (w2 : Word k2 n)
    (hsame : ∀ i, match w1 i, w2 i with
      | none, none => True
      | some (o1, s1), some (o2, s2) => o1.val = o2.val ∧ s1 = s2
      | _, _ => False) :
    (ls : List (Fin n)) → (nb : Nat) → rgsCheckAux w1 ls nb = rgsCheckAux w2 ls nb
  | [], _ => rfl
  | i :: is, nb => by
      simp only [rgsCheckAux]; have h := hsame i
      cases h1 : w1 i <;> cases h2 : w2 i <;> rw [h1, h2] at h
      · exact rgsCheckAux_map w1 w2 hsame is nb
      · cases h
      · cases h
      · dsimp only; rw [h.1, h.2]; split
        · exact rgsCheckAux_map w1 w2 hsame is nb
        · split
          · exact rgsCheckAux_map w1 w2 hsame is (nb + 1)
          · rfl

/-- **Theorem G (Part 1 — Ambient-Rank Independence)**: matching cells `g : Cell k n` and
    `g0 : Cell g.blocks n` have the exact same minimum raw-leaf count (and every `g : Cell k n`
    descends canonically to rank `g.blocks`). -/
theorem theorem_G_rank_independence {k n : Nat} (g : Cell k n) :
    ∃ g0 : Cell g.blocks n,
      (∀ i, match g0.rep i, g.rep i with
        | none, none => True
        | some (o1, s1), some (o2, s2) => o1.val = o2.val ∧ s1 = s2
        | _, _ => False) ∧
      exactMinLeaves g = exactMinLeaves g0 := by
  let w0 : Word g.blocks n := fun i => match hr : g.rep i with
    | none => none
    | some (o, s) => some (⟨o.val, g.orbit_lt_blocks i o s hr⟩, s)
  have hmatch : ∀ i, match w0 i, g.rep i with
      | none, none => True
      | some (o1, s1), some (o2, s2) => o1.val = o2.val ∧ s1 = s2
      | _, _ => False := fun i => by
    have hw0 : (g.rep i = none ∧ w0 i = none) ∨
        ∃ (o : Fin k) (s : Bool) (h : o.val < g.blocks), g.rep i = some (o, s) ∧ w0 i = some (⟨o.val, h⟩, s) := by
      dsimp only [w0]; split
      · rename_i hr; exact Or.inl ⟨hr, rfl⟩
      · rename_i o s hr; exact Or.inr ⟨o, s, g.orbit_lt_blocks i o s hr, hr, rfl⟩
    rcases hw0 with ⟨h1, h2⟩ | ⟨o, s, h, h1, h2⟩ <;> simp only [h1, h2, and_self, trivial]
  let g0 : Cell g.blocks n := ⟨w0, g.blocks, g.hblocks_pos, (rgsCheckAux_map w0 g.rep (fun i => by
    have hm := hmatch i
    cases h1 : w0 i <;> cases h2 : g.rep i <;> simp only [h1, h2] at hm ⊢ <;> exact hm) _ 0).trans g.hrgs⟩
  refine ⟨g0, hmatch, ?_⟩
  have hh : g0.hLen = g.hLen := by
    unfold Cell.hLen Cell.neutralList Cell.inB
    congr 1; apply List.filter_congr; intro i _
    have := hmatch i; dsimp only [g0] at this ⊢; cases h1 : w0 i <;> cases h2 : g.rep i <;> rw [h1, h2] at this <;> simp_all
  have hbs : g0.blockSize ⟨0, g0.hblocks_pos⟩ = g.blockSize ⟨0, g.hblocks_pos⟩ := by
    unfold Cell.blockSize Cell.blockList Cell.inBlock
    congr 1; apply List.filter_congr; intro i _
    have := hmatch i; dsimp only [g0] at this ⊢; cases h1 : w0 i <;> cases h2 : g.rep i <;> rw [h1, h2] at this <;> simp_all
  unfold exactMinLeaves; dsimp only [g0] at hh hbs ⊢; rw [hh, hbs]

/-- **Theorem G (Part 2 — Individual guards need not lift automatically)**: for every `b ≥ 1`,
    `n ≥ b + 1`, and cell `g : Cell b n`, `T = G_g ∨ G_f` (with `f` an all-support `(b+1)`-block
    cell) is exact for `g` at rank `b` yet fails for the lifted cell `gLift` at rank `b + 1`. -/
theorem theorem_G_individual_guard_not_automatic {b n : Nat} (hb : 1 ≤ b) (hn : b + 1 ≤ n)
    (g : Cell b n) :
    ∃ (gLift : Cell (b + 1) n) (T : CloneTerm n),
      gLift.rep = (fun i => liftRAtom (g.rep i)) ∧
      IsExactGuardFor g T ∧
      ¬ IsExactGuardFor gLift T := by
  let gLift : Cell (b + 1) n := ⟨fun i => liftRAtom (g.rep i), g.blocks, g.hblocks_pos,
    (rgsCheckAux_map _ g.rep (fun i => by cases g.rep i <;> simp [liftRAtom]) _ 0).trans g.hrgs⟩
  let wf : Word (b + 1) n := fun i => some (⟨min i.val b, by omega⟩, false)
  have hwf_rgs : rgsCheckAux wf (List.finRange n) 0 = some (b + 1) := by
    have hgo : ∀ (m : Nat) (hm : m ≤ n),
        rgsCheckAux wf ((List.finRange n).take m) 0 = some (min m (b + 1)) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih =>
          intro hm
          have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp
          have happ : ∀ (l1 l2 : List (Fin n)) (s r : Nat),
              rgsCheckAux wf l1 s = some r → rgsCheckAux wf (l1 ++ l2) s = rgsCheckAux wf l2 r := by
            intro l1; induction l1 with
            | nil => intro l2 s r h; injection h with e; subst e; rfl
            | cons a as iha =>
                intro l2 s r h; simp only [List.cons_append, rgsCheckAux] at h ⊢
                cases ha : wf a with
                | none => rw [ha] at h; exact iha l2 s r h
                | some ob =>
                    rw [ha] at h; dsimp only at h ⊢
                    split at h
                    · split <;> first | exact iha l2 s r h | contradiction
                    · split at h
                      · split
                        · contradiction
                        · exact iha l2 (s + 1) r h
                      · cases h
          rw [htake, happ _ _ 0 (min m (b + 1)) (ih (by omega))]
          simp only [rgsCheckAux, wf]
          by_cases hlt : m < b
          · simp [show min m b = m by omega, show min m (b + 1) = m by omega,
                  show ¬ m < m by omega, show min (m + 1) (b + 1) = m + 1 by omega]
          · by_cases he : m = b
            · subst he; simp [show min m (m + 1) = m by omega]
            · simp [show min m b = b by omega, show min m (b + 1) = b + 1 by omega,
                    show b < b + 1 by omega, show min (m + 1) (b + 1) = b + 1 by omega]
    have hfull := hgo n (Nat.le_refl n)
    rw [List.take_of_length_le (by simp), show min n (b + 1) = b + 1 by omega] at hfull
    exact hfull
  let f : Cell (b + 1) n := ⟨wf, b + 1, by omega, hwf_rgs⟩
  obtain ⟨Gg, hGg, _, _⟩ := theorem_A_complete_classification gLift
  obtain ⟨Gf, hGf, _, _⟩ := theorem_A_complete_classification f
  refine ⟨gLift, .join Gg Gf, rfl, ?_, ?_⟩
  · intro x
    let xl : Word (b + 1) n := fun i => liftRAtom (x i)
    have hemp : embed xl = fun i => liftMk (embed x i) := by
      funext i; simp only [embed, xl]; cases x i <;> rfl
    have hev_eq : ∀ t : CloneTerm n, liftMk (evalTerm (embed x) t) = evalTerm (embed xl) t := fun t => by
      rw [hemp, liftMk_eval]
    have hsc_iff : SameCell xl gLift.rep ↔ SameCell x g.rep := by
      constructor
      · intro ⟨h1, h2⟩; refine ⟨fun i => ?_, fun i j oi oj bi bj oi' oj' bi' bj' e1 e2 e3 e4 => ?_⟩
        · have hi := h1 i; simp only [xl, gLift] at hi
          cases h1' : x i <;> cases h2' : g.rep i <;> simp [h1', h2', liftRAtom] at hi ⊢
        · have hp := h2 i j ⟨oi.val, Nat.lt_succ_of_lt oi.isLt⟩ ⟨oj.val, Nat.lt_succ_of_lt oj.isLt⟩ bi bj
            ⟨oi'.val, Nat.lt_succ_of_lt oi'.isLt⟩ ⟨oj'.val, Nat.lt_succ_of_lt oj'.isLt⟩ bi' bj'
            (by simp [xl, e1, liftRAtom]) (by simp [xl, e2, liftRAtom])
            (by simp [gLift, e3, liftRAtom]) (by simp [gLift, e4, liftRAtom])
          refine ⟨⟨fun h => Fin.ext (congrArg (Fin.val : Fin (b + 1) → Nat) (hp.1.mp (Fin.ext (congrArg (Fin.val : Fin b → Nat) h)))),
                   fun h => Fin.ext (congrArg (Fin.val : Fin (b + 1) → Nat) (hp.1.mpr (Fin.ext (congrArg (Fin.val : Fin b → Nat) h))))⟩,
                  fun h => hp.2 (Fin.ext (congrArg (Fin.val : Fin b → Nat) h))⟩
      · intro ⟨h1, h2⟩; refine ⟨fun i => ?_, fun i j oi oj bi bj oi' oj' bi' bj' e1 e2 e3 e4 => ?_⟩
        · have hi := h1 i; simp only [xl, gLift]
          cases hxi : x i <;> cases hgi : g.rep i <;> simp [liftRAtom, hxi, hgi] at hi ⊢
        · cases h1' : x i with
          | none => simp [xl, h1', liftRAtom] at e1
          | some p1 => cases h2' : x j with
            | none => simp [xl, h2', liftRAtom] at e2
            | some p2 => cases h3' : g.rep i with
              | none => simp [gLift, h3', liftRAtom] at e3
              | some p3 => cases h4' : g.rep j with
                | none => simp [gLift, h4', liftRAtom] at e4
                | some p4 =>
                    simp only [xl, gLift, h1', h2', h3', h4', liftRAtom] at e1 e2 e3 e4
                    injection e1 with e1; injection e1 with eo1 eb1
                    injection e2 with e2; injection e2 with eo2 eb2
                    injection e3 with e3; injection e3 with eo3 eb3
                    injection e4 with e4; injection e4 with eo4 eb4
                    have hp := h2 i j p1.1 p2.1 p1.2 p2.2 p3.1 p4.1 p3.2 p4.2 h1' h2' h3' h4'
                    subst eo1; subst eb1; subst eo2; subst eb2; subst eo3; subst eb3; subst eo4; subst eb4
                    refine ⟨⟨fun h => Fin.ext (congrArg (Fin.val : Fin b → Nat) (hp.1.mp (Fin.ext (congrArg (Fin.val : Fin (b + 1) → Nat) h)))),
                             fun h => Fin.ext (congrArg (Fin.val : Fin b → Nat) (hp.1.mpr (Fin.ext (congrArg (Fin.val : Fin (b + 1) → Nat) h))))⟩,
                            fun h => hp.2 (Fin.ext (congrArg (Fin.val : Fin (b + 1) → Nat) h))⟩
    have hdj_iff : gLift.disjointSupport xl ↔ g.disjointSupport x := by
      constructor
      · intro hd i hi
        have := hd i (by unfold Cell.inB at hi ⊢; simp only [gLift]; cases h : g.rep i <;> simp [h, liftRAtom] at hi ⊢)
        cases hx : x i <;> simp [xl, hx, liftRAtom] at this ⊢
      · intro hd i hi
        have := hd i (by unfold Cell.inB at hi ⊢; simp only [gLift] at hi; cases h : g.rep i <;> simp [h, liftRAtom] at hi ⊢)
        simp [xl, this, liftRAtom]
    have hGg_x : evalTerm (embed x) Gg = if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot := by
      have hl := (hev_eq Gg).trans (hGg xl)
      have hm_iff : cellOfWord xl = some gLift ↔ cellOfWord x = some g := by
        rw [word_matches_unique_cell, word_matches_unique_cell]; exact hsc_iff
      have h_inj : ∀ u v : Mk b, liftMk u = liftMk v → u = v := by
        intro u v h; cases u <;> cases v <;> simp [liftMk] at h ⊢
        exact Fin.ext h.1 |> fun e => ⟨e, h.2⟩
      apply h_inj; rw [hl]
      by_cases hm : cellOfWord x = some g
      · simp [hm, hm_iff.mpr hm, liftMk]
      · simp only [hm, ite_false, show cellOfWord xl ≠ some gLift from fun h => hm (hm_iff.mp h)]
        by_cases hd : g.disjointSupport x
        · simp [hd, hdj_iff.mpr hd, liftMk]
        · simp [hd, show ¬ gLift.disjointSupport xl from fun h => hd (hdj_iff.mp h), liftMk]
    have hGf_nm : cellOfWord xl ≠ some f := by
      intro hm
      have hsc := (word_matches_unique_cell xl f).mp hm
      have hcb := cellOfWord xl
      have hle_b := nonfixed_block_count_le g
      -- `f` requires `b + 1` distinct non-fixed orbits; `xl` only takes orbits `< b`.
      have hmap_inj : ∀ i j : Fin (b + 1), i ≠ j →
          ∃ oi oj : Fin b, (∃ s, x ⟨i.val, by omega⟩ = some (oi, s)) ∧ (∃ s, x ⟨j.val, by omega⟩ = some (oj, s)) ∧ oi ≠ oj := by
        intro i j hne
        cases hi : x ⟨i.val, by omega⟩ with
        | none => have := (hsc.1 ⟨i.val, by omega⟩).mp (by simp [xl, hi, liftRAtom]); simp [f, wf] at this
        | some pi => cases hj : x ⟨j.val, by omega⟩ with
          | none => have := (hsc.1 ⟨j.val, by omega⟩).mp (by simp [xl, hj, liftRAtom]); simp [f, wf] at this
          | some pj =>
              refine ⟨pi.1, pj.1, ⟨pi.2, rfl⟩, ⟨pj.2, rfl⟩, fun he => ?_⟩
              have hp := (hsc.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
                ⟨pi.1.val, Nat.lt_succ_of_lt pi.1.isLt⟩ ⟨pj.1.val, Nat.lt_succ_of_lt pj.1.isLt⟩ pi.2 pj.2
                ⟨min i.val b, by omega⟩ ⟨min j.val b, by omega⟩ false false
                (by simp [xl, hi, liftRAtom]) (by simp [xl, hj, liftRAtom]) rfl rfl).1.mp (Fin.ext (congrArg (Fin.val : Fin b → Nat) he))
              have hv := congrArg Fin.val hp; dsimp only at hv; exact hne (Fin.ext (by omega))
      let orb (i : Fin (b + 1)) : Fin b := match x ⟨i.val, by omega⟩ with
        | none => ⟨0, hb⟩ | some (o, _) => o
      have horb_inj : ∀ i j : Fin (b + 1), orb i = orb j → i = j := by
        intro i j he; by_cases hne : i = j
        · exact hne
        · exfalso; obtain ⟨oi, oj, ⟨_, hi⟩, ⟨_, hj⟩, hneo⟩ := hmap_inj i j hne
          simp only [orb, hi, hj] at he; exact hneo he
      have hnd := nodup_map_of_inj orb horb_inj (List.finRange (b + 1)) (List.nodup_finRange (b + 1))
      have hle := nodup_fin_length_le _ hnd
      simp at hle; omega
    have hGf_x : evalTerm (embed x) Gf = if g.disjointSupport x ∧ (∀ i, x i = none) then .neut else if f.disjointSupport xl then .neut else .bot := by
      have hl := (hev_eq Gf).trans (hGf xl)
      rw [if_neg hGf_nm] at hl
      have h_inj : ∀ u v : Mk b, liftMk u = liftMk v → u = v := by
        intro u v h; cases u <;> cases v <;> simp [liftMk] at h ⊢
        exact ⟨Fin.ext h.1, h.2⟩
      apply h_inj; rw [hl]
      by_cases hdf : f.disjointSupport xl
      · simp [hdf, liftMk]
      · have hna : ¬ ∀ i, x i = none := fun ha => hdf (fun i _ => by simp [xl, ha i, liftRAtom])
        simp [hdf, hna, liftMk]
    have hf_dj_imp : f.disjointSupport xl → g.disjointSupport x := fun hdf i _ => by
      have := hdf i (by simp [f, wf, Cell.inB])
      cases hx : x i <;> simp [xl, hx, liftRAtom] at this ⊢
    simp only [evalTerm, hGg_x]
    by_cases hm : cellOfWord x = some g
    · simp only [hm, ite_true, Mk.join_top_left]
    · simp only [hm, ite_false]
      by_cases hd : g.disjointSupport x
      · simp only [hd, ite_true]; rw [hGf_x]
        by_cases hdf : f.disjointSupport xl
        · simp [hdf, Mk.join_self]
        · have hna : ¬ ∀ i, x i = none := fun ha => hdf (fun i _ => by simp [xl, ha i, liftRAtom])
          simp [hdf, hna, Mk.join_bot_right]
      · simp only [hd, ite_false, Mk.join_bot_left]; rw [hGf_x]
        have hnf : ¬ f.disjointSupport xl := fun h => hd (hf_dj_imp h)
        simp [hd, hnf]
  · intro hT
    have h1 : evalTerm (embed f.rep) (.join Gg Gf) = .top := by
      simp only [evalTerm, guard_eval_rep_top hGf, Mk.join_top_right]
    have hnm : cellOfWord f.rep ≠ some gLift := by
      intro hm
      rw [cellOfRepresentative f] at hm
      injection hm with he
      have hb_eq : b + 1 = g.blocks := congrArg Cell.blocks he
      have hle := nonfixed_block_count_le g; omega
    have hnd : ¬ gLift.disjointSupport f.rep := fun hd => by
      have := hd gLift.j0 gLift.hj0; simp [f, wf] at this
    rw [hT f.rep, if_neg hnm, if_neg hnd] at h1; cases h1

/-- **Theorem G (Part 3 — No Lattice Retraction)**: for `b ≥ 1`, there is no lattice
    homomorphism `r : Mk (b + 1) → Mk b` fixing `liftMk (Mk b)` pointwise. -/
theorem theorem_G_no_lattice_retraction {b : Nat} (hb : 1 ≤ b)
    (r : Mk (b + 1) → Mk b)
    (hmeet : ∀ u v, r (Mk.meet u v) = Mk.meet (r u) (r v))
    (hjoin : ∀ u v, r (Mk.join u v) = Mk.join (r u) (r v))
    (hfix : ∀ u : Mk b, r (liftMk u) = u) : False := by
  let fresh : Mk (b + 1) := .atom ⟨b, Nat.lt_succ_self b⟩ false
  have hall : ∀ u : Mk b, Mk.isCarrierAtom u →
      Mk.meet (r fresh) u = .bot ∧ Mk.join (r fresh) u = .top := by
    intro u hu
    have hne : fresh ≠ liftMk u := by
      cases u with
      | bot | top => cases hu
      | neut => dsimp only [liftMk, fresh]; intro h; cases h
      | atom o s => intro h; injection h with eo _; have := congrArg Fin.val eo; dsimp only at this; omega
    have hua : Mk.isCarrierAtom (liftMk u) := by cases u <;> simp [liftMk, Mk.isCarrierAtom] at hu ⊢
    constructor
    · rw [← hfix u, ← hmeet, Mk.meet_ne_atoms fresh _ trivial hua hne]
      exact hfix .bot
    · rw [← hfix u, ← hjoin, Mk.join_ne_atoms fresh _ trivial hua hne]
      exact hfix .top
  cases hy : r fresh with
  | bot => have := (hall .neut trivial).2; rw [hy, Mk.join_bot_left] at this; cases this
  | top => have := (hall .neut trivial).1; rw [hy, Mk.meet_top_left] at this; cases this
  | neut => have := (hall .neut trivial).1; rw [hy, Mk.meet_self] at this; cases this
  | atom o s => have := (hall (.atom o s) trivial).1; rw [hy, Mk.meet_self] at this; cases this

end OddFlatGuardComplexity
