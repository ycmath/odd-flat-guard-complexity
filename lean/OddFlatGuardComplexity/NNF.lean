/-
  OddFlatGuardComplexity.NNF — P-normalized clone terms `NNFTerm n`,
  involutive automorphism pushdown `invP_push` preserving `evalTerm` and
  `leafCount`, binary-node event counters, Proposition 3.1 (Fundamental Leaf
  Accounting), and Proposition 3.2 (Cross-Class Clashes `d_{i,j}^± ≥ 2`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.Guards

namespace OddFlatGuardComplexity

/-! ### 1. P-normalized term syntax and `invP_push` -/

inductive NNFTerm (n : Nat) where
  | lit  : Fin n → Bool → NNFTerm n
  | meet : NNFTerm n → NNFTerm n → NNFTerm n
  | join : NNFTerm n → NNFTerm n → NNFTerm n
  deriving DecidableEq

def evalNNF {k n : Nat} (x : Fin n → Mk k) : NNFTerm n → Mk k
  | .lit i f  => Mk.invPBool f (x i)
  | .meet u v => Mk.meet (evalNNF x u) (evalNNF x v)
  | .join u v => Mk.join (evalNNF x u) (evalNNF x v)

def nnfLeafCount {n : Nat} : NNFTerm n → Nat
  | .lit _ _  => 1
  | .meet u v => nnfLeafCount u + nnfLeafCount v
  | .join u v => nnfLeafCount u + nnfLeafCount v

def invP_push {n : Nat} (flip : Bool) : CloneTerm n → NNFTerm n
  | .var i    => .lit i flip
  | .invP t   => invP_push (!flip) t
  | .meet u v => .meet (invP_push flip u) (invP_push flip v)
  | .join u v => .join (invP_push flip u) (invP_push flip v)

def toNNF {n : Nat} (t : CloneTerm n) : NNFTerm n := invP_push false t

theorem invP_push_eval {k n : Nat} (x : Fin n → Mk k) :
    (t : CloneTerm n) → (flip : Bool) →
    evalNNF x (invP_push flip t) = Mk.invPBool flip (evalTerm x t)
  | .var _, _ => rfl
  | .invP t, flip => by
      simp only [invP_push, evalTerm, invP_push_eval x t (!flip)]
      cases flip <;> simp [Mk.invPBool, Mk.invP_invP]
  | .meet u v, flip => by
      simp only [invP_push, evalNNF, evalTerm, invP_push_eval x u flip,
                 invP_push_eval x v flip, Mk.invPBool_meet]
  | .join u v, flip => by
      simp only [invP_push, evalNNF, evalTerm, invP_push_eval x u flip,
                 invP_push_eval x v flip, Mk.invPBool_join]

theorem toNNF_eval {k n : Nat} (x : Fin n → Mk k) (t : CloneTerm n) :
    evalNNF x (toNNF t) = evalTerm x t :=
  invP_push_eval x t false

theorem invP_push_leafCount {n : Nat} :
    (t : CloneTerm n) → (flip : Bool) → nnfLeafCount (invP_push flip t) = leafCount t
  | .var _, _ => rfl
  | .invP t, flip => invP_push_leafCount t (!flip)
  | .meet u v, flip => by
      simp only [invP_push, nnfLeafCount, leafCount,
                 invP_push_leafCount u flip, invP_push_leafCount v flip]
  | .join u v, flip => by
      simp only [invP_push, nnfLeafCount, leafCount,
                 invP_push_leafCount u flip, invP_push_leafCount v flip]

theorem toNNF_leafCount {n : Nat} (t : CloneTerm n) : nnfLeafCount (toNNF t) = leafCount t :=
  invP_push_leafCount t false

/-! ### 2. Subcarrier confinement at canonical representative `g.rep` -/

/-- Every non-fixed atom produced at `g.rep` has orbit index `< g.blocks`. -/
def InRgExt {k n : Nat} (g : Cell k n) : Mk k → Prop
  | .bot      => True
  | .top      => True
  | .neut     => True
  | .atom o _ => o.val < g.blocks

theorem evalNNF_rep_inRgExt {k n : Nat} (g : Cell k n) :
    (s : NNFTerm n) → InRgExt g (evalNNF (embed g.rep) s)
  | .lit i f => by
      simp only [evalNNF, embed]
      cases hri : g.rep i with
      | none => cases f <;> trivial
      | some ob =>
          simp only [embedAtom, Mk.invPBool_atom, InRgExt]
          exact g.orbit_lt_blocks i ob.1 ob.2 hri
  | .meet u v => by
      have hu := evalNNF_rep_inRgExt g u
      have hv := evalNNF_rep_inRgExt g v
      simp only [evalNNF]
      cases h : Mk.meet (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v) with
      | bot | top | neut => trivial
      | atom o b =>
          have hca : Mk.isCarrierAtom (Mk.meet (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) := by
            rw [h]; trivial
          rcases Mk.meet_atom_cases _ _ hca with h1 | h2
          · rw [← h1, h] at hu; exact hu
          · rw [← h2, h] at hv; exact hv
  | .join u v => by
      have hu := evalNNF_rep_inRgExt g u
      have hv := evalNNF_rep_inRgExt g v
      simp only [evalNNF]
      cases h : Mk.join (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v) with
      | bot | top | neut => trivial
      | atom o b =>
          have hca : Mk.isCarrierAtom (Mk.join (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) := by
            rw [h]; trivial
          rcases Mk.join_atom_cases _ _ hca with h1 | h2
          · rw [← h1, h] at hu; exact hu
          · rw [← h2, h] at hv; exact hv

/-- Helper shorthand for the evaluation of an NNF term at `g.rep`. -/
abbrev valR {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Mk k :=
  evalNNF (embed g.rep) s

/-! ### 3. Binary-node event classifiers and counters -/

/-- Generic additive binary-node counter indexed by child values `(valR g u, valR g v)`. -/
def countNodes {k n : Nat} (g : Cell k n) (w : Mk k → Mk k → Nat) : NNFTerm n → Nat
  | .lit _ _  => 0
  | .meet u v => countNodes g w u + countNodes g w v + w (valR g u) (valR g v)
  | .join u v => countNodes g w u + countNodes g w v + w (valR g u) (valR g v)

def isABPair {k : Nat} : Mk k → Mk k → Bool
  | .neut, .neut => true
  | _, _ => false

def isAClsPair {k : Nat} (i : Nat) : Mk k → Mk k → Bool
  | .atom o1 s1, .atom o2 s2 => decide (o1.val = i ∧ o2.val = i ∧ s1 = s2)
  | _, _ => false

def isDIntPair {k : Nat} (i : Nat) : Mk k → Mk k → Bool
  | .atom o1 s1, .atom o2 s2 => decide (o1.val = i ∧ o2.val = i ∧ s1 ≠ s2)
  | _, _ => false

def isEClsPair {k : Nat} (i : Nat) : Mk k → Mk k → Bool
  | .neut, .atom o _ => decide (o.val = i)
  | .atom o _, .neut => decide (o.val = i)
  | _, _ => false

def isEBPair {k : Nat} : Mk k → Mk k → Bool
  | .neut, .atom _ _ => true
  | .atom _ _, .neut => true
  | _, _ => false

/-- Cross-class pair: `flip = false` for `d_{i,j}^+` (same sign), `true` for `d_{i,j}^-` (opposite). -/
def isDCrossPair {k : Nat} (i j : Nat) (flip : Bool) : Mk k → Mk k → Bool
  | .atom o1 s1, .atom o2 s2 =>
      decide (((o1.val = i ∧ o2.val = j) ∨ (o1.val = j ∧ o2.val = i)) ∧ xor s1 s2 = flip)
  | _, _ => false

def indNat (b : Bool) : Nat := if b then 1 else 0

def aB {k n : Nat} (g : Cell k n) : NNFTerm n → Nat :=
  countNodes g (fun u v => indNat (isABPair u v))

def aCls {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : NNFTerm n → Nat :=
  countNodes g (fun u v => indNat (isAClsPair i.val u v))

def dInt {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : NNFTerm n → Nat :=
  countNodes g (fun u v => indNat (isDIntPair i.val u v))

def eCls {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : NNFTerm n → Nat :=
  countNodes g (fun u v => indNat (isEClsPair i.val u v))

def eB {k n : Nat} (g : Cell k n) : NNFTerm n → Nat :=
  countNodes g (fun u v => indNat (isEBPair u v))

def dCross {k n : Nat} (g : Cell k n) (i j : Fin g.blocks) (flip : Bool) : NNFTerm n → Nat :=
  countNodes g (fun u v => indNat (isDCrossPair i.val j.val flip u v))

def dCrossPos {k n : Nat} (g : Cell k n) (i j : Fin g.blocks) : NNFTerm n → Nat :=
  dCross g i j false

def dCrossNeg {k n : Nat} (g : Cell k n) (i j : Fin g.blocks) : NNFTerm n → Nat :=
  dCross g i j true

def dCls {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) : Nat :=
  dInt g i s + eCls g i s

def bInt {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) : Nat :=
  aCls g i s + 2 * dInt g i s

def bCls {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) : Nat :=
  aCls g i s + 2 * dCls g i s

def bB {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Nat :=
  aB g s + 2 * eB g s

def activeBlocks {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Nat :=
  (List.finRange g.blocks).countP (fun i => decide (1 ≤ eCls g i s))

theorem bInt_le_bCls {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) :
    bInt g i s ≤ bCls g i s := by
  unfold bInt bCls dCls; omega

theorem bCls_eq {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) :
    bCls g i s = bInt g i s + 2 * eCls g i s := by
  unfold bCls bInt dCls; omega

theorem sum_eCls_eq_eB {k n : Nat} (g : Cell k n) :
    (s : NNFTerm n) → sumNat (fun i => eCls g i s) (List.finRange g.blocks) = eB g s
  | .lit _ _ => by simp [eCls, eB, countNodes, sumNat_const]
  | .meet u v => by
      simp only [eCls, eB, countNodes, sumNat_add]
      have ih1 := sum_eCls_eq_eB g u
      have ih2 := sum_eCls_eq_eB g v
      unfold eCls eB at ih1 ih2; rw [ih1, ih2]; congr 1
      have hu := evalNNF_rep_inRgExt g u; have hv := evalNNF_rep_inRgExt g v
      exact pair_eCls_sum g _ _ hu hv
  | .join u v => by
      simp only [eCls, eB, countNodes, sumNat_add]
      have ih1 := sum_eCls_eq_eB g u
      have ih2 := sum_eCls_eq_eB g v
      unfold eCls eB at ih1 ih2; rw [ih1, ih2]; congr 1
      have hu := evalNNF_rep_inRgExt g u; have hv := evalNNF_rep_inRgExt g v
      exact pair_eCls_sum g _ _ hu hv
where
  pair_eCls_sum {k n : Nat} (g : Cell k n) (u v : Mk k) (hu : InRgExt g u) (hv : InRgExt g v) :
      sumNat (fun i : Fin g.blocks => indNat (isEClsPair i.val u v)) (List.finRange g.blocks) =
      indNat (isEBPair u v) := by
    have fin_ind : ∀ (m : Nat) (hm : m < g.blocks),
        sumNat (fun i : Fin g.blocks => indNat (decide (m = i.val))) (List.finRange g.blocks) = 1 := by
      intro m hm
      rw [sumNat_congr _ (fun i : Fin g.blocks => if i = ⟨m, hm⟩ then 1 else 0) _ (fun i _ => by
        simp only [indNat]; by_cases h : i = ⟨m, hm⟩
        · subst h; simp
        · have hne : m ≠ i.val := fun he => h (Fin.ext he.symm)
          simp [h, hne])]
      rw [sumNat_ite_eq ⟨m, hm⟩ 1 _ (List.nodup_finRange _), if_pos (List.mem_finRange _)]
    cases u with
    | bot | top => simp [isEClsPair, isEBPair, indNat, sumNat_const]
    | neut =>
        cases v with
        | bot | top | neut => simp [isEClsPair, isEBPair, indNat, sumNat_const]
        | atom o _ => exact fin_ind o.val hv
    | atom o _ =>
        cases v with
        | bot | top | atom _ _ => simp [isEClsPair, isEBPair, indNat, sumNat_const]
        | neut => exact fin_ind o.val hu

theorem activeBlocks_le_blocks {k n : Nat} (g : Cell k n) (s : NNFTerm n) :
    activeBlocks g s ≤ g.blocks := by
  unfold activeBlocks
  exact Nat.le_trans (List.countP_le_length) (by rw [List.length_finRange]; exact Nat.le_refl _)

theorem activeBlocks_le_eB {k n : Nat} (g : Cell k n) (s : NNFTerm n) :
    activeBlocks g s ≤ eB g s := by
  rw [← sum_eCls_eq_eB g s, activeBlocks, countP_eq_sumNat]
  apply sumNat_le; intro i _
  by_cases h : 1 ≤ eCls g i s <;> simp [h]

theorem eCls_b1_eq_eB {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) (s : NNFTerm n) :
    eCls g ⟨0, g.hblocks_pos⟩ s = eB g s := by
  rw [← sum_eCls_eq_eB g s]
  cases g with
  | mk rep blocks hpos hrgs =>
      dsimp only at hb ⊢; subst hb; simp [List.finRange, sumNat]

/-! ### 4. Proposition 3.1: Fundamental Leaf Accounting -/

private def nodeWeight {k n : Nat} (g : Cell k n) (u v : Mk k) : Nat :=
  indNat (isABPair u v) +
  sumNat (fun i : Fin g.blocks =>
    indNat (isAClsPair i.val u v) + 2 * (indNat (isDIntPair i.val u v) + indNat (isEClsPair i.val u v)))
    (List.finRange g.blocks) +
  2 * sumNat (fun p : Fin g.blocks × Fin g.blocks =>
    indNat (isDCrossPair p.1.val p.2.val false u v) +
    indNat (isDCrossPair p.1.val p.2.val true u v))
    (allPairs (List.finRange g.blocks))

private theorem nodeWeight_le {k n : Nat} (g : Cell k n) (u v : Mk k)
    (hu : InRgExt g u) (hv : InRgExt g v) :
    nodeWeight g u v + indNat (Mk.isCarrierAtomBool (Mk.meet u v)) ≤
      indNat u.isCarrierAtomBool + indNat v.isCarrierAtomBool ∧
    nodeWeight g u v + indNat (Mk.isCarrierAtomBool (Mk.join u v)) ≤
      indNat u.isCarrierAtomBool + indNat v.isCarrierAtomBool := by
  have hfin1 : ∀ (c : Fin g.blocks),
      sumNat (fun i : Fin g.blocks => if i.val = c.val then 1 else 0) (List.finRange g.blocks) = 1 := by
    intro c
    rw [sumNat_congr _ (fun i : Fin g.blocks => if i = c then 1 else 0) _ (fun i _ => by
      by_cases h : i = c
      · subst h; simp
      · have hne : i.val ≠ c.val := fun he => h (Fin.ext he)
        simp [h, hne])]
    rw [sumNat_ite_eq c 1 _ (List.nodup_finRange _), if_pos (List.mem_finRange _)]
  have hpair1 : ∀ (a b : Fin g.blocks), a.val < b.val →
      sumNat (fun p : Fin g.blocks × Fin g.blocks =>
        if (a.val = p.1.val ∧ b.val = p.2.val) ∨ (a.val = p.2.val ∧ b.val = p.1.val) then 1 else 0)
        (allPairs (List.finRange g.blocks)) = 1 := by
    intro a b hab
    have hnd := allPairs_nodup_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks)
    have hmem := mem_allPairs_of_lt (List.finRange g.blocks) (finRange_pairwise g.blocks)
      (List.mem_finRange a) (List.mem_finRange b) hab
    rw [sumNat_congr _ (fun p : Fin g.blocks × Fin g.blocks => if p = (a, b) then 1 else 0) _ (fun p hp => by
      have hplt := allPairs_lt_of_pairwise (List.finRange g.blocks) (finRange_pairwise g.blocks) hp
      by_cases h : p = (a, b)
      · subst h; simp
      · have hf : ¬ ((a.val = p.1.val ∧ b.val = p.2.val) ∨ (a.val = p.2.val ∧ b.val = p.1.val)) := by
          intro hor; rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
          · omega
        simp [h, hf])]
    rw [sumNat_ite_eq (a, b) 1 _ hnd, if_pos hmem]
  have hw_eq : nodeWeight g u v =
      if u.isCarrierAtomBool && v.isCarrierAtomBool then (if u = v then 1 else 2) else 0 := by
    unfold nodeWeight
    cases u with
    | bot | top => simp [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat, sumNat_const, Mk.isCarrierAtomBool]
    | neut =>
        cases v with
        | bot | top => simp [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat, sumNat_const, Mk.isCarrierAtomBool]
        | neut => simp [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat, sumNat_const, Mk.isCarrierAtomBool]
        | atom o s =>
            simp only [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat,
                       Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero, sumNat_const,
                       Nat.zero_mul, Nat.mul_zero, Mk.isCarrierAtomBool, Bool.and_self, ite_true]
            have hne : (Mk.neut : Mk k) ≠ .atom o s := fun h => by cases h
            simp only [hne, ite_false]
            rw [sumNat_mul_left]
            have hc : sumNat (fun i : Fin g.blocks => if decide (o.val = i.val) = true then 1 else 0)
                (List.finRange g.blocks) = 1 := by
              refine Eq.trans ?_ (hfin1 ⟨o.val, hv⟩)
              apply sumNat_congr; intro i _; dsimp only
              by_cases h : i.val = o.val
              · simp [h]
              · have h' : o.val ≠ i.val := fun e => h e.symm; simp [h, h']
            simpa [Nat.mul_one] using congrArg (2 * ·) hc
    | atom o1 s1 =>
        cases v with
        | bot | top => simp [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat, sumNat_const, Mk.isCarrierAtomBool]
        | neut =>
            simp only [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat,
                       Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero, sumNat_const,
                       Nat.zero_mul, Nat.mul_zero, Mk.isCarrierAtomBool, Bool.and_self, ite_true]
            have hne : (Mk.atom o1 s1 : Mk k) ≠ .neut := fun h => by cases h
            simp only [hne, ite_false]
            rw [sumNat_mul_left]
            have hc : sumNat (fun i : Fin g.blocks => if decide (o1.val = i.val) = true then 1 else 0)
                (List.finRange g.blocks) = 1 := by
              refine Eq.trans ?_ (hfin1 ⟨o1.val, hu⟩)
              apply sumNat_congr; intro i _; dsimp only
              by_cases h : i.val = o1.val
              · simp [h]
              · have h' : o1.val ≠ i.val := fun e => h e.symm; simp [h, h']
            simpa [Nat.mul_one] using congrArg (2 * ·) hc
        | atom o2 s2 =>
            simp only [isABPair, isAClsPair, isDIntPair, isEClsPair, isDCrossPair, indNat,
                       Bool.false_eq_true, ite_false, Nat.zero_add, Nat.add_zero,
                       Mk.isCarrierAtomBool, Bool.and_self, ite_true]
            by_cases ho : o1.val = o2.val
            · have hoeq : o1 = o2 := Fin.ext ho
              subst hoeq
              have hcross0 : ∀ p ∈ allPairs (List.finRange g.blocks),
                  (if decide (((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) ∧ xor s1 s2 = false) = true then 1 else 0) +
                  (if decide (((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) ∧ xor s1 s2 = true) = true then 1 else 0) = 0 := by
                intro p hp
                have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise g.blocks) hp
                have hnp : ¬ ((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) := by omega
                simp [hnp]
              have hcz : sumNat (fun p : Fin g.blocks × Fin g.blocks =>
                  (if decide (((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) ∧ xor s1 s2 = false) = true then 1 else 0) +
                  (if decide (((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) ∧ xor s1 s2 = true) = true then 1 else 0))
                  (allPairs (List.finRange g.blocks)) = 0 :=
                (sumNat_eq_zero_iff _ _).mpr hcross0
              have hcz2 : 2 * sumNat (fun p : Fin g.blocks × Fin g.blocks =>
                  (if decide (((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) ∧ xor s1 s2 = false) = true then 1 else 0) +
                  (if decide (((o1.val = p.1.val ∧ o1.val = p.2.val) ∨ (o1.val = p.2.val ∧ o1.val = p.1.val)) ∧ xor s1 s2 = true) = true then 1 else 0))
                  (allPairs (List.finRange g.blocks)) = 0 := by rw [hcz]
              simp only [decide_eq_true_eq] at hcz2 ⊢
              rw [hcz2, Nat.add_zero]
              by_cases hs : s1 = s2
              · subst hs
                simp only [ite_true]
                refine Eq.trans ?_ (hfin1 ⟨o1.val, hu⟩)
                apply sumNat_congr; intro i _; dsimp only
                by_cases h : i.val = o1.val
                · simp [h]
                · have h' : o1.val ≠ i.val := fun e => h e.symm; simp [h, h']
              · have hne : Mk.atom o1 s1 ≠ Mk.atom o1 s2 := fun h => hs (by injection h)
                simp only [hne, ite_false]
                have hdiag : sumNat (fun i : Fin g.blocks =>
                    (if o1.val = i.val ∧ o1.val = i.val ∧ s1 = s2 then 1 else 0) +
                    2 * (if o1.val = i.val ∧ o1.val = i.val ∧ s1 ≠ s2 then 1 else 0))
                    (List.finRange g.blocks) =
                  sumNat (fun i : Fin g.blocks => 2 * (if i.val = (⟨o1.val, hu⟩ : Fin g.blocks).val then 1 else 0))
                    (List.finRange g.blocks) := by
                  apply sumNat_congr; intro i _; dsimp only
                  by_cases h : i.val = o1.val
                  · simp [h, hs]
                  · have h' : o1.val ≠ i.val := fun e => h e.symm; simp [h, h', hs]
                rw [hdiag, sumNat_mul_left, hfin1 ⟨o1.val, hu⟩]
            · have hne : Mk.atom o1 s1 ≠ Mk.atom o2 s2 := fun h => ho (by injection h with h1; exact congrArg Fin.val h1)
              simp only [hne, ite_false, decide_eq_true_eq]
              have hdz : sumNat (fun i : Fin g.blocks =>
                  (if o1.val = i.val ∧ o2.val = i.val ∧ s1 = s2 then 1 else 0) +
                  2 * (if o1.val = i.val ∧ o2.val = i.val ∧ s1 ≠ s2 then 1 else 0))
                  (List.finRange g.blocks) = 0 := by
                rw [sumNat_eq_zero_iff]; intro i _
                by_cases h1 : o1.val = i.val <;> by_cases h2 : o2.val = i.val <;> simp_all
              rw [hdz, Nat.zero_add]
              have hcr : sumNat (fun p : Fin g.blocks × Fin g.blocks =>
                  (if ((o1.val = p.1.val ∧ o2.val = p.2.val) ∨ (o1.val = p.2.val ∧ o2.val = p.1.val)) ∧ xor s1 s2 = false then 1 else 0) +
                  (if ((o1.val = p.1.val ∧ o2.val = p.2.val) ∨ (o1.val = p.2.val ∧ o2.val = p.1.val)) ∧ xor s1 s2 = true then 1 else 0))
                  (allPairs (List.finRange g.blocks)) =
                sumNat (fun p : Fin g.blocks × Fin g.blocks =>
                  if (o1.val = p.1.val ∧ o2.val = p.2.val) ∨ (o1.val = p.2.val ∧ o2.val = p.1.val) then 1 else 0)
                  (allPairs (List.finRange g.blocks)) := by
                apply sumNat_congr; intro p _
                cases xor s1 s2 <;> by_cases hp : (o1.val = p.1.val ∧ o2.val = p.2.val) ∨ (o1.val = p.2.val ∧ o2.val = p.1.val) <;> simp [hp]
              rw [hcr]
              by_cases hlt : o1.val < o2.val
              · rw [hpair1 ⟨o1.val, hu⟩ ⟨o2.val, hv⟩ hlt]
              · have hgt : o2.val < o1.val := by omega
                have hsw : sumNat (fun p : Fin g.blocks × Fin g.blocks =>
                    if (o1.val = p.1.val ∧ o2.val = p.2.val) ∨ (o1.val = p.2.val ∧ o2.val = p.1.val) then 1 else 0)
                    (allPairs (List.finRange g.blocks)) =
                  sumNat (fun p : Fin g.blocks × Fin g.blocks =>
                    if (o2.val = p.1.val ∧ o1.val = p.2.val) ∨ (o2.val = p.2.val ∧ o1.val = p.1.val) then 1 else 0)
                    (allPairs (List.finRange g.blocks)) := by
                  apply sumNat_congr; intro p _
                  have heq_p : ((o1.val = p.1.val ∧ o2.val = p.2.val) ∨ (o1.val = p.2.val ∧ o2.val = p.1.val)) ↔
                      ((o2.val = p.1.val ∧ o1.val = p.2.val) ∨ (o2.val = p.2.val ∧ o1.val = p.1.val)) :=
                    ⟨fun h => match h with | Or.inl ⟨a, b⟩ => Or.inr ⟨b, a⟩ | Or.inr ⟨a, b⟩ => Or.inl ⟨b, a⟩,
                     fun h => match h with | Or.inl ⟨a, b⟩ => Or.inr ⟨b, a⟩ | Or.inr ⟨a, b⟩ => Or.inl ⟨b, a⟩⟩
                  simp [heq_p]
                rw [hsw, hpair1 ⟨o2.val, hv⟩ ⟨o1.val, hu⟩ hgt]
  rw [hw_eq]
  have hmk_le : ∀ (a b : Mk k),
      (if a.isCarrierAtomBool && b.isCarrierAtomBool then (if a = b then 1 else 2) else 0) +
        indNat (Mk.meet a b).isCarrierAtomBool ≤ indNat a.isCarrierAtomBool + indNat b.isCarrierAtomBool ∧
      (if a.isCarrierAtomBool && b.isCarrierAtomBool then (if a = b then 1 else 2) else 0) +
        indNat (Mk.join a b).isCarrierAtomBool ≤ indNat a.isCarrierAtomBool + indNat b.isCarrierAtomBool := by
    intro a b
    cases a with
    | bot => cases b <;> exact ⟨Nat.zero_le _, by simp [Mk.join_bot_left, Mk.isCarrierAtomBool, indNat]⟩
    | top => cases b <;> exact ⟨by simp [Mk.meet_top_left, Mk.isCarrierAtomBool, indNat], Nat.zero_le _⟩
    | neut =>
        cases b with
        | bot => exact ⟨Nat.zero_le _, by simp [Mk.join_bot_right, Mk.isCarrierAtomBool, indNat]⟩
        | top => exact ⟨by simp [Mk.meet_top_right, Mk.isCarrierAtomBool, indNat], Nat.zero_le _⟩
        | neut => exact ⟨by simp [Mk.meet_self, Mk.isCarrierAtomBool, indNat], by simp [Mk.join_self, Mk.isCarrierAtomBool, indNat]⟩
        | atom o s =>
            have hne : (Mk.neut : Mk k) ≠ .atom o s := fun h => by cases h
            rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial hne,
                Mk.join_ne_atoms .neut (.atom o s) trivial trivial hne]
            simp only [Mk.isCarrierAtomBool, Bool.and_self, Bool.false_eq_true, ite_true, hne, ite_false, indNat]
            exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | atom o1 s1 =>
        cases b with
        | bot | top =>
            simp only [Mk.meet_bot_right, Mk.meet_top_right, Mk.join_bot_right, Mk.join_top_right,
              Mk.isCarrierAtomBool, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, indNat]
            exact ⟨by simp, by simp⟩
        | neut =>
            have hne : (Mk.atom o1 s1 : Mk k) ≠ .neut := fun h => by cases h
            rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial hne,
                Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial hne]
            simp only [Mk.isCarrierAtomBool, Bool.and_self, Bool.false_eq_true, ite_true, hne, ite_false, indNat]
            exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        | atom o2 s2 =>
            by_cases h : Mk.atom o1 s1 = Mk.atom o2 s2
            · rw [h, Mk.meet_self, Mk.join_self]
              simp only [Mk.isCarrierAtomBool, Bool.and_self, ite_true, indNat]
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
            · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial h,
                  Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial h]
              simp only [Mk.isCarrierAtomBool, Bool.and_self, Bool.false_eq_true, ite_true, h, ite_false, indNat]
              exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  exact hmk_le u v

/-- **Proposition 3.1 (Fundamental Leaf Accounting)**. -/
theorem leafCount_accounting {k n : Nat} (g : Cell k n) :
    (s : NNFTerm n) →
    aB g s +
    sumNat (fun i => bCls g i s) (List.finRange g.blocks) +
    2 * sumNat (fun p => dCrossPos g p.1 p.2 s + dCrossNeg g p.1 p.2 s)
      (allPairs (List.finRange g.blocks)) +
    indNat (valR g s).isCarrierAtomBool ≤ nnfLeafCount s
  | .lit i f => by
      simp only [aB, bCls, aCls, dCls, dInt, eCls, dCrossPos, dCrossNeg, dCross, countNodes,
                 nnfLeafCount, sumNat_const, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      cases (valR g (.lit i f)).isCarrierAtomBool <;> simp [indNat]
  | .meet u v => by
      have ih1 := leafCount_accounting g u
      have ih2 := leafCount_accounting g v
      have hw := (nodeWeight_le g (valR g u) (valR g v) (evalNNF_rep_inRgExt g u) (evalNNF_rep_inRgExt g v)).1
      unfold nodeWeight at hw
      simp only [aB, bCls, aCls, dCls, dInt, eCls, dCrossPos, dCrossNeg, dCross, countNodes,
                 nnfLeafCount, valR, evalNNF] at ih1 ih2 ⊢
      have hs1 : sumNat (fun i : Fin g.blocks =>
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) u +
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) v +
          indNat (isAClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          2 * (countNodes g (fun x y => indNat (isDIntPair i.val x y)) u +
               countNodes g (fun x y => indNat (isDIntPair i.val x y)) v +
               indNat (isDIntPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
               (countNodes g (fun x y => indNat (isEClsPair i.val x y)) u +
                countNodes g (fun x y => indNat (isEClsPair i.val x y)) v +
                indNat (isEClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)))))
          (List.finRange g.blocks) =
        sumNat (fun i : Fin g.blocks =>
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) u +
          2 * (countNodes g (fun x y => indNat (isDIntPair i.val x y)) u +
               countNodes g (fun x y => indNat (isEClsPair i.val x y)) u)) (List.finRange g.blocks) +
        sumNat (fun i : Fin g.blocks =>
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) v +
          2 * (countNodes g (fun x y => indNat (isDIntPair i.val x y)) v +
               countNodes g (fun x y => indNat (isEClsPair i.val x y)) v)) (List.finRange g.blocks) +
        sumNat (fun i : Fin g.blocks =>
          indNat (isAClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          2 * (indNat (isDIntPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
               indNat (isEClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v))))
          (List.finRange g.blocks) := by
        rw [← sumNat_add, ← sumNat_add]; apply sumNat_congr; intro _ _; omega
      have hs2 : sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) u +
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) v +
          indNat (isDCrossPair p.1.val p.2.val false (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          (countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) u +
           countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) v +
           indNat (isDCrossPair p.1.val p.2.val true (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v))))
          (allPairs (List.finRange g.blocks)) =
        sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) u +
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) u)
          (allPairs (List.finRange g.blocks)) +
        sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) v +
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) v)
          (allPairs (List.finRange g.blocks)) +
        sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          indNat (isDCrossPair p.1.val p.2.val false (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          indNat (isDCrossPair p.1.val p.2.val true (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)))
          (allPairs (List.finRange g.blocks)) := by
        rw [← sumNat_add, ← sumNat_add]; apply sumNat_congr; intro _ _; omega
      rw [hs1, hs2]; dsimp only [valR] at hw; omega
  | .join u v => by
      have ih1 := leafCount_accounting g u
      have ih2 := leafCount_accounting g v
      have hw := (nodeWeight_le g (valR g u) (valR g v) (evalNNF_rep_inRgExt g u) (evalNNF_rep_inRgExt g v)).2
      unfold nodeWeight at hw
      simp only [aB, bCls, aCls, dCls, dInt, eCls, dCrossPos, dCrossNeg, dCross, countNodes,
                 nnfLeafCount, valR, evalNNF] at ih1 ih2 ⊢
      have hs1 : sumNat (fun i : Fin g.blocks =>
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) u +
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) v +
          indNat (isAClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          2 * (countNodes g (fun x y => indNat (isDIntPair i.val x y)) u +
               countNodes g (fun x y => indNat (isDIntPair i.val x y)) v +
               indNat (isDIntPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
               (countNodes g (fun x y => indNat (isEClsPair i.val x y)) u +
                countNodes g (fun x y => indNat (isEClsPair i.val x y)) v +
                indNat (isEClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)))))
          (List.finRange g.blocks) =
        sumNat (fun i : Fin g.blocks =>
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) u +
          2 * (countNodes g (fun x y => indNat (isDIntPair i.val x y)) u +
               countNodes g (fun x y => indNat (isEClsPair i.val x y)) u)) (List.finRange g.blocks) +
        sumNat (fun i : Fin g.blocks =>
          countNodes g (fun x y => indNat (isAClsPair i.val x y)) v +
          2 * (countNodes g (fun x y => indNat (isDIntPair i.val x y)) v +
               countNodes g (fun x y => indNat (isEClsPair i.val x y)) v)) (List.finRange g.blocks) +
        sumNat (fun i : Fin g.blocks =>
          indNat (isAClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          2 * (indNat (isDIntPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
               indNat (isEClsPair i.val (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v))))
          (List.finRange g.blocks) := by
        rw [← sumNat_add, ← sumNat_add]; apply sumNat_congr; intro _ _; omega
      have hs2 : sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) u +
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) v +
          indNat (isDCrossPair p.1.val p.2.val false (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          (countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) u +
           countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) v +
           indNat (isDCrossPair p.1.val p.2.val true (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v))))
          (allPairs (List.finRange g.blocks)) =
        sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) u +
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) u)
          (allPairs (List.finRange g.blocks)) +
        sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val false x y)) v +
          countNodes g (fun x y => indNat (isDCrossPair p.1.val p.2.val true x y)) v)
          (allPairs (List.finRange g.blocks)) +
        sumNat (fun p : Fin g.blocks × Fin g.blocks =>
          indNat (isDCrossPair p.1.val p.2.val false (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)) +
          indNat (isDCrossPair p.1.val p.2.val true (evalNNF (embed g.rep) u) (evalNNF (embed g.rep) v)))
          (allPairs (List.finRange g.blocks)) := by
        rw [← sumNat_add, ← sumNat_add]; apply sumNat_congr; intro _ _; omega
      rw [hs1, hs2]; dsimp only [valR] at hw; omega

/-! ### 5. Proposition 3.2: Cross-Class Clashes -/

def mergeAtomMap {k : Nat} (oi oj : Fin k) (flip : Bool) : RAtom k → RAtom k
  | none => none
  | some (o, s) => if o = oi then some (oj, xor s flip) else some (o, s)

def mergeMkMap {k : Nat} (oi oj : Fin k) (flip : Bool) : Mk k → Mk k
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => if o = oi then .atom oj (xor s flip) else .atom o s

theorem mergeMkMap_invPBool {k : Nat} (oi oj : Fin k) (flip f : Bool) (u : Mk k) :
    mergeMkMap oi oj flip (Mk.invPBool f u) = Mk.invPBool f (mergeMkMap oi oj flip u) := by
  cases u with
  | bot | top | neut => cases f <;> rfl
  | atom o s =>
      simp only [Mk.invPBool_atom, mergeMkMap]
      by_cases h : o = oi
      · simp only [h, ite_true, Mk.invPBool_atom]
        cases f <;> cases s <;> cases flip <;> rfl
      · simp [h, Mk.invPBool_atom]

theorem mergeMkMap_embedAtom {k : Nat} (oi oj : Fin k) (flip : Bool) (a : RAtom k) :
    mergeMkMap oi oj flip (embedAtom a) = embedAtom (mergeAtomMap oi oj flip a) := by
  cases a with
  | none => rfl
  | some ob =>
      simp only [embedAtom, mergeMkMap, mergeAtomMap]
      by_cases h : ob.1 = oi <;> simp [h]

theorem mergeMkMap_defect_meet {k : Nat} {oi oj : Fin k} (hne : oi ≠ oj) (flip : Bool)
    (u v : Mk k) :
    hasseDist (mergeMkMap oi oj flip (Mk.meet u v))
              (Mk.meet (mergeMkMap oi oj flip u) (mergeMkMap oi oj flip v)) ≤
      indNat (isDCrossPair oi.val oj.val flip u v) := by
  cases u with
  | bot => simp [Mk.meet_bot_left, mergeMkMap, hasseDist_refl]
  | top => simp [Mk.meet_top_left, mergeMkMap, hasseDist_refl]
  | neut =>
      cases v with
      | bot => simp [Mk.meet_bot_right, mergeMkMap, hasseDist_refl]
      | top => simp [Mk.meet_top_right, mergeMkMap, hasseDist_refl]
      | neut => simp [Mk.meet_self, mergeMkMap, hasseDist_refl]
      | atom o s =>
          simp only [mergeMkMap, isDCrossPair, indNat]
          rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          by_cases h : o = oi
          · simp only [h, ite_true]
            rw [Mk.meet_ne_atoms .neut (.atom oj _) trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
          · simp only [h, ite_false]
            rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
  | atom o1 s1 =>
      cases v with
      | bot => simp [Mk.meet_bot_right, mergeMkMap, hasseDist_refl]
      | top => simp [Mk.meet_top_right, mergeMkMap, hasseDist_refl]
      | neut =>
          rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          by_cases h : o1 = oi
          · simp only [h, ite_true]
            rw [Mk.meet_ne_atoms (.atom oj _) .neut trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
          · simp only [h, ite_false]
            rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
      | atom o2 s2 =>
          by_cases heq : Mk.atom o1 s1 = Mk.atom o2 s2
          · rw [heq, Mk.meet_self, Mk.meet_self, hasseDist_refl]; exact Nat.zero_le _
          · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq]
            simp only [mergeMkMap, isDCrossPair, indNat]
            by_cases h1 : o1 = oi <;> by_cases h2 : o2 = oi <;> simp only [h1, h2, ite_true, ite_false]
            · subst h1; subst h2
              have hs : s1 ≠ s2 := fun h => heq (by rw [h])
              have hs' : xor s1 flip ≠ xor s2 flip := by
                cases s1 <;> cases s2 <;> cases flip <;> simp_all
              rw [Mk.meet_ne_atoms (.atom oj (xor s1 flip)) (.atom oj (xor s2 flip)) trivial trivial
                (fun h => hs' (by injection h)), hasseDist_refl]
              exact Nat.zero_le _
            · subst h1
              by_cases hc : Mk.atom oj (xor s1 flip) = Mk.atom o2 s2
              · injection hc with ho hs
                have hx : xor s1 s2 = flip := by revert hs; cases s1 <;> cases s2 <;> cases flip <;> decide
                rw [← ho, hs, Mk.meet_self]
                simp only [← ho, hx, and_self, true_or, decide_true, ite_true, hasseDist, Mk.isCarrierAtomBool]
                simp
              · rw [Mk.meet_ne_atoms (.atom oj (xor s1 flip)) (.atom o2 s2) trivial trivial hc, hasseDist_refl]; exact Nat.zero_le _
            · subst h2
              by_cases hc : Mk.atom o1 s1 = Mk.atom oj (xor s2 flip)
              · injection hc with ho hs
                have hx : xor s1 s2 = flip := by revert hs; cases s1 <;> cases s2 <;> cases flip <;> decide
                rw [ho, hs, Mk.meet_self]
                have hbit : decide (xor (xor s2 flip) s2 = flip) = true := by cases s2 <;> cases flip <;> decide
                simp only [ho, hx, and_self, or_true, hbit, ite_true, hasseDist, Mk.isCarrierAtomBool, Bool.false_eq_true, ite_false]
                exact by cases s2 <;> cases flip <;> simp
              · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom oj (xor s2 flip)) trivial trivial hc, hasseDist_refl]; exact Nat.zero_le _
            · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq, hasseDist_refl]; exact Nat.zero_le _

theorem mergeMkMap_defect_join {k : Nat} {oi oj : Fin k} (hne : oi ≠ oj) (flip : Bool)
    (u v : Mk k) :
    hasseDist (mergeMkMap oi oj flip (Mk.join u v))
              (Mk.join (mergeMkMap oi oj flip u) (mergeMkMap oi oj flip v)) ≤
      indNat (isDCrossPair oi.val oj.val flip u v) := by
  cases u with
  | bot => simp [Mk.join_bot_left, mergeMkMap, hasseDist_refl]
  | top => simp [Mk.join_top_left, mergeMkMap, hasseDist_refl]
  | neut =>
      cases v with
      | bot => simp [Mk.join_bot_right, mergeMkMap, hasseDist_refl]
      | top => simp [Mk.join_top_right, mergeMkMap, hasseDist_refl]
      | neut => simp [Mk.join_self, mergeMkMap, hasseDist_refl]
      | atom o s =>
          rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          by_cases h : o = oi
          · simp only [h, ite_true]
            rw [Mk.join_ne_atoms .neut (.atom oj _) trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
          · simp only [h, ite_false]
            rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
  | atom o1 s1 =>
      cases v with
      | bot => simp [Mk.join_bot_right, mergeMkMap, hasseDist_refl]
      | top => simp [Mk.join_top_right, mergeMkMap, hasseDist_refl]
      | neut =>
          rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
          simp only [mergeMkMap]
          by_cases h : o1 = oi
          · simp only [h, ite_true]
            rw [Mk.join_ne_atoms (.atom oj _) .neut trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
          · simp only [h, ite_false]
            rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun hc => by cases hc), hasseDist_refl]
            exact Nat.zero_le _
      | atom o2 s2 =>
          by_cases heq : Mk.atom o1 s1 = Mk.atom o2 s2
          · rw [heq, Mk.join_self, Mk.join_self, hasseDist_refl]; exact Nat.zero_le _
          · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq]
            simp only [mergeMkMap, isDCrossPair, indNat]
            by_cases h1 : o1 = oi <;> by_cases h2 : o2 = oi <;> simp only [h1, h2, ite_true, ite_false]
            · subst h1; subst h2
              have hs : s1 ≠ s2 := fun h => heq (by rw [h])
              have hs' : xor s1 flip ≠ xor s2 flip := by
                cases s1 <;> cases s2 <;> cases flip <;> simp_all
              rw [Mk.join_ne_atoms (.atom oj (xor s1 flip)) (.atom oj (xor s2 flip)) trivial trivial
                (fun h => hs' (by injection h)), hasseDist_refl]
              exact Nat.zero_le _
            · subst h1
              by_cases hc : Mk.atom oj (xor s1 flip) = Mk.atom o2 s2
              · injection hc with ho hs
                have hx : xor s1 s2 = flip := by revert hs; cases s1 <;> cases s2 <;> cases flip <;> decide
                rw [← ho, hs, Mk.join_self]
                simp only [← ho, hx, and_self, true_or, decide_true, ite_true, hasseDist, Mk.isCarrierAtomBool]
                simp
              · rw [Mk.join_ne_atoms (.atom oj (xor s1 flip)) (.atom o2 s2) trivial trivial hc, hasseDist_refl]; exact Nat.zero_le _
            · subst h2
              by_cases hc : Mk.atom o1 s1 = Mk.atom oj (xor s2 flip)
              · injection hc with ho hs
                have hx : xor s1 s2 = flip := by revert hs; cases s1 <;> cases s2 <;> cases flip <;> decide
                rw [ho, hs, Mk.join_self]
                have hbit : decide (xor (xor s2 flip) s2 = flip) = true := by cases s2 <;> cases flip <;> decide
                simp only [ho, hx, and_self, or_true, hbit, ite_true, hasseDist, Mk.isCarrierAtomBool, Bool.false_eq_true, ite_false]
                exact by cases s2 <;> cases flip <;> simp
              · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom oj (xor s2 flip)) trivial trivial hc, hasseDist_refl]; exact Nat.zero_le _
            · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq, hasseDist_refl]; exact Nat.zero_le _

/-- **Proposition 3.2 (Cross-Class Clashes)**, pruned-guard form (needs only `valR = top`
    and `.bot` on non-matching non-disjoint words with all-neutral `B`-coordinates). -/
theorem dCross_ge_two_pruned {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (htop : valR g s = .top)
    (hbotAll : ∀ x : Word k n, (∀ v, g.inB v = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s = .bot)
    (i j : Fin g.blocks) (hij : i.val < j.val) (flip : Bool) :
    2 ≤ dCross g i j flip s := by
  let oi := g.blockOrbit i
  let oj := g.blockOrbit j
  have hne : oi ≠ oj := fun h => by have := congrArg Fin.val h; dsimp [oi, oj, Cell.blockOrbit] at this; omega
  let x' : Word k n := fun v => mergeAtomMap oi oj flip (g.rep v)
  have hind : ∀ u : NNFTerm n,
      hasseDist (mergeMkMap oi oj flip (valR g u)) (evalNNF (embed x') u) ≤ dCross g i j flip u := by
    intro u; induction u with
    | lit v f =>
        simp only [valR, evalNNF, embed, x', mergeMkMap_invPBool, mergeMkMap_embedAtom, hasseDist_refl]
        exact Nat.zero_le _
    | meet u1 u2 ih1 ih2 =>
        have hd := mergeMkMap_defect_meet hne flip (valR g u1) (valR g u2)
        have htri := hasseDist_triangle
          (mergeMkMap oi oj flip (Mk.meet (valR g u1) (valR g u2)))
          (Mk.meet (mergeMkMap oi oj flip (valR g u1)) (mergeMkMap oi oj flip (valR g u2)))
          (Mk.meet (evalNNF (embed x') u1) (evalNNF (embed x') u2))
        have hsub := hasseDist_subadd_meet
          (mergeMkMap oi oj flip (valR g u1)) (evalNNF (embed x') u1)
          (mergeMkMap oi oj flip (valR g u2)) (evalNNF (embed x') u2)
        simp only [dCross, countNodes] at ih1 ih2 ⊢
        simp only [valR, evalNNF]
        dsimp only [valR] at hd htri hsub ih1 ih2
        change _ ≤ _ + _ + indNat (isDCrossPair oi.val oj.val flip _ _)
        omega
    | join u1 u2 ih1 ih2 =>
        have hd := mergeMkMap_defect_join hne flip (valR g u1) (valR g u2)
        have htri := hasseDist_triangle
          (mergeMkMap oi oj flip (Mk.join (valR g u1) (valR g u2)))
          (Mk.join (mergeMkMap oi oj flip (valR g u1)) (mergeMkMap oi oj flip (valR g u2)))
          (Mk.join (evalNNF (embed x') u1) (evalNNF (embed x') u2))
        have hsub := hasseDist_subadd_join
          (mergeMkMap oi oj flip (valR g u1)) (evalNNF (embed x') u1)
          (mergeMkMap oi oj flip (valR g u2)) (evalNNF (embed x') u2)
        simp only [dCross, countNodes] at ih1 ih2 ⊢
        simp only [valR, evalNNF]
        dsimp only [valR] at hd htri hsub ih1 ih2
        change _ ≤ _ + _ + indNat (isDCrossPair oi.val oj.val flip _ _)
        omega
  have hB : ∀ v, g.inB v = true → x' v = none := fun v hv => by
    simp [x', g.embed_inB_true hv, mergeAtomMap]
  have hxi : x' (g.repCoord i) = some (oj, xor false flip) := by
    simp only [x', g.repCoord_val i, mergeAtomMap]
    change (if oi = oi then some (oj, xor false flip) else some (oi, false)) = some (oj, xor false flip)
    rw [if_pos rfl]
  have hxj : x' (g.repCoord j) = some (oj, false) := by
    simp only [x', g.repCoord_val j, mergeAtomMap]
    change (if oj = oi then some (oj, xor false flip) else some (oj, false)) = some (oj, false)
    rw [if_neg hne.symm]
  have hnm : cellOfWord x' ≠ some g :=
    not_match_of_orbit_merge g (fun h => by have := congrArg Fin.val h; omega)
      (g.repCoord_inBlock i) (g.repCoord_inBlock j) hxi hxj
  have hnd : ¬ g.disjointSupport x' :=
    not_disjoint_of_supp_some g (g.repCoord_inB_false j) (by rw [hxj]; intro h; cases h)
  have hbot : evalNNF (embed x') s = .bot := hbotAll x' hB hnm hnd
  have h := hind s
  rw [htop, hbot] at h
  exact h

/-- **Proposition 3.2 (Cross-Class Clashes)**. -/
theorem dCross_ge_two {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (i j : Fin g.blocks) (hij : i.val < j.val) (flip : Bool) :
    2 ≤ dCross g i j flip s :=
  dCross_ge_two_pruned g s (by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp)
    (fun x _ hnm hnd => by rw [hs x, if_neg hnm, if_neg hnd]) i j hij flip

theorem dCrossPos_ge_two {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (i j : Fin g.blocks) (hij : i.val < j.val) :
    2 ≤ dCrossPos g i j s :=
  dCross_ge_two g s hs i j hij false

theorem dCrossNeg_ge_two {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (i j : Fin g.blocks) (hij : i.val < j.val) :
    2 ≤ dCrossNeg g i j s :=
  dCross_ge_two g s hs i j hij true

end OddFlatGuardComplexity