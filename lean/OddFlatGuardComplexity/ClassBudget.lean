/-
  OddFlatGuardComplexity.ClassBudget — Lemma L1 (sharp class-size budget B_i)
  and Corollary L1' (reduced leaf-count lower bound `4b^2 + 2(m - b) + B_B - 2p`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.NNF

namespace OddFlatGuardComplexity

/-! ### 1. Single-coordinate and block-erased probe words -/

/-- `x^{(i, j)}`: retains `g.rep j` at coordinate `j` and sets all other entries to `e`. -/
def probeSingle {k n : Nat} (g : Cell k n) (j : Fin n) : Word k n :=
  fun v => if v = j then g.rep j else none

/-- `x^{(-i)}`: erases every coordinate in block `i` to `e` and retains `g.rep` elsewhere. -/
def probeEraseBlock {k n : Nat} (g : Cell k n) (i : Fin g.blocks) : Word k n :=
  fun v => if g.inBlock i v then none else g.rep v

/-- Count `κ_i(s) = |{j ∈ C_i : s(x^{(i,j)}) ∉ ↑e}|`. -/
def kappa {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) : Nat :=
  (g.blockList i).countP (fun j => !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) s))

private theorem kappa_meet {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (u v : NNFTerm n) :
    kappa g i (.meet u v) ≤ kappa g i u + kappa g i v := by
  unfold kappa
  have hle := countP_le_of_imp
    (fun j => !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) (.meet u v)))
    (fun j => !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) u) ||
              !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) v))
    (g.blockList i)
    (fun j _ h => by
      simp only [evalNNF, Mk.inUp_meet .neut _ _ trivial] at h
      cases hu : Mk.inUp .neut (evalNNF (embed (probeSingle g j)) u) <;>
      cases hv : Mk.inUp .neut (evalNNF (embed (probeSingle g j)) v) <;> simp_all)
  have hor := countP_or_add_and
    (fun j => !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) u))
    (fun j => !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) v))
    (g.blockList i)
  omega

private theorem kappa_join_left {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (u v : NNFTerm n) :
    kappa g i (.join u v) ≤ kappa g i u := by
  unfold kappa
  apply countP_le_of_imp; intro j _ h
  simp only [evalNNF, Bool.not_eq_true'] at h ⊢
  exact (Mk.inUp_join_false (c := .neut) trivial h).1

private theorem kappa_join_right {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (u v : NNFTerm n) :
    kappa g i (.join u v) ≤ kappa g i v := by
  unfold kappa
  apply countP_le_of_imp; intro j _ h
  simp only [evalNNF, Bool.not_eq_true'] at h ⊢
  exact (Mk.inUp_join_false (c := .neut) trivial h).2

def ClassInv {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n) : Prop :=
  let vx := valR g s
  let ve := evalNNF (embed (probeEraseBlock g i)) s
  match vx with
  | .atom o _ =>
      if o.val = i.val then
        kappa g i s ≤ bInt g i s + 1 ∧
        (ve ≠ .neut → kappa g i s + 1 ≤ bCls g i s ∧ 2 ≤ bCls g i s)
      else
        2 * kappa g i s ≤ bInt g i s ∧
        (ve ≠ vx → 2 ≤ bCls g i s)
  | .neut =>
      2 * kappa g i s ≤ bInt g i s ∧
      (ve ≠ .neut → 2 ≤ bCls g i s)
  | .top =>
      2 * kappa g i s ≤ bInt g i s ∧
      (ve ≠ .top → 2 ≤ bCls g i s) ∧
      (Mk.inUp .neut ve = false → 2 * kappa g i s + 2 ≤ bCls g i s)
  | .bot =>
      ve ≠ .bot → 2 ≤ bCls g i s

private theorem meet_step_classInv {k n : Nat} (g : Cell k n) (i : Fin g.blocks)
    (u v : NNFTerm n) (ihu : ClassInv g i u) (ihv : ClassInv g i v)
    (hu_in : InRgExt g (valR g u)) (hv_in : InRgExt g (valR g v)) :
    ClassInv g i (.meet u v) := by
  have hk := kappa_meet g i u v
  have hbi_u := bInt_le_bCls g i u
  have hbi_v := bInt_le_bCls g i v
  have hbi : bInt g i (.meet u v) = bInt g i u + bInt g i v +
      indNat (isAClsPair i.val (valR g u) (valR g v)) +
      2 * indNat (isDIntPair i.val (valR g u) (valR g v)) := by
    simp only [bInt, aCls, dInt, countNodes]; omega
  have hbc : bCls g i (.meet u v) = bCls g i u + bCls g i v +
      indNat (isAClsPair i.val (valR g u) (valR g v)) +
      2 * indNat (isDIntPair i.val (valR g u) (valR g v)) +
      2 * indNat (isEClsPair i.val (valR g u) (valR g v)) := by
    simp only [bCls, aCls, dCls, dInt, eCls, countNodes]; omega
  have hneut_meet_inUp : ∀ w : Mk k, Mk.meet .neut w ≠ .neut → Mk.inUp .neut w = false := by
    intro w hw; cases w <;> simp_all [Mk.meet, Mk.inUp]
  dsimp only [ClassInv, valR, evalNNF] at ihu ihv ⊢
  generalize huv_u : evalNNF (embed g.rep) u = ux at ihu hbi hbc hu_in ⊢
  generalize huv_v : evalNNF (embed g.rep) v = vx at ihv hbi hbc hv_in ⊢
  dsimp only [valR] at hbi hbc
  rw [huv_u, huv_v] at hbi hbc
  cases ux with
  | bot =>
      rw [Mk.meet_bot_left]; intro hne
      have : evalNNF (embed (probeEraseBlock g i)) u ≠ .bot := fun h => hne (by rw [h, Mk.meet_bot_left])
      have := ihu this; omega
  | top =>
      rw [Mk.meet_top_left]; rcases ihu with ⟨ku, htu, hup_u⟩
      cases vx with
      | bot =>
          intro hne
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .top
          · rw [h1, Mk.meet_top_left] at hne; have := ihv hne; omega
          · have := htu h1; omega
      | top =>
          rcases ihv with ⟨kv, htv, hup_v⟩
          refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
          · have hneq : ¬ (evalNNF (embed (probeEraseBlock g i)) u = .top ∧ evalNNF (embed (probeEraseBlock g i)) v = .top) :=
              fun ⟨h1, h2⟩ => hne (by rw [h1, h2, Mk.meet_self])
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .top
            · have := htv (fun h2 => hneq ⟨h1, h2⟩); omega
            · have := htu h1; omega
          · rw [Mk.inUp_meet .neut _ _ trivial] at hnf
            cases h1 : Mk.inUp .neut (evalNNF (embed (probeEraseBlock g i)) u)
            · have := hup_u h1; omega
            · rw [h1, Bool.true_and] at hnf; have := hup_v hnf; omega
      | neut =>
          rcases ihv with ⟨kv, hnv⟩
          refine ⟨by omega, fun hne => ?_⟩
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .top
          · rw [h1, Mk.meet_top_left] at hne; have := hnv hne; omega
          · have := htu h1; omega
      | atom o s =>
          by_cases ho : o.val = i.val
          · simp only [ho, ite_true] at ihv ⊢; rcases ihv with ⟨kv, hnv⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) v = .neut
            · rw [h1, Mk.meet_comm] at hne; have := hup_u (hneut_meet_inUp _ hne); exact ⟨by omega, by omega⟩
            · have := hnv h1; exact ⟨by omega, by omega⟩
          · simp only [ho, ite_false] at ihv ⊢; rcases ihv with ⟨kv, hnv⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .top
            · rw [h1, Mk.meet_top_left] at hne; have := hnv hne; omega
            · have := htu h1; omega
  | neut =>
      rcases ihu with ⟨ku, hnu⟩
      cases vx with
      | bot =>
          rw [Mk.meet_bot_right]; intro hne
          have : evalNNF (embed (probeEraseBlock g i)) v ≠ .bot := fun h => hne (by rw [h, Mk.meet_bot_right])
          have := ihv this; omega
      | top =>
          rw [Mk.meet_top_right]; rcases ihv with ⟨kv, htv, _⟩
          refine ⟨by omega, fun hne => ?_⟩
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) v = .top
          · rw [h1, Mk.meet_top_right] at hne; have := hnu hne; omega
          · have := htv h1; omega
      | neut =>
          rw [Mk.meet_self]; rcases ihv with ⟨kv, hnv⟩
          refine ⟨by omega, fun hne => ?_⟩
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
          · rw [h1] at hne
            have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .neut := fun h => hne (by rw [h, Mk.meet_self])
            have := hnv h2; omega
          · have := hnu h1; omega
      | atom o s =>
          rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
          intro hne
          by_cases ho : o.val = i.val
          · simp only [isEClsPair, indNat, ho, decide_true, ite_true] at hbc; omega
          · simp only [ho, ite_false] at ihv
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
            · rw [h1] at hne
              have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o s := fun h =>
                hne (by rw [h]; exact Mk.meet_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
              have := ihv.2 h2; omega
            · have := hnu h1; omega
  | atom o1 s1 =>
      cases vx with
      | bot =>
          rw [Mk.meet_bot_right]; intro hne
          have : evalNNF (embed (probeEraseBlock g i)) v ≠ .bot := fun h => hne (by rw [h, Mk.meet_bot_right])
          have := ihv this; omega
      | top =>
          rw [Mk.meet_top_right]; rcases ihv with ⟨kv, htv, hup_v⟩
          by_cases ho : o1.val = i.val
          · simp only [ho, ite_true] at ihu ⊢; rcases ihu with ⟨ku, hnu⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
            · rw [h1] at hne; have := hup_v (hneut_meet_inUp _ hne); exact ⟨by omega, by omega⟩
            · have := hnu h1; exact ⟨by omega, by omega⟩
          · simp only [ho, ite_false] at ihu ⊢; rcases ihu with ⟨ku, hnu⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) v = .top
            · rw [h1, Mk.meet_top_right] at hne; have := hnu hne; omega
            · have := htv h1; omega
      | neut =>
          rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
          intro hne
          by_cases ho : o1.val = i.val
          · simp only [isEClsPair, indNat, ho, decide_true, ite_true] at hbc; omega
          · simp only [ho, ite_false] at ihu
            by_cases h2 : evalNNF (embed (probeEraseBlock g i)) v = .neut
            · rw [h2] at hne
              have h1 : evalNNF (embed (probeEraseBlock g i)) u ≠ .atom o1 s1 := fun h =>
                hne (by rw [h]; exact Mk.meet_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
              have := ihu.2 h1; omega
            · have := ihv.2 h2; omega
      | atom o2 s2 =>
          by_cases heq : Mk.atom o1 s1 = Mk.atom o2 s2
          · injection heq with ho hs; subst ho; subst hs
            rw [Mk.meet_self]
            by_cases ho : o1.val = i.val
            · simp only [ho, ite_true] at ihu ihv ⊢
              simp only [isAClsPair, indNat, ho, and_self, decide_true, ite_true] at hbi hbc
              refine ⟨by omega, fun hne => ?_⟩
              by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
              · rw [h1] at hne
                have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .neut := fun h => hne (by rw [h, Mk.meet_self])
                have := ihv.2 h2; exact ⟨by omega, by omega⟩
              · have := ihu.2 h1; exact ⟨by omega, by omega⟩
            · simp only [ho, ite_false] at ihu ihv ⊢
              refine ⟨by omega, fun hne => ?_⟩
              by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .atom o1 s1
              · rw [h1] at hne
                have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o1 s1 := fun h => hne (by rw [h, Mk.meet_self])
                have := ihv.2 h2; omega
              · have := ihu.2 h1; omega
          · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq]; intro hne
            by_cases h1 : o1.val = i.val <;> by_cases h2 : o2.val = i.val
            · have hs : s1 ≠ s2 := fun h => heq (by rw [Fin.ext (h1.trans h2.symm), h])
              have hd : isDIntPair i.val (.atom o1 s1) (.atom o2 s2) = true := by simp [isDIntPair, h1, h2, hs]
              simp only [hd, indNat, ite_true] at hbc; omega
            · simp only [h1, ite_true] at ihu; simp only [h2, ite_false] at ihv
              by_cases hu : evalNNF (embed (probeEraseBlock g i)) u = .neut
              · rw [hu] at hne
                have hv : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o2 s2 := fun h =>
                  hne (by rw [h]; exact Mk.meet_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
                have := ihv.2 hv; omega
              · have := ihu.2 hu; omega
            · simp only [h1, ite_false] at ihu; simp only [h2, ite_true] at ihv
              by_cases hv : evalNNF (embed (probeEraseBlock g i)) v = .neut
              · rw [hv] at hne
                have hu : evalNNF (embed (probeEraseBlock g i)) u ≠ .atom o1 s1 := fun h =>
                  hne (by rw [h]; exact Mk.meet_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
                have := ihu.2 hu; omega
              · have := ihv.2 hv; omega
            · simp only [h1, ite_false] at ihu; simp only [h2, ite_false] at ihv
              by_cases hu : evalNNF (embed (probeEraseBlock g i)) u = .atom o1 s1
              · rw [hu] at hne
                have hv : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o2 s2 := fun h =>
                  hne (by rw [h]; exact Mk.meet_ne_atoms _ _ trivial trivial heq)
                have := ihv.2 hv; omega
              · have := ihu.2 hu; omega

private theorem join_step_classInv {k n : Nat} (g : Cell k n) (i : Fin g.blocks)
    (u v : NNFTerm n) (ihu : ClassInv g i u) (ihv : ClassInv g i v) :
    ClassInv g i (.join u v) := by
  have hkl := kappa_join_left g i u v
  have hkr := kappa_join_right g i u v
  have hbi_u := bInt_le_bCls g i u
  have hbi_v := bInt_le_bCls g i v
  have hbi : bInt g i (.join u v) = bInt g i u + bInt g i v +
      indNat (isAClsPair i.val (valR g u) (valR g v)) +
      2 * indNat (isDIntPair i.val (valR g u) (valR g v)) := by
    simp only [bInt, aCls, dInt, countNodes]; omega
  have hbc : bCls g i (.join u v) = bCls g i u + bCls g i v +
      indNat (isAClsPair i.val (valR g u) (valR g v)) +
      2 * indNat (isDIntPair i.val (valR g u) (valR g v)) +
      2 * indNat (isEClsPair i.val (valR g u) (valR g v)) := by
    simp only [bCls, aCls, dCls, dInt, eCls, countNodes]; omega
  have hne_of_not_inUp : ∀ w : Mk k, Mk.inUp .neut w = false → w ≠ .neut := by
    intro w h; cases w <;> simp_all [Mk.inUp]
  dsimp only [ClassInv, valR, evalNNF] at ihu ihv ⊢
  generalize huv_u : evalNNF (embed g.rep) u = ux at ihu hbi hbc ⊢
  generalize huv_v : evalNNF (embed g.rep) v = vx at ihv hbi hbc ⊢
  dsimp only [valR] at hbi hbc
  rw [huv_u, huv_v] at hbi hbc
  cases ux with
  | top =>
      rw [Mk.join_top_left]; rcases ihu with ⟨ku, htu, hup⟩
      refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
      · have : evalNNF (embed (probeEraseBlock g i)) u ≠ .top := fun h => hne (by rw [h, Mk.join_top_left])
        have := htu this; omega
      · have := hup (Mk.inUp_join_false (c := .neut) trivial hnf).1; omega
  | bot =>
      rw [Mk.join_bot_left]
      cases vx with
      | top =>
          rcases ihv with ⟨kv, htv, hup⟩
          refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
          · have : evalNNF (embed (probeEraseBlock g i)) v ≠ .top := fun h => hne (by rw [h, Mk.join_top_right])
            have := htv this; omega
          · have := hup (Mk.inUp_join_false (c := .neut) trivial hnf).2; omega
      | bot =>
          intro hne
          have hneq : ¬ (evalNNF (embed (probeEraseBlock g i)) u = .bot ∧ evalNNF (embed (probeEraseBlock g i)) v = .bot) :=
            fun ⟨h1, h2⟩ => hne (by rw [h1, h2, Mk.join_self])
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .bot
          · have := ihv (fun h2 => hneq ⟨h1, h2⟩); omega
          · have := ihu h1; omega
      | neut =>
          rcases ihv with ⟨kv, hnv⟩
          refine ⟨by omega, fun hne => ?_⟩
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .bot
          · rw [h1, Mk.join_bot_left] at hne; have := hnv hne; omega
          · have := ihu h1; omega
      | atom o s =>
          by_cases ho : o.val = i.val
          · simp only [ho, ite_true] at ihv ⊢; rcases ihv with ⟨kv, hnv⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .bot
            · rw [h1, Mk.join_bot_left] at hne; have := hnv hne; exact ⟨by omega, by omega⟩
            · have := ihu h1; exact ⟨by omega, by omega⟩
          · simp only [ho, ite_false] at ihv ⊢; rcases ihv with ⟨kv, hnv⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .bot
            · rw [h1, Mk.join_bot_left] at hne; have := hnv hne; omega
            · have := ihu h1; omega
  | neut =>
      rcases ihu with ⟨ku, hnu⟩
      cases vx with
      | top =>
          rw [Mk.join_top_right]; rcases ihv with ⟨kv, htv, hup⟩
          refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
          · have : evalNNF (embed (probeEraseBlock g i)) v ≠ .top := fun h => hne (by rw [h, Mk.join_top_right])
            have := htv this; omega
          · have := hup (Mk.inUp_join_false (c := .neut) trivial hnf).2; omega
      | bot =>
          rw [Mk.join_bot_right]
          refine ⟨by omega, fun hne => ?_⟩
          by_cases h2 : evalNNF (embed (probeEraseBlock g i)) v = .bot
          · rw [h2, Mk.join_bot_right] at hne; have := hnu hne; omega
          · have := ihv h2; omega
      | neut =>
          rw [Mk.join_self]; rcases ihv with ⟨kv, hnv⟩
          refine ⟨by omega, fun hne => ?_⟩
          by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
          · rw [h1] at hne
            have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .neut := fun h => hne (by rw [h, Mk.join_self])
            have := hnv h2; omega
          · have := hnu h1; omega
      | atom o s =>
          rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
          by_cases ho : o.val = i.val
          · simp only [isEClsPair, indNat, ho, decide_true, ite_true] at hbc
            exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩
          · simp only [ho, ite_false] at ihv; rcases ihv with ⟨kv, hnv⟩
            refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
            · by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
              · rw [h1] at hne
                have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o s := fun h =>
                  hne (by rw [h]; exact Mk.join_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
                have := hnv h2; omega
              · have := hnu h1; omega
            · have := hnu (hne_of_not_inUp _ (Mk.inUp_join_false (c := .neut) trivial hnf).1); omega
  | atom o1 s1 =>
      cases vx with
      | top =>
          rw [Mk.join_top_right]; rcases ihv with ⟨kv, htv, hup⟩
          refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
          · have : evalNNF (embed (probeEraseBlock g i)) v ≠ .top := fun h => hne (by rw [h, Mk.join_top_right])
            have := htv this; omega
          · have := hup (Mk.inUp_join_false (c := .neut) trivial hnf).2; omega
      | bot =>
          rw [Mk.join_bot_right]
          by_cases ho : o1.val = i.val
          · simp only [ho, ite_true] at ihu ⊢; rcases ihu with ⟨ku, hnu⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h2 : evalNNF (embed (probeEraseBlock g i)) v = .bot
            · rw [h2, Mk.join_bot_right] at hne; have := hnu hne; exact ⟨by omega, by omega⟩
            · have := ihv h2; exact ⟨by omega, by omega⟩
          · simp only [ho, ite_false] at ihu ⊢; rcases ihu with ⟨ku, hnu⟩
            refine ⟨by omega, fun hne => ?_⟩
            by_cases h2 : evalNNF (embed (probeEraseBlock g i)) v = .bot
            · rw [h2, Mk.join_bot_right] at hne; have := hnu hne; omega
            · have := ihv h2; omega
      | neut =>
          rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
          rcases ihv with ⟨kv, hnv⟩
          by_cases ho : o1.val = i.val
          · simp only [isEClsPair, indNat, ho, decide_true, ite_true] at hbc
            exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩
          · simp only [ho, ite_false] at ihu; rcases ihu with ⟨ku, hnu⟩
            refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
            · by_cases h2 : evalNNF (embed (probeEraseBlock g i)) v = .neut
              · rw [h2] at hne
                have h1 : evalNNF (embed (probeEraseBlock g i)) u ≠ .atom o1 s1 := fun h =>
                  hne (by rw [h]; exact Mk.join_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
                have := hnu h1; omega
              · have := hnv h2; omega
            · have := hnv (hne_of_not_inUp _ (Mk.inUp_join_false (c := .neut) trivial hnf).2); omega
      | atom o2 s2 =>
          by_cases heq : Mk.atom o1 s1 = Mk.atom o2 s2
          · injection heq with ho hs; subst ho; subst hs
            rw [Mk.join_self]
            by_cases ho : o1.val = i.val
            · simp only [ho, ite_true] at ihu ihv ⊢
              simp only [isAClsPair, indNat, ho, and_self, decide_true, ite_true] at hbi hbc
              refine ⟨by omega, fun hne => ?_⟩
              by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .neut
              · rw [h1] at hne
                have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .neut := fun h => hne (by rw [h, Mk.join_self])
                have := ihv.2 h2; exact ⟨by omega, by omega⟩
              · have := ihu.2 h1; exact ⟨by omega, by omega⟩
            · simp only [ho, ite_false] at ihu ihv ⊢
              refine ⟨by omega, fun hne => ?_⟩
              by_cases h1 : evalNNF (embed (probeEraseBlock g i)) u = .atom o1 s1
              · rw [h1] at hne
                have h2 : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o1 s1 := fun h => hne (by rw [h, Mk.join_self])
                have := ihv.2 h2; omega
              · have := ihu.2 h1; omega
          · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq]
            by_cases h1 : o1.val = i.val <;> by_cases h2 : o2.val = i.val
            · simp only [h1, ite_true] at ihu; simp only [h2, ite_true] at ihv
              have hs : s1 ≠ s2 := fun h => heq (by rw [Fin.ext (h1.trans h2.symm), h])
              have hd : isDIntPair i.val (.atom o1 s1) (.atom o2 s2) = true := by simp [isDIntPair, h1, h2, hs]
              simp only [hd, indNat, ite_true] at hbi hbc
              refine ⟨by omega, fun _ => by omega, fun hnf => ?_⟩
              have ⟨hf1, hf2⟩ := Mk.inUp_join_false (c := .neut) trivial hnf
              have := ihu.2 (hne_of_not_inUp _ hf1)
              have := ihv.2 (hne_of_not_inUp _ hf2)
              omega
            · simp only [h1, ite_true] at ihu; simp only [h2, ite_false] at ihv
              refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
              · by_cases hu : evalNNF (embed (probeEraseBlock g i)) u = .neut
                · rw [hu] at hne
                  have hv : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o2 s2 := fun h =>
                    hne (by rw [h]; exact Mk.join_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
                  have := ihv.2 hv; omega
                · have := ihu.2 hu; omega
              · have := ihu.2 (hne_of_not_inUp _ (Mk.inUp_join_false (c := .neut) trivial hnf).1); omega
            · simp only [h1, ite_false] at ihu; simp only [h2, ite_true] at ihv
              refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
              · by_cases hv : evalNNF (embed (probeEraseBlock g i)) v = .neut
                · rw [hv] at hne
                  have hu : evalNNF (embed (probeEraseBlock g i)) u ≠ .atom o1 s1 := fun h =>
                    hne (by rw [h]; exact Mk.join_ne_atoms _ _ trivial trivial (fun hc => by cases hc))
                  have := ihu.2 hu; omega
                · have := ihv.2 hv; omega
              · have := ihv.2 (hne_of_not_inUp _ (Mk.inUp_join_false (c := .neut) trivial hnf).2); omega
            · simp only [h1, ite_false] at ihu; simp only [h2, ite_false] at ihv
              refine ⟨by omega, fun hne => ?_, fun hnf => ?_⟩
              · by_cases hu : evalNNF (embed (probeEraseBlock g i)) u = .atom o1 s1
                · rw [hu] at hne
                  have hv : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o2 s2 := fun h =>
                    hne (by rw [h]; exact Mk.join_ne_atoms _ _ trivial trivial heq)
                  have := ihv.2 hv; omega
                · have := ihu.2 hu; omega
              · have hne : Mk.join (evalNNF (embed (probeEraseBlock g i)) u)
                                   (evalNNF (embed (probeEraseBlock g i)) v) ≠ .top := by
                  cases h : Mk.join (evalNNF (embed (probeEraseBlock g i)) u)
                                    (evalNNF (embed (probeEraseBlock g i)) v) <;> simp_all [Mk.inUp]
                by_cases hu : evalNNF (embed (probeEraseBlock g i)) u = .atom o1 s1
                · rw [hu] at hne
                  have hv : evalNNF (embed (probeEraseBlock g i)) v ≠ .atom o2 s2 := fun h =>
                    hne (by rw [h]; exact Mk.join_ne_atoms _ _ trivial trivial heq)
                  have := ihv.2 hv; omega
                · have := ihu.2 hu; omega

theorem class_budget_inv {k n : Nat} (g : Cell k n) (i : Fin g.blocks) :
    (s : NNFTerm n) → ClassInv g i s
  | .lit v f => by
      dsimp only [ClassInv, valR, evalNNF, embed]
      simp only [bInt, bCls, aCls, dCls, dInt, eCls, countNodes, Nat.mul_zero, Nat.add_zero]
      cases hrv : g.rep v with
      | none =>
          simp only [embedAtom, Mk.invPBool_neut]
          have hkz : kappa g i (.lit v f) = 0 := by
            unfold kappa; rw [countP_eq_zero_iff]; intro j _
            by_cases hv : v = j
            · subst hv; simp [evalNNF, embed, probeSingle, hrv, embedAtom, Mk.invPBool_neut, Mk.inUp]
            · simp [evalNNF, embed, probeSingle, hv, embedAtom, Mk.invPBool_neut, Mk.inUp]
          refine ⟨by omega, fun h => absurd ?_ h⟩
          simp [probeEraseBlock, Cell.inBlock, hrv, embedAtom, Mk.invPBool_neut]
      | some ob =>
          rcases ob with ⟨o, s⟩
          simp only [embedAtom, Mk.invPBool_atom]
          by_cases ho : o.val = i.val
          · simp only [ho, ite_true]
            refine ⟨?_, fun h => absurd ?_ h⟩
            · have hle : kappa g i (.lit v f) ≤
                  (List.finRange n).countP (fun j => decide (j = v)) := by
                unfold kappa Cell.blockList
                calc ((List.finRange n).filter (g.inBlock i)).countP _
                    ≤ (List.finRange n).countP (fun j => !Mk.inUp .neut (evalNNF (embed (probeSingle g j)) (.lit v f))) := by
                      rw [List.countP_filter]
                      exact countP_le_of_imp _ _ _ (fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1)
                  _ ≤ (List.finRange n).countP (fun j => decide (j = v)) := by
                      apply countP_le_of_imp; intro j _ h
                      by_cases hj : v = j
                      · simp [hj]
                      · simp [evalNNF, embed, probeSingle, hj, embedAtom, Mk.invPBool_neut, Mk.inUp] at h
              rw [countP_eq_beq v _ (List.nodup_finRange n), if_pos (List.mem_finRange v)] at hle
              omega
            · simp [probeEraseBlock, Cell.inBlock, hrv, ho, embedAtom, Mk.invPBool_neut]
          · simp only [ho, ite_false]
            have hkz : kappa g i (.lit v f) = 0 := by
              unfold kappa; rw [countP_eq_zero_iff]; intro j hj
              have hjb := (List.mem_filter.mp hj).2
              have hvj : v ≠ j := by
                intro he; subst he; unfold Cell.inBlock at hjb; rw [hrv] at hjb
                exact ho (decide_eq_true_iff.mp hjb)
              simp [evalNNF, embed, probeSingle, hvj, embedAtom, Mk.invPBool_neut, Mk.inUp]
            refine ⟨by omega, fun h => absurd ?_ h⟩
            simp [probeEraseBlock, Cell.inBlock, hrv, ho, embedAtom, Mk.invPBool_atom]
  | .meet u v =>
      meet_step_classInv g i u v (class_budget_inv g i u) (class_budget_inv g i v)
        (evalNNF_rep_inRgExt g u) (evalNNF_rep_inRgExt g v)
  | .join u v =>
      join_step_classInv g i u v (class_budget_inv g i u) (class_budget_inv g i v)

/-- **Lemma L1 (Sharp Class-Size Budget)**, top-value specialization. -/
theorem class_budget_Bi {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n)
    (htop : valR g s = .top) :
    2 * kappa g i s ≤ bInt g i s ∧
    (evalNNF (embed (probeEraseBlock g i)) s ≠ .top → 2 ≤ bCls g i s) ∧
    (Mk.inUp .neut (evalNNF (embed (probeEraseBlock g i)) s) = false →
      2 * kappa g i s + 2 ≤ bCls g i s) := by
  have h := class_budget_inv g i s
  dsimp only [ClassInv] at h; rw [htop] at h; exact h

/-! ### 2. Corollary L1' -/

private theorem kappa_eq_blockSize {k n : Nat} (g : Cell k n) (i : Fin g.blocks) (s : NNFTerm n)
    (hbot : ∀ j ∈ g.blockList i, evalNNF (embed (probeSingle g j)) s = .bot) :
    kappa g i s = g.blockSize i := by
  unfold kappa Cell.blockSize
  rw [List.countP_eq_length]
  intro j hj; rw [hbot j hj]; rfl

theorem b1_bInt_ge_two_c_pruned {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (htop : valR g s = .top)
    (hbotAll : ∀ x : Word k n, (∀ v, g.inB v = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s = .bot)
    (hc : 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩) :
    2 * g.blockSize ⟨0, g.hblocks_pos⟩ ≤ bInt g ⟨0, g.hblocks_pos⟩ s := by
  let i0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hinv := (class_budget_Bi g i0 s htop).1
  have hkap : kappa g i0 s = g.blockSize i0 := by
    apply kappa_eq_blockSize; intro j hj
    have hjb := (List.mem_filter.mp hj).2
    have hB : ∀ v, g.inB v = true → probeSingle g j v = none := fun v hv => by
      have hne : v ≠ j := fun h => by subst h; rw [g.inBlock_inB_false hjb] at hv; cases hv
      simp [probeSingle, hne]
    have hother : ∃ j' ∈ g.blockList i0, j' ≠ j := by
      have hpos : 0 < (g.blockList i0).countP (fun v => !decide (v = j)) := by
        have h1 := countP_add_not (fun v : Fin n => decide (v = j)) (g.blockList i0)
        have h2 := countP_eq_beq j (g.blockList i0) ((List.nodup_finRange n).filter _)
        unfold Cell.blockSize at hc
        rw [h2] at h1; simp only [hj, ite_true] at h1; dsimp only [i0] at h1 ⊢; omega
      obtain ⟨j', hj', hne⟩ := (countP_pos_iff_exists _ _).mp hpos
      exact ⟨j', hj', by simpa using hne⟩
    obtain ⟨j', hj', hne⟩ := hother
    have hnm : cellOfWord (probeSingle g j) ≠ some g :=
      not_match_of_support_diff g (i := j') (Or.inl ⟨by simp [probeSingle, hne],
        by rw [g.inBlock_rep (List.mem_filter.mp hj').2]; intro h; cases h⟩)
    have hnd : ¬ g.disjointSupport (probeSingle g j) :=
      not_disjoint_of_supp_some g (g.inBlock_inB_false hjb)
        (by simp [probeSingle, g.inBlock_rep hjb])
    exact hbotAll _ hB hnm hnd
  rw [hkap] at hinv; exact hinv

theorem b1_bInt_ge_two_c {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (hc : 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩) :
    2 * g.blockSize ⟨0, g.hblocks_pos⟩ ≤ bInt g ⟨0, g.hblocks_pos⟩ s :=
  b1_bInt_ge_two_c_pruned g s (by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp)
    (fun x _ hnm hnd => by rw [hs x, if_neg hnm, if_neg hnd]) hc

theorem bCls_ge_bounds_pruned {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (htop : valR g s = .top)
    (hbotAll : ∀ x : Word k n, (∀ v, g.inB v = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s = .bot)
    (hb : 2 ≤ g.blocks) (i : Fin g.blocks) :
    2 * g.blockSize i ≤ bInt g i s ∧ 2 * g.blockSize i + 2 ≤ bCls g i s := by
  let r : Fin g.blocks := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
  have hri : r ≠ i := by
    intro h; have hv := congrArg Fin.val h
    dsimp [r] at hv; by_cases h0 : i.val = 0 <;> simp [h0] at hv <;> omega
  have hinv := class_budget_Bi g i s htop
  have hkap : kappa g i s = g.blockSize i := by
    apply kappa_eq_blockSize; intro j hj
    have hjb := (List.mem_filter.mp hj).2
    have hB : ∀ v, g.inB v = true → probeSingle g j v = none := fun v hv => by
      have hne : v ≠ j := fun h => by subst h; rw [g.inBlock_inB_false hjb] at hv; cases hv
      simp [probeSingle, hne]
    have hne : g.repCoord r ≠ j := by
      intro he; have := g.repCoord_inBlock r; rw [he] at this
      have h1 := g.inBlock_rep hjb; rw [g.inBlock_rep this] at h1
      injection h1 with hp; injection hp with ho _
      exact hri (Fin.ext (congrArg (fun z : Fin k => z.val) ho))
    have hnm : cellOfWord (probeSingle g j) ≠ some g :=
      not_match_of_support_diff g (i := g.repCoord r) (Or.inl ⟨by simp [probeSingle, hne],
        by rw [g.repCoord_val r]; intro h; cases h⟩)
    have hnd : ¬ g.disjointSupport (probeSingle g j) :=
      not_disjoint_of_supp_some g (g.inBlock_inB_false hjb)
        (by simp [probeSingle, g.inBlock_rep hjb])
    exact hbotAll _ hB hnm hnd
  have herase : evalNNF (embed (probeEraseBlock g i)) s = .bot := by
    have hB : ∀ v, g.inB v = true → probeEraseBlock g i v = none := fun v hv => by
      unfold probeEraseBlock; cases g.inBlock i v <;> simp [g.embed_inB_true hv]
    have hnm : cellOfWord (probeEraseBlock g i) ≠ some g :=
      not_match_of_support_diff g (i := g.repCoord i)
        (Or.inl ⟨by simp [probeEraseBlock, g.repCoord_inBlock i],
                 by rw [g.repCoord_val i]; intro h; cases h⟩)
    have hrin : g.inBlock i (g.repCoord r) = false := by
      have hne' : r.val ≠ i.val := fun h => hri (Fin.ext h)
      simp [Cell.inBlock, g.repCoord_val r, hne']
    have hnd : ¬ g.disjointSupport (probeEraseBlock g i) :=
      not_disjoint_of_supp_some g (g.repCoord_inB_false r)
        (by simp [probeEraseBlock, hrin, g.repCoord_val r])
    exact hbotAll _ hB hnm hnd
  rw [hkap] at hinv
  exact ⟨hinv.1, hinv.2.2 (by rw [herase]; rfl)⟩

theorem bCls_ge_bounds {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (hb : 2 ≤ g.blocks) (i : Fin g.blocks) :
    2 * g.blockSize i ≤ bInt g i s ∧ 2 * g.blockSize i + 2 ≤ bCls g i s :=
  bCls_ge_bounds_pruned g s (by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp)
    (fun x _ hnm hnd => by rw [hs x, if_neg hnm, if_neg hnd]) hb i

/-- **Corollary L1'(3)** (pruned-guard form). -/
theorem leafCount_ge_reduced_pruned {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (htop : valR g s = .top)
    (hbotAll : ∀ x : Word k n, (∀ v, g.inB v = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s = .bot)
    (hb : 2 ≤ g.blocks) :
    4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + bB g s ≤
      nnfLeafCount s + 2 * activeBlocks g s := by
  have hacc := leafCount_accounting g s
  have hsumB : 2 * g.mLen + 2 * eB g s + 2 * (g.blocks - activeBlocks g s) ≤
      sumNat (fun i => bCls g i s) (List.finRange g.blocks) := by
    have hle := sumNat_le
      (fun i => 2 * g.blockSize i + 2 * eCls g i s + (if eCls g i s = 0 then 2 else 0))
      (fun i => bCls g i s)
      (List.finRange g.blocks)
      (fun i _ => by
        obtain ⟨h1, h2⟩ := bCls_ge_bounds_pruned g s htop hbotAll hb i
        have h3 := bCls_eq g i s
        by_cases h0 : eCls g i s = 0 <;> simp [h0] <;> omega)
    rw [sumNat_add, sumNat_add, sumNat_mul_left, sumNat_mul_left,
        g.sum_blockSize, sum_eCls_eq_eB g s] at hle
    have hnot : sumNat (fun i : Fin g.blocks => if eCls g i s = 0 then 2 else 0) (List.finRange g.blocks) =
        2 * (g.blocks - activeBlocks g s) := by
      have ha := countP_add_not (fun i : Fin g.blocks => decide (1 ≤ eCls g i s)) (List.finRange g.blocks)
      rw [List.length_finRange] at ha
      have hc : sumNat (fun i : Fin g.blocks => if eCls g i s = 0 then 2 else 0) (List.finRange g.blocks) =
          2 * (List.finRange g.blocks).countP (fun i => !decide (1 ≤ eCls g i s)) := by
        rw [countP_eq_sumNat, ← sumNat_mul_left]
        apply sumNat_congr; intro i _
        by_cases h0 : eCls g i s = 0 <;> simp [h0] <;> omega
      unfold activeBlocks; omega
    rw [hnot] at hle; exact hle
  have hcross : 4 * (g.blocks * (g.blocks - 1)) ≤
      2 * sumNat (fun p => dCrossPos g p.1 p.2 s + dCrossNeg g p.1 p.2 s)
        (allPairs (List.finRange g.blocks)) := by
    have hle := sumNat_le (fun _ => 4)
      (fun p => dCrossPos g p.1 p.2 s + dCrossNeg g p.1 p.2 s)
      (allPairs (List.finRange g.blocks))
      (fun p hp => by
        have hlt := allPairs_lt_of_pairwise _ (finRange_pairwise g.blocks) hp
        have := dCross_ge_two_pruned g s htop hbotAll p.1 p.2 hlt false
        have := dCross_ge_two_pruned g s htop hbotAll p.1 p.2 hlt true
        unfold dCrossPos dCrossNeg; omega)
    rw [sumNat_const, allPairs_length, List.length_finRange] at hle
    have := choose_two_mul_two g.blocks
    omega
  have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
    calc g.blocks * (g.blocks - 1) + g.blocks
        = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
      _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
  have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
  have hbm := g.blocks_le_mLen
  have hpb := activeBlocks_le_blocks g s
  unfold bB
  omega

/-- **Corollary L1'(3)**: `4b^2 + 2(m - b) + B_B(s) ≤ leafCount(s) + 2p(s)`. -/
theorem leafCount_ge_reduced {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (hb : 2 ≤ g.blocks) :
    4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + bB g s ≤
      nnfLeafCount s + 2 * activeBlocks g s :=
  leafCount_ge_reduced_pruned g s (by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp)
    (fun x _ hnm hnd => by rw [hs x, if_neg hnm, if_neg hnd]) hb

end OddFlatGuardComplexity