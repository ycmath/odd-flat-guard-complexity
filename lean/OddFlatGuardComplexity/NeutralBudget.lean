/-
  OddFlatGuardComplexity.NeutralBudget — Neutral-block lower-bound lemmas:
  - Lemma L0 (`pure_e_term`): pure `e`-term dependence set and equality witness.
  - Lemma L3 (`aB_add_eB_ge_two_h`): linear neutral-block bound `a_B + e_B ≥ 2h`.
  - Lemma L2 (`b1_neutral_budget`): `b = 1` neutral budget `B_B ≥ 2h + 4`.
  - Lemma L4 (`outer_eB_clash_bound`): outer `e_B`-clash bound `B_B ≥ 2h + 3 + 1_{h ≤ 5}`.
  - Lemma L5 (`signed_multigraph_component_bound`): full general `h ≥ 1` bound
    `leafCount t ≥ 4b^2 + 2(m - b) + h + 1` via constructive signed union-find.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.ClassBudget

namespace OddFlatGuardComplexity

/-! ### 1. Neutral-block probes and counters -/

/-- `x^{(v)}`: replaces `g.rep v` (which is `e`) by `a_0` and retains `g.rep` elsewhere. -/
def probeNeut {k n : Nat} (g : Cell k n) (v : Fin n) : Word k n :=
  fun i => if i = v then some (g.blockOrbit ⟨0, g.hblocks_pos⟩, false) else g.rep i

/-- `N_u(s) = |{v ∈ B : s(x^{(v)}) ≠ u}|`. -/
def countNe {k n : Nat} (g : Cell k n) (u : Mk k) (s : NNFTerm n) : Nat :=
  g.neutralList.countP (fun v => !decide (evalNNF (embed (probeNeut g v)) s = u))

/-- `D_⊤(s) = ∑_{v ∈ B} d_H(⊤, s(x^{(v)}))`. -/
def sumDistTop {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Nat :=
  sumNat (fun v => hasseDist .top (evalNNF (embed (probeNeut g v)) s)) g.neutralList

private theorem countNe_le_sumDistTop {k n : Nat} (g : Cell k n) (s : NNFTerm n) :
    countNe g .top s ≤ sumDistTop g s := by
  rw [countNe, countP_eq_sumNat, sumDistTop]
  apply sumNat_le; intro v _
  by_cases h : evalNNF (embed (probeNeut g v)) s = .top
  · simp [h]
  · have := hasseDist_pos_of_ne (Ne.symm h); simp [h]; omega

private theorem countNe_bin_le {k n : Nat} (g : Cell k n) (op : Mk k → Mk k → Mk k)
    (u0 v0 : Mk k) (u v : NNFTerm n) :
    (g.neutralList.countP (fun w => !decide (op (evalNNF (embed (probeNeut g w)) u)
      (evalNNF (embed (probeNeut g w)) v) = op u0 v0))) ≤
      countNe g u0 u + countNe g v0 v := by
  have hle := countP_le_of_imp
    (fun w => !decide (op (evalNNF (embed (probeNeut g w)) u)
      (evalNNF (embed (probeNeut g w)) v) = op u0 v0))
    (fun w => !decide (evalNNF (embed (probeNeut g w)) u = u0) ||
              !decide (evalNNF (embed (probeNeut g w)) v = v0))
    g.neutralList (fun w _ h => by
      by_cases h1 : evalNNF (embed (probeNeut g w)) u = u0 <;>
      by_cases h2 : evalNNF (embed (probeNeut g w)) v = v0 <;> simp_all)
  have hor := countP_or_add_and
    (fun w => !decide (evalNNF (embed (probeNeut g w)) u = u0))
    (fun w => !decide (evalNNF (embed (probeNeut g w)) v = v0))
    g.neutralList
  unfold countNe; omega

private theorem countNe_meet_le {k n : Nat} (g : Cell k n) (u0 v0 : Mk k) (u v : NNFTerm n) :
    countNe g (Mk.meet u0 v0) (.meet u v) ≤ countNe g u0 u + countNe g v0 v :=
  countNe_bin_le g Mk.meet u0 v0 u v

private theorem countNe_join_le {k n : Nat} (g : Cell k n) (u0 v0 : Mk k) (u v : NNFTerm n) :
    countNe g (Mk.join u0 v0) (.join u v) ≤ countNe g u0 u + countNe g v0 v :=
  countNe_bin_le g Mk.join u0 v0 u v

private theorem sumDistTop_meet_le {k n : Nat} (g : Cell k n) (u v : NNFTerm n) :
    sumDistTop g (.meet u v) ≤ sumDistTop g u + sumDistTop g v := by
  unfold sumDistTop; rw [← sumNat_add]
  apply sumNat_le; intro w _
  simpa [evalNNF, Mk.meet_self] using
    hasseDist_subadd_meet .top (evalNNF (embed (probeNeut g w)) u)
                          .top (evalNNF (embed (probeNeut g w)) v)

private theorem sumDistTop_join_left {k n : Nat} (g : Cell k n) (u v : NNFTerm n) :
    sumDistTop g (.join u v) ≤ sumDistTop g u := by
  unfold sumDistTop; apply sumNat_le; intro w _
  simpa [evalNNF, Mk.join_top_left] using
    hasseDist_join_left .top (evalNNF (embed (probeNeut g w)) u) (evalNNF (embed (probeNeut g w)) v)

private theorem sumDistTop_join_right {k n : Nat} (g : Cell k n) (u v : NNFTerm n) :
    sumDistTop g (.join u v) ≤ sumDistTop g v := by
  unfold sumDistTop; apply sumNat_le; intro w _
  rw [evalNNF, Mk.join_comm]
  simpa [Mk.join_top_left] using
    hasseDist_join_left .top (evalNNF (embed (probeNeut g w)) v) (evalNNF (embed (probeNeut g w)) u)

private theorem sumDistTop_join_atoms {k n : Nat} (g : Cell k n) {u0 v0 : Mk k}
    (hu0 : Mk.isCarrierAtom u0) (hv0 : Mk.isCarrierAtom v0) (hne : u0 ≠ v0)
    (u v : NNFTerm n) :
    sumDistTop g (.join u v) ≤ countNe g u0 u + countNe g v0 v := by
  unfold sumDistTop countNe
  rw [countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add]
  apply sumNat_le; intro w _
  have h := hasseDist_top_join_le_atoms hu0 hv0 hne
    (p := evalNNF (embed (probeNeut g w)) u) (q := evalNNF (embed (probeNeut g w)) v)
  simp only [evalNNF]
  by_cases h1 : evalNNF (embed (probeNeut g w)) u = u0 <;>
  by_cases h2 : evalNNF (embed (probeNeut g w)) v = v0 <;> simp_all

private theorem probeNeut_bot {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    {v : Fin n} (hv : g.inB v = true) :
    evalNNF (embed (probeNeut g v)) s = .bot := by
  have hnm : cellOfWord (probeNeut g v) ≠ some g :=
    not_match_of_support_diff g (i := v)
      (Or.inr ⟨by simp [probeNeut], g.embed_inB_true hv⟩)
  have hne : g.j0 ≠ v := fun h => by have := g.hj0; rw [h, hv] at this; cases this
  have hnd : ¬ g.disjointSupport (probeNeut g v) :=
    not_disjoint_of_supp_some g g.hj0
      (by simp only [probeNeut, hne, ite_false]; rw [Cell.j0, g.repCoord_val]; intro h; cases h)
  rw [hs, if_neg hnm, if_neg hnd]

private theorem sumDistTop_guard {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) :
    sumDistTop g s = 2 * g.hLen := by
  unfold sumDistTop Cell.hLen
  rw [sumNat_congr _ (fun _ => 2) _ (fun v hv => by
    rw [probeNeut_bot g s hs (List.mem_filter.mp hv).2]; rfl), sumNat_const]

/-! ### 2. Lemma L0: Pure `e`-Term Lemma -/

/-- Support mask `W` and sign assignment `τ` for a pure `e`-valued NNF subterm. -/
def pureData {k n : Nat} (g : Cell k n) : NNFTerm n → (Fin n → Bool) × (Fin n → Bool)
  | .lit v f => (fun i => decide (i = v), fun _ => f)
  | .meet u v =>
      match valR g u, valR g v with
      | .neut, .neut =>
          let (wu, tu) := pureData g u
          let (wv, tv) := pureData g v
          (fun i => wu i || wv i, fun i => if wu i then tu i else tv i)
      | .neut, .top => pureData g u
      | .top, .neut => pureData g v
      | _, _ => (fun _ => false, fun _ => false)
  | .join u v =>
      match valR g u, valR g v with
      | .neut, .neut =>
          let (wu, tu) := pureData g u
          let (wv, tv) := pureData g v
          (fun i => wu i || wv i, fun i => if wu i then tu i else tv i)
      | .neut, .bot => pureData g u
      | .bot, .neut => pureData g v
      | _, _ => (fun _ => false, fun _ => false)

/-- **Lemma L0 (Pure `e`-Term Lemma)**, proved constructively without `Exists.elim`. -/
theorem pure_e_term {k n : Nat} (g : Cell k n) :
    (s : NNFTerm n) → eB g s = 0 →
    (valR g s ≠ .neut → ∀ y : Word k n, (∀ i, g.inB i = false → y i = g.rep i) →
      evalNNF (embed y) s = valR g s) ∧
    (valR g s = .neut →
      let W := (pureData g s).1
      let τ := (pureData g s).2
      (∀ i, W i = true → g.inB i = true) ∧
      (List.finRange n).countP W ≤ aB g s + 1 ∧
      (∀ y1 y2 : Word k n,
        (∀ i, g.inB i = false → y1 i = g.rep i) →
        (∀ i, g.inB i = false → y2 i = g.rep i) →
        (∀ i, W i = true → y1 i = y2 i) →
        evalNNF (embed y1) s = evalNNF (embed y2) s) ∧
      ((List.finRange n).countP W = aB g s + 1 →
        ∀ (c : RAtom k) (y : Word k n),
          (∀ i, g.inB i = false → y i = g.rep i) →
          (∀ i, W i = true → y i = invPRAtomBool (τ i) c) →
          evalNNF (embed y) s = embedAtom c))
  | .lit v f, _ => by
      constructor
      · intro hne y hy
        have hvb : g.inB v = false := by
          unfold Cell.inB
          cases hrv : g.rep v with
          | none => exfalso; apply hne; simp [valR, evalNNF, embed, hrv, embedAtom, Mk.invPBool_neut]
          | some _ => rfl
        simp [valR, evalNNF, embed, hy v hvb]
      · intro heq
        have hvb : g.inB v = true := by
          unfold Cell.inB
          cases hrv : g.rep v with
          | none => rfl
          | some _ => simp [valR, evalNNF, embed, hrv, embedAtom, Mk.invPBool_atom] at heq
        refine ⟨fun i hi => by have := decide_eq_true_iff.mp hi; subst this; exact hvb, ?_, ?_, ?_⟩
        · dsimp only [pureData]; rw [countP_eq_beq v _ (List.nodup_finRange n), if_pos (List.mem_finRange v)]
          exact Nat.le_refl 1
        · intro y1 y2 _ _ hw; dsimp only [pureData] at hw
          simp [evalNNF, embed, hw v (by simp)]
        · intro _ c y _ hw; dsimp only [pureData] at hw
          simp only [evalNNF, embed, hw v (by simp), embedAtom_invPBool, Mk.invPBool_invPBool]
          cases f <;> rfl
  | .meet u v, he => by
      have he' : eB g u = 0 ∧ eB g v = 0 ∧ isEBPair (valR g u) (valR g v) = false := by
        have hstep : eB g (.meet u v) = eB g u + eB g v + indNat (isEBPair (valR g u) (valR g v)) := rfl
        rw [hstep] at he; dsimp only [indNat] at he
        cases hp : isEBPair (valR g u) (valR g v)
        · rw [hp] at he; simp only [Bool.false_eq_true, ite_false] at he; exact ⟨by omega, by omega, rfl⟩
        · rw [hp] at he; simp only [ite_true] at he; omega
      obtain ⟨hu_1, hu_2⟩ := pure_e_term g u he'.1
      obtain ⟨hv_1, hv_2⟩ := pure_e_term g v he'.2.1
      have hab : aB g (.meet u v) = aB g u + aB g v + indNat (isABPair (valR g u) (valR g v)) := by
        simp [aB, countNodes]
      have hpair := he'.2.2
      change (Mk.meet (valR g u) (valR g v) ≠ .neut → _) ∧ (Mk.meet (valR g u) (valR g v) = .neut → _)
      cases hu : valR g u with
      | bot =>
          refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.meet_bot_left] at hc; cases hc⟩
          simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hu, Mk.meet_bot_left]
      | top =>
          cases hv : valR g v with
          | bot | top | atom _ _ =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.meet_top_left] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | neut =>
              rw [Mk.meet_top_left]; rw [hu, hv] at hab; simp only [isABPair, indNat, Bool.false_eq_true, ite_false] at hab
              have hv2 := hv_2 hv; have hu1 := hu_1 (by rw [hu]; intro e; cases e)
              rw [hu] at hu1
              refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              dsimp only [pureData]; rw [hu, hv]; dsimp only
              refine ⟨hv2.1, by omega, ?_, ?_⟩
              · intro y1 y2 hy1 hy2 hw
                simp only [evalNNF, hu1 y1 hy1, hu1 y2 hy2, Mk.meet_top_left, hv2.2.2.1 y1 y2 hy1 hy2 hw]
              · intro hcard c y hy hw
                simp only [evalNNF, hu1 y hy, Mk.meet_top_left, hv2.2.2.2 (by omega) c y hy hw]
      | neut =>
          cases hv : valR g v with
          | bot =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.meet_bot_right] at hc; cases hc⟩
              simp only [evalNNF, hv_1 (by rw [hv]; intro e; cases e) y hy, hv, Mk.meet_bot_right]
          | atom o s => rw [hu, hv] at hpair; cases hpair
          | top =>
              rw [Mk.meet_top_right]; rw [hu, hv] at hab; simp only [isABPair, indNat, Bool.false_eq_true, ite_false] at hab
              have hu2 := hu_2 hu; have hv1 := hv_1 (by rw [hv]; intro e; cases e)
              rw [hv] at hv1
              refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              dsimp only [pureData]; rw [hu, hv]; dsimp only
              refine ⟨hu2.1, by omega, ?_, ?_⟩
              · intro y1 y2 hy1 hy2 hw
                simp only [evalNNF, hv1 y1 hy1, hv1 y2 hy2, Mk.meet_top_right, hu2.2.2.1 y1 y2 hy1 hy2 hw]
              · intro hcard c y hy hw
                simp only [evalNNF, hv1 y hy, Mk.meet_top_right, hu2.2.2.2 (by omega) c y hy hw]
          | neut =>
              rw [Mk.meet_self]; rw [hu, hv] at hab; simp only [isABPair, indNat, ite_true] at hab
              have hu2 := hu_2 hu; have hv2 := hv_2 hv
              refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              dsimp only [pureData]; rw [hu, hv]; dsimp only
              refine ⟨fun i hi => match Bool.or_eq_true _ _ |>.mp hi with | Or.inl h => hu2.1 i h | Or.inr h => hv2.1 i h,
                      ?_, ?_, ?_⟩
              · have := countP_or_add_and (pureData g u).1 (pureData g v).1 (List.finRange n); omega
              · intro y1 y2 hy1 hy2 hw
                simp only [evalNNF]
                rw [hu2.2.2.1 y1 y2 hy1 hy2 (fun i hi => hw i (by simp [hi])),
                    hv2.2.2.1 y1 y2 hy1 hy2 (fun i hi => hw i (by simp [hi]))]
              · intro hcard c y hy hw
                have hor := countP_or_add_and (pureData g u).1 (pureData g v).1 (List.finRange n)
                have hand0 : (List.finRange n).countP (fun i => (pureData g u).1 i && (pureData g v).1 i) = 0 := by omega
                have hdisj : ∀ i, (pureData g u).1 i = true → (pureData g v).1 i = false := fun i hi => by
                  cases hv' : (pureData g v).1 i
                  · rfl
                  · have := ((countP_eq_zero_iff _ _).mp hand0) i (List.mem_finRange i); simp [hi, hv'] at this
                have hcu : (List.finRange n).countP (pureData g u).1 = aB g u + 1 := by omega
                have hcv : (List.finRange n).countP (pureData g v).1 = aB g v + 1 := by omega
                have heu := hu2.2.2.2 hcu c y hy (fun i hi => by simpa [hi] using hw i (by simp [hi]))
                have hev := hv2.2.2.2 hcv c y hy (fun i hi => by
                  have huf : (pureData g u).1 i = false := by
                    cases h : (pureData g u).1 i
                    · rfl
                    · rw [hdisj i h] at hi; cases hi
                  simpa [huf] using hw i (by simp [hi]))
                simp only [evalNNF, heu, hev, Mk.meet_self]
      | atom o1 s1 =>
          cases hv : valR g v with
          | neut => rw [hu, hv] at hpair; cases hpair
          | bot =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.meet_bot_right] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | top =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.meet_top_right] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | atom o2 s2 =>
              refine ⟨fun _ y hy => ?_, fun hc => ?_⟩
              · simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
              · by_cases heq : Mk.atom o1 s1 = Mk.atom o2 s2
                · rw [heq, Mk.meet_self] at hc; cases hc
                · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq] at hc; cases hc
  | .join u v, he => by
      have he' : eB g u = 0 ∧ eB g v = 0 ∧ isEBPair (valR g u) (valR g v) = false := by
        have hstep : eB g (.join u v) = eB g u + eB g v + indNat (isEBPair (valR g u) (valR g v)) := rfl
        rw [hstep] at he; dsimp only [indNat] at he
        cases hp : isEBPair (valR g u) (valR g v)
        · rw [hp] at he; simp only [Bool.false_eq_true, ite_false] at he; exact ⟨by omega, by omega, rfl⟩
        · rw [hp] at he; simp only [ite_true] at he; omega
      obtain ⟨hu_1, hu_2⟩ := pure_e_term g u he'.1
      obtain ⟨hv_1, hv_2⟩ := pure_e_term g v he'.2.1
      have hab : aB g (.join u v) = aB g u + aB g v + indNat (isABPair (valR g u) (valR g v)) := by
        simp [aB, countNodes]
      have hpair := he'.2.2
      change (Mk.join (valR g u) (valR g v) ≠ .neut → _) ∧ (Mk.join (valR g u) (valR g v) = .neut → _)
      cases hu : valR g u with
      | top =>
          refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_top_left] at hc; cases hc⟩
          simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hu, Mk.join_top_left]
      | bot =>
          cases hv : valR g v with
          | bot =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_bot_left] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | top =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_bot_left] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | atom o s =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_bot_left] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | neut =>
              rw [Mk.join_bot_left]; rw [hu, hv] at hab; simp only [isABPair, indNat, Bool.false_eq_true, ite_false] at hab
              have hv2 := hv_2 hv; have hu1 := hu_1 (by rw [hu]; intro e; cases e)
              rw [hu] at hu1
              refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              dsimp only [pureData]; rw [hu, hv]; dsimp only
              refine ⟨hv2.1, by omega, ?_, ?_⟩
              · intro y1 y2 hy1 hy2 hw
                simp only [evalNNF, hu1 y1 hy1, hu1 y2 hy2, Mk.join_bot_left, hv2.2.2.1 y1 y2 hy1 hy2 hw]
              · intro hcard c y hy hw
                simp only [evalNNF, hu1 y hy, Mk.join_bot_left, hv2.2.2.2 (by omega) c y hy hw]
      | neut =>
          cases hv : valR g v with
          | top =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_top_right] at hc; cases hc⟩
              simp only [evalNNF, hv_1 (by rw [hv]; intro e; cases e) y hy, hv, Mk.join_top_right]
          | atom o s => rw [hu, hv] at hpair; cases hpair
          | bot =>
              rw [Mk.join_bot_right]; rw [hu, hv] at hab; simp only [isABPair, indNat, Bool.false_eq_true, ite_false] at hab
              have hu2 := hu_2 hu; have hv1 := hv_1 (by rw [hv]; intro e; cases e)
              rw [hv] at hv1
              refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              dsimp only [pureData]; rw [hu, hv]; dsimp only
              refine ⟨hu2.1, by omega, ?_, ?_⟩
              · intro y1 y2 hy1 hy2 hw
                simp only [evalNNF, hv1 y1 hy1, hv1 y2 hy2, Mk.join_bot_right, hu2.2.2.1 y1 y2 hy1 hy2 hw]
              · intro hcard c y hy hw
                simp only [evalNNF, hv1 y hy, Mk.join_bot_right, hu2.2.2.2 (by omega) c y hy hw]
          | neut =>
              rw [Mk.join_self]; rw [hu, hv] at hab; simp only [isABPair, indNat, ite_true] at hab
              have hu2 := hu_2 hu; have hv2 := hv_2 hv
              refine ⟨fun h => absurd rfl h, fun _ => ?_⟩
              dsimp only [pureData]; rw [hu, hv]; dsimp only
              refine ⟨fun i hi => match Bool.or_eq_true _ _ |>.mp hi with | Or.inl h => hu2.1 i h | Or.inr h => hv2.1 i h,
                      ?_, ?_, ?_⟩
              · have := countP_or_add_and (pureData g u).1 (pureData g v).1 (List.finRange n); omega
              · intro y1 y2 hy1 hy2 hw
                simp only [evalNNF]
                rw [hu2.2.2.1 y1 y2 hy1 hy2 (fun i hi => hw i (by simp [hi])),
                    hv2.2.2.1 y1 y2 hy1 hy2 (fun i hi => hw i (by simp [hi]))]
              · intro hcard c y hy hw
                have hor := countP_or_add_and (pureData g u).1 (pureData g v).1 (List.finRange n)
                have hand0 : (List.finRange n).countP (fun i => (pureData g u).1 i && (pureData g v).1 i) = 0 := by omega
                have hdisj : ∀ i, (pureData g u).1 i = true → (pureData g v).1 i = false := fun i hi => by
                  cases hv' : (pureData g v).1 i
                  · rfl
                  · have := ((countP_eq_zero_iff _ _).mp hand0) i (List.mem_finRange i); simp [hi, hv'] at this
                have hcu : (List.finRange n).countP (pureData g u).1 = aB g u + 1 := by omega
                have hcv : (List.finRange n).countP (pureData g v).1 = aB g v + 1 := by omega
                have heu := hu2.2.2.2 hcu c y hy (fun i hi => by simpa [hi] using hw i (by simp [hi]))
                have hev := hv2.2.2.2 hcv c y hy (fun i hi => by
                  have huf : (pureData g u).1 i = false := by
                    cases h : (pureData g u).1 i
                    · rfl
                    · rw [hdisj i h] at hi; cases hi
                  simpa [huf] using hw i (by simp [hi]))
                simp only [evalNNF, heu, hev, Mk.join_self]
      | atom o1 s1 =>
          cases hv : valR g v with
          | neut => rw [hu, hv] at hpair; cases hpair
          | bot =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_bot_right] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | top =>
              refine ⟨fun _ y hy => ?_, fun hc => by rw [Mk.join_top_right] at hc; cases hc⟩
              simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
          | atom o2 s2 =>
              refine ⟨fun _ y hy => ?_, fun hc => ?_⟩
              · simp only [evalNNF, hu_1 (by rw [hu]; intro e; cases e) y hy, hv_1 (by rw [hv]; intro e; cases e) y hy, hu, hv]
              · by_cases heq : Mk.atom o1 s1 = Mk.atom o2 s2
                · rw [heq, Mk.join_self] at hc; cases hc
                · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial heq] at hc; cases hc

theorem countNe_le_pureW {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (he : eB g s = 0) (hn : valR g s = .neut) :
    countNe g .neut s ≤ (List.finRange n).countP (pureData g s).1 := by
  have hp := (pure_e_term g s he).2 hn
  unfold countNe Cell.neutralList
  rw [List.countP_filter]
  apply countP_le_of_imp; intro v _ h
  have hne : evalNNF (embed (probeNeut g v)) s ≠ .neut := by simpa using (Bool.and_eq_true _ _ |>.mp h).1
  cases hw : (pureData g s).1 v
  · exfalso; apply hne
    have hvB := (Bool.and_eq_true _ _ |>.mp h).2
    have hEq := hp.2.2.1 (probeNeut g v) g.rep
      (fun i hi => by
        have hiv : i ≠ v := fun h => by subst h; rw [hvB] at hi; cases hi
        simp [probeNeut, hiv])
      (fun _ _ => rfl)
      (fun i hi => by
        have hiv : i ≠ v := fun h => by subst h; rw [hw] at hi; cases hi
        simp [probeNeut, hiv])
    exact hEq.trans hn
  · rfl

/-! ### 3. Lemma L3: Linear Neutral-Block Bound `a_B + e_B ≥ 2h` -/

def qCost {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Nat :=
  aB g s + eB g s

def LinInv {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Prop :=
  match valR g s with
  | .top => sumDistTop g s ≤ qCost g s
  | .neut => countNe g .neut s ≤ qCost g s + 1
  | .bot => countNe g .bot s ≤ qCost g s
  | .atom o b => countNe g (.atom o b) s ≤ qCost g s

theorem lin_inv_all {k n : Nat} (g : Cell k n) : (s : NNFTerm n) → LinInv g s
  | .lit v f => by
      dsimp only [LinInv, valR, evalNNF, embed]
      simp only [qCost, aB, eB, countNodes, Nat.add_zero]
      cases hrv : g.rep v with
      | none =>
          simp only [embedAtom, Mk.invPBool_neut]
          have hle : countNe g .neut (.lit v f) ≤ (List.finRange n).countP (fun i => decide (i = v)) := by
            unfold countNe Cell.neutralList; rw [List.countP_filter]
            apply countP_le_of_imp; intro w _ h
            have hne := (Bool.and_eq_true _ _ |>.mp h).1
            by_cases hwv : v = w
            · simp [hwv]
            · simp [evalNNF, embed, probeNeut, hwv, hrv, embedAtom, Mk.invPBool_neut] at hne
          rw [countP_eq_beq v _ (List.nodup_finRange n), if_pos (List.mem_finRange v)] at hle
          omega
      | some ob =>
          simp only [embedAtom, Mk.invPBool_atom]
          have : countNe g (.atom ob.1 (xor f ob.2)) (.lit v f) = 0 := by
            unfold countNe; rw [countP_eq_zero_iff]; intro w hw
            have hwB := (List.mem_filter.mp hw).2
            have hvw : v ≠ w := fun h => by subst h; unfold Cell.inB at hwB; rw [hrv] at hwB; cases hwB
            simp [evalNNF, embed, probeNeut, hvw, hrv, embedAtom, Mk.invPBool_atom]
          omega
  | .meet u v => by
      have ihu := lin_inv_all g u
      have ihv := lin_inv_all g v
      have hq : qCost g (.meet u v) = qCost g u + qCost g v +
          indNat (isABPair (valR g u) (valR g v)) + indNat (isEBPair (valR g u) (valR g v)) := by
        simp only [qCost, aB, eB, countNodes]; omega
      have hnt_u := countNe_le_sumDistTop g u
      have hnt_v := countNe_le_sumDistTop g v
      have hdt := sumDistTop_meet_le g u v
      have hcm := countNe_meet_le g (valR g u) (valR g v) u v
      have hbl : countNe g .bot (.meet u v) ≤ countNe g .bot u := by
        unfold countNe; apply countP_le_of_imp; intro w _ h
        simp only [evalNNF, Bool.not_eq_true'] at h ⊢
        exact decide_eq_false_iff_not.mpr fun hb => decide_eq_false_iff_not.mp h (by rw [hb, Mk.meet_bot_left])
      have hbr : countNe g .bot (.meet u v) ≤ countNe g .bot v := by
        unfold countNe; apply countP_le_of_imp; intro w _ h
        simp only [evalNNF, Bool.not_eq_true'] at h ⊢
        exact decide_eq_false_iff_not.mpr fun hb => decide_eq_false_iff_not.mp h (by rw [hb, Mk.meet_bot_right])
      dsimp only [LinInv, valR, evalNNF] at ihu ihv hq hcm ⊢
      generalize huv_u : evalNNF (embed g.rep) u = ux at ihu hq hcm ⊢
      generalize huv_v : evalNNF (embed g.rep) v = vx at ihv hq hcm ⊢
      cases ux with
      | bot => cases vx <;> simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_bot_left] at ihv hq ⊢ <;> omega
      | top =>
          cases vx with
          | bot | top | neut | atom _ _ =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_top_left] at ihv hq hcm ⊢; omega
      | neut =>
          cases vx with
          | bot | top | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_bot_right, Mk.meet_top_right, Mk.meet_self] at ihv hq hcm ⊢; omega
          | atom o s =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hq
              rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)] at hcm ⊢; omega
      | atom o1 s1 =>
          cases vx with
          | bot | top =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_bot_right, Mk.meet_top_right] at ihv hq hcm ⊢; omega
          | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hq
              rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)] at hcm ⊢; omega
          | atom o2 s2 =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hq
              by_cases he : Mk.atom o1 s1 = Mk.atom o2 s2
              · rw [he, Mk.meet_self] at hcm ⊢; rw [he] at ihu; omega
              · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he] at hcm ⊢; omega
  | .join u v => by
      have ihu := lin_inv_all g u
      have ihv := lin_inv_all g v
      have hq : qCost g (.join u v) = qCost g u + qCost g v +
          indNat (isABPair (valR g u) (valR g v)) + indNat (isEBPair (valR g u) (valR g v)) := by
        simp only [qCost, aB, eB, countNodes]; omega
      have hdl := sumDistTop_join_left g u v
      have hdr := sumDistTop_join_right g u v
      have hcj := countNe_join_le g (valR g u) (valR g v) u v
      have hja := fun (ha : Mk.isCarrierAtom (valR g u)) (hb : Mk.isCarrierAtom (valR g v))
                      (hne : valR g u ≠ valR g v) => sumDistTop_join_atoms g ha hb hne u v
      dsimp only [LinInv, valR, evalNNF] at ihu ihv hq hcj hja ⊢
      generalize huv_u : evalNNF (embed g.rep) u = ux at ihu hq hcj hja ⊢
      generalize huv_v : evalNNF (embed g.rep) v = vx at ihv hq hcj hja ⊢
      cases ux with
      | top => cases vx <;> simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_top_left] at ihv hq ⊢ <;> omega
      | bot =>
          cases vx with
          | bot | top | neut | atom _ _ =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_left] at ihv hq hcj ⊢; omega
      | neut =>
          cases vx with
          | bot | top | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_right, Mk.join_top_right, Mk.join_self] at ihv hq hcj ⊢; omega
          | atom o s =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hq
              rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
              have := hja trivial trivial (fun h => by cases h); omega
      | atom o1 s1 =>
          cases vx with
          | bot | top =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_right, Mk.join_top_right] at ihv hq hcj ⊢; omega
          | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hq
              rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
              have := hja trivial trivial (fun h => by cases h); omega
          | atom o2 s2 =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hq
              by_cases he : Mk.atom o1 s1 = Mk.atom o2 s2
              · rw [he, Mk.join_self] at hcj ⊢; rw [he] at ihu; omega
              · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]
                have := hja trivial trivial he; omega

theorem countNe_neut_le_qCost {k n : Nat} (g : Cell k n) (s : NNFTerm n) (hn : valR g s = .neut) :
    countNe g .neut s ≤ aB g s + eB g s + 1 := by
  have h := lin_inv_all g s; dsimp only [LinInv, qCost] at h; rw [hn] at h; exact h

/-- **Lemma L3 (Linear Neutral-Block Bound)**: `2h ≤ a_B(s) + e_B(s)`. -/
theorem aB_add_eB_ge_two_h {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) :
    2 * g.hLen ≤ aB g s + eB g s := by
  have htop : valR g s = .top := by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp
  have h := lin_inv_all g s; dsimp only [LinInv, qCost] at h; rw [htop] at h
  rw [sumDistTop_guard g s hs] at h; exact h

/-! ### 4. Lemma L2: `b = 1` Neutral-Block Budget `B_B ≥ 2h + 4` -/

/-- `x^{[σ]}`: assigns `atom o0 (σ v)` on `v ∈ B` and retains `g.rep` on `C`. -/
def probeSign {k n : Nat} (g : Cell k n) (σ : Fin n → Bool) : Word k n :=
  fun v => if g.inB v then some (g.blockOrbit ⟨0, g.hblocks_pos⟩, σ v) else g.rep v

/-- Constructive enumeration of all Boolean sign assignments restricted to coordinates `l`. -/
def enumSigns {n : Nat} : List (Fin n) → List (Fin n → Bool)
  | [] => [fun _ => false]
  | v :: vs =>
      let prev := enumSigns vs
      prev.map (fun σ i => if i = v then false else σ i) ++
      prev.map (fun σ i => if i = v then true else σ i)

private theorem enumSigns_ne_nil {n : Nat} : (l : List (Fin n)) → enumSigns l ≠ []
  | [] => by simp [enumSigns]
  | _ :: vs => by
      simp only [enumSigns]; intro h
      have h1 := List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1
      exact enumSigns_ne_nil vs h1

private theorem enumSigns_complete {n : Nat} (σ : Fin n → Bool) :
    (l : List (Fin n)) → ∃ σ' ∈ enumSigns l, ∀ i ∈ l, σ' i = σ i
  | [] => ⟨fun _ => false, List.Mem.head _, fun _ hm => by cases hm⟩
  | v :: vs => by
      obtain ⟨σ', hm, hag⟩ := enumSigns_complete σ vs
      cases hsv : σ v with
      | false =>
          refine ⟨fun i => if i = v then false else σ' i,
                  List.mem_append_left _ (List.mem_map.mpr ⟨σ', hm, rfl⟩), ?_⟩
          intro i hi; cases hi with
          | head => simp [hsv]
          | tail _ h => by_cases hiv : i = v <;> simp [hiv, hsv, hag i h]
      | true =>
          refine ⟨fun i => if i = v then true else σ' i,
                  List.mem_append_right _ (List.mem_map.mpr ⟨σ', hm, rfl⟩), ?_⟩
          intro i hi; cases hi with
          | head => simp [hsv]
          | tail _ h => by_cases hiv : i = v <;> simp [hiv, hsv, hag i h]

private theorem exists_of_all_false {α : Type} {p : α → Bool} :
    (l : List α) → l.all p = false → ∃ a ∈ l, p a = false
  | [], h => by cases h
  | a :: as, h => by
      cases hp : p a with
      | false => exact ⟨a, List.Mem.head _, hp⟩
      | true =>
          simp only [List.all_cons, hp, Bool.true_and] at h
          obtain ⟨x, hx, hpx⟩ := exists_of_all_false as h
          exact ⟨x, List.Mem.tail _ hx, hpx⟩

/-- Computable `β_b(s) ∈ {0, 1, 2}` for target sign `b` (`c = atom o0 b`, filter `↑c̄`). -/
def betaInd {k n : Nat} (g : Cell k n) (b : Bool) (s : NNFTerm n) : Nat :=
  let o0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
  let sigs := enumSigns g.neutralList
  let miss := fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) s)
  (if sigs.any miss then 1 else 0) + (if sigs.all miss then 1 else 0)

private theorem betaInd_le_two {k n : Nat} (g : Cell k n) (b : Bool) (s : NNFTerm n) :
    betaInd g b s ≤ 2 := by
  unfold betaInd; dsimp only; split <;> split <;> omega

private theorem betaInd_join_left {k n : Nat} (g : Cell k n) (b : Bool) (u v : NNFTerm n) :
    betaInd g b (.join u v) ≤ betaInd g b u := by
  let o0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
  have himp : ∀ σ, !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) (.join u v)) = true →
                   !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) u) = true := by
    intro σ h; simp only [evalNNF, Bool.not_eq_true'] at h ⊢
    exact (Mk.inUp_join_false (c := .atom o0 (!b)) trivial h).1
  unfold betaInd
  have h1 : (if (enumSigns g.neutralList).any (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) (.join u v))) then 1 else 0) ≤
            (if (enumSigns g.neutralList).any (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) u)) then 1 else 0) := by
    cases ha : (enumSigns g.neutralList).any (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) (.join u v)))
    · simp
    · obtain ⟨σ, hm, hp⟩ := List.any_eq_true.mp ha
      rw [if_pos (List.any_eq_true.mpr ⟨σ, hm, himp σ hp⟩)]; simp
  have h2 : (if (enumSigns g.neutralList).all (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) (.join u v))) then 1 else 0) ≤
            (if (enumSigns g.neutralList).all (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) u)) then 1 else 0) := by
    cases ha : (enumSigns g.neutralList).all (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) (.join u v)))
    · simp
    · have ha' : (enumSigns g.neutralList).all (fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) u)) = true :=
        List.all_eq_true.mpr (fun σ hm => himp σ (List.all_eq_true.mp ha σ hm))
      rw [ha']; simp
  dsimp only; dsimp only [o0] at h1 h2; omega

private theorem betaInd_join_right {k n : Nat} (g : Cell k n) (b : Bool) (u v : NNFTerm n) :
    betaInd g b (.join u v) ≤ betaInd g b v := by
  have heq : ∀ w : Word k n, evalNNF (embed w) (.join u v) = evalNNF (embed w) (.join v u) := fun _ => Mk.join_comm _ _
  have hb : betaInd g b (.join u v) = betaInd g b (.join v u) := by
    unfold betaInd; simp only [heq]
  rw [hb]; exact betaInd_join_left g b v u

private theorem betaInd_meet_le {k n : Nat} (g : Cell k n) (b : Bool) (u v : NNFTerm n) :
    betaInd g b (.meet u v) ≤ betaInd g b u + betaInd g b v := by
  let o0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
  let sigs := enumSigns g.neutralList
  let mu := fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) u)
  let mv := fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) v)
  let mm := fun σ => !Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) (.meet u v))
  have hm_eq : ∀ σ, mm σ = (mu σ || mv σ) := fun σ => by
    simp only [mm, mu, mv, evalNNF, Mk.inUp_meet (.atom o0 (!b)) _ _ trivial]
    cases Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) u) <;>
    cases Mk.inUp (.atom o0 (!b)) (evalNNF (embed (probeSign g σ)) v) <;> rfl
  have hany_all : ∀ p : (Fin n → Bool) → Bool, sigs.all p = true → sigs.any p = true := by
    intro p ha
    cases hs : sigs with
    | nil => exact absurd hs (enumSigns_ne_nil _)
    | cons σ0 _ =>
        exact List.any_eq_true.mpr ⟨σ0, List.Mem.head _,
          List.all_eq_true.mp (hs ▸ ha) σ0 (List.Mem.head _)⟩
  have h1 : (if sigs.any mm then 1 else 0) + (if sigs.all mm then 1 else 0) ≤
      (if sigs.any mu then 1 else 0) + (if sigs.all mu then 1 else 0) +
      ((if sigs.any mv then 1 else 0) + (if sigs.all mv then 1 else 0)) := by
    cases hau : sigs.any mu <;> cases hlu : sigs.all mu <;>
    cases hav : sigs.any mv <;> cases hlv : sigs.all mv <;>
    simp only [Bool.false_eq_true, ite_true, ite_false]
    all_goals first
      | (cases sigs.any mm <;> cases sigs.all mm <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega)
      | (have := hany_all mu hlu; rw [hau] at this; cases this)
      | (have := hany_all mv hlv; rw [hav] at this; cases this)
      | (cases ham : sigs.any mm
         · cases hlm : sigs.all mm
           · simp
           · have := hany_all mm hlm; rw [ham] at this; cases this
         · obtain ⟨σ, hs, hms⟩ := List.any_eq_true.mp ham
           rw [hm_eq] at hms
           rcases Bool.or_eq_true _ _ |>.mp hms with h | h
           · have : sigs.any mu = true := List.any_eq_true.mpr ⟨σ, hs, h⟩; rw [hau] at this; cases this
           · have : sigs.any mv = true := List.any_eq_true.mpr ⟨σ, hs, h⟩; rw [hav] at this; cases this)
      | (cases hlm : sigs.all mm
         · simp; split <;> omega
         · obtain ⟨σ, hs, hmu⟩ := exists_of_all_false sigs hlu
           have hms := List.all_eq_true.mp hlm σ hs
           rw [hm_eq, hmu, Bool.false_or] at hms
           have : sigs.any mv = true := List.any_eq_true.mpr ⟨σ, hs, hms⟩; rw [hav] at this; cases this)
      | (cases hlm : sigs.all mm
         · simp; split <;> omega
         · obtain ⟨σ, hs, hmv⟩ := exists_of_all_false sigs hlv
           have hms := List.all_eq_true.mp hlm σ hs
           rw [hm_eq, hmv, Bool.or_false] at hms
           have : sigs.any mu = true := List.any_eq_true.mpr ⟨σ, hs, hms⟩; rw [hau] at this; cases this)
  exact h1

private theorem betaInd_le_one_of_hit {k n : Nat} (g : Cell k n) (b : Bool) (s : NNFTerm n)
    (σ : Fin n → Bool)
    (hhit : Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!b)) (evalNNF (embed (probeSign g σ)) s) = true) :
    betaInd g b s ≤ 1 := by
  obtain ⟨σ', hm, hag⟩ := enumSigns_complete σ g.neutralList
  have hpeq : probeSign g σ' = probeSign g σ := by
    funext i; unfold probeSign
    cases hi : g.inB i
    · simp
    · simp [hag i (List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩)]
  have hall_f : (enumSigns g.neutralList).all
      (fun τ => !Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!b)) (evalNNF (embed (probeSign g τ)) s)) = false := by
    cases ha : (enumSigns g.neutralList).all _
    · rfl
    · have := List.all_eq_true.mp ha σ' hm; rw [hpeq, hhit] at this; cases this
  unfold betaInd; dsimp only; rw [hall_f]; simp only [Bool.false_eq_true, ite_false]; split <;> omega

def B1Inv {k n : Nat} (g : Cell k n) (s : NNFTerm n) : Prop :=
  match valR g s with
  | .top =>
      sumDistTop g s + betaInd g false s + betaInd g true s ≤ bB g s ∧
      (1 ≤ eB g s → sumDistTop g s + 1 ≤ bB g s)
  | .atom _ c =>
      countNe g (valR g s) s + betaInd g (!c) s ≤ bB g s ∧
      (1 ≤ eB g s → countNe g (valR g s) s + 1 ≤ bB g s)
  | .neut =>
      countNe g .neut s ≤ bB g s + 1 ∧
      (1 ≤ eB g s → countNe g .neut s ≤ bB g s)
  | .bot =>
      countNe g .bot s ≤ bB g s ∧
      (1 ≤ eB g s → countNe g .bot s + 1 ≤ bB g s)

private theorem b1_inv_clash {k n : Nat} (g : Cell k n) (hb : g.blocks = 1)
    (u v : NNFTerm n) (c : Bool)
    (hu : valR g u = .neut) (hv : valR g v = .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c)
    (ihu : countNe g .neut u ≤ bB g u + 1 ∧ (1 ≤ eB g u → countNe g .neut u ≤ bB g u))
    (ihv : countNe g (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c) v + betaInd g (!c) v ≤ bB g v)
    (hbb : bB g (.join u v) = bB g u + bB g v + 2) :
    sumDistTop g (.join u v) + betaInd g c (.join u v) + betaInd g (!c) (.join u v) ≤ bB g (.join u v) ∧
    sumDistTop g (.join u v) + 1 ≤ bB g (.join u v) := by
  have _ := hb
  have hdt := sumDistTop_join_atoms g (u0 := .neut) (v0 := .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c)
    trivial trivial (fun h => by cases h) u v
  have hbr := betaInd_join_right g (!c) u v
  have hbl2 := betaInd_le_two g c (.join u v)
  refine ⟨?_, by omega⟩
  by_cases hle : countNe g .neut u ≤ bB g u
  · omega
  · have heq : countNe g .neut u = bB g u + 1 := by omega
    have he0 : eB g u = 0 := by
      by_cases h : eB g u = 0
      · exact h
      · have := ihu.2 (by omega); omega
    have hbb_eq : bB g u = aB g u := by unfold bB; omega
    have hpure := (pure_e_term g u he0).2 hu
    have hcn_le := countNe_le_pureW g u he0 hu
    have hcard : (List.finRange n).countP (pureData g u).1 = aB g u + 1 := by omega
    let τ := (pureData g u).2
    let σ : Fin n → Bool := fun i => xor (τ i) (!c)
    have hue : evalNNF (embed (probeSign g σ)) u = .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!c) := by
      exact hpure.2.2.2 hcard (some (g.blockOrbit ⟨0, g.hblocks_pos⟩, !c)) (probeSign g σ)
        (fun i hi => by simp [probeSign, hi])
        (fun i hi => by
          have hiB := hpure.1 i hi
          simp only [probeSign, hiB, ite_true, invPRAtomBool, invPRAtom, σ, τ]
          cases (pureData g u).2 i <;> cases c <;> simp)
    have hup : Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!c))
        (evalNNF (embed (probeSign g σ)) (.join u v)) = true := by
      simp only [evalNNF, hue]
      exact Mk.inUp_join_of_left _ _ _ trivial (by simp [Mk.inUp])
    have hbl1 := betaInd_le_one_of_hit g c (.join u v) σ hup
    omega

local macro "b1_fin " a:ident b:ident eu:term:max ev:term:max : tactic => `(tactic| (
  have _ha1 := $a.1; have _hb1 := $b.1
  cases _heu : $eu with
  | zero =>
      cases _hev : $ev with
      | zero => clear $a $b; exact ⟨by omega, fun _ => by omega⟩
      | succ _ =>
          have _hb2 := $b.2 (by rw [_hev]; exact Nat.succ_le_succ (Nat.zero_le _))
          clear $a $b; exact ⟨by omega, fun _ => by omega⟩
  | succ _ =>
      have _ha2 := $a.2 (by rw [_heu]; exact Nat.succ_le_succ (Nat.zero_le _))
      cases _hev : $ev with
      | zero => clear $a $b; exact ⟨by omega, fun _ => by omega⟩
      | succ _ =>
          have _hb2 := $b.2 (by rw [_hev]; exact Nat.succ_le_succ (Nat.zero_le _))
          clear $a $b; exact ⟨by omega, fun _ => by omega⟩))

theorem b1_inv_all {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (s : NNFTerm n) → B1Inv g s
  | .lit v f => by
      dsimp only [B1Inv, valR, evalNNF, embed]
      simp only [bB, aB, eB, countNodes, Nat.mul_zero, Nat.add_zero]
      cases hrv : g.rep v with
      | none =>
          simp only [embedAtom, Mk.invPBool_neut]
          have hle : countNe g .neut (.lit v f) ≤ (List.finRange n).countP (fun i => decide (i = v)) := by
            unfold countNe Cell.neutralList; rw [List.countP_filter]
            apply countP_le_of_imp; intro w _ h
            have hne := (Bool.and_eq_true _ _ |>.mp h).1
            by_cases hwv : v = w
            · simp [hwv]
            · simp [evalNNF, embed, probeNeut, hwv, hrv, embedAtom, Mk.invPBool_neut] at hne
          rw [countP_eq_beq v _ (List.nodup_finRange n), if_pos (List.mem_finRange v)] at hle
          exact ⟨by omega, fun h => by omega⟩
      | some ob =>
          rcases ob with ⟨o, s⟩
          have ho_lt := g.orbit_lt_blocks v o s hrv
          have ho_eq : o = g.blockOrbit ⟨0, g.hblocks_pos⟩ := Fin.ext (by dsimp [Cell.blockOrbit]; omega)
          subst ho_eq
          simp only [embedAtom, Mk.invPBool_atom]
          have hcn0 : countNe g (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (xor f s)) (.lit v f) = 0 := by
            unfold countNe; rw [countP_eq_zero_iff]; intro w hw
            have hwB := (List.mem_filter.mp hw).2
            have hvw : v ≠ w := fun h => by subst h; unfold Cell.inB at hwB; rw [hrv] at hwB; cases hwB
            simp [evalNNF, embed, probeNeut, hvw, hrv, embedAtom, Mk.invPBool_atom]
          have hbf : g.inB v = false := by simp [Cell.inB, hrv]
          have hmiss0 : ∀ σ, Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!(!xor f s)))
              (evalNNF (embed (probeSign g σ)) (.lit v f)) = true := fun σ => by
            simp [evalNNF, embed, probeSign, hbf, hrv, embedAtom, Mk.invPBool_atom, Mk.inUp]
          have hbeta0 : betaInd g (!xor f s) (.lit v f) = 0 := by
            unfold betaInd
            have ha : (enumSigns g.neutralList).any (fun σ => !Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!(!xor f s)))
                (evalNNF (embed (probeSign g σ)) (.lit v f))) = false := by
              rw [List.any_eq_false]; intro σ _; rw [hmiss0 σ]; simp
            have hl : (enumSigns g.neutralList).all (fun σ => !Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!(!xor f s)))
                (evalNNF (embed (probeSign g σ)) (.lit v f))) = false := by
              cases hs : enumSigns g.neutralList with
              | nil => exact absurd hs (enumSigns_ne_nil _)
              | cons σ0 _ => simp only [List.all_cons, hmiss0 σ0, Bool.not_true, Bool.false_and]
            dsimp only; rw [ha, hl]; rfl
          exact ⟨by omega, fun h => by omega⟩
  | .meet u v => by
      have ihu := b1_inv_all g hb u
      have ihv := b1_inv_all g hb v
      have heb : eB g (.meet u v) = eB g u + eB g v + indNat (isEBPair (valR g u) (valR g v)) := by
        simp [eB, countNodes]
      have hbb : bB g (.meet u v) = bB g u + bB g v +
          indNat (isABPair (valR g u) (valR g v)) + 2 * indNat (isEBPair (valR g u) (valR g v)) := by
        simp only [bB, aB, eB, countNodes]; omega
      have hbu_def : bB g u = aB g u + 2 * eB g u := rfl
      have hbv_def : bB g v = aB g v + 2 * eB g v := rfl
      have hnt_u := countNe_le_sumDistTop g u
      have hnt_v := countNe_le_sumDistTop g v
      have hdt := sumDistTop_meet_le g u v
      have hcm := countNe_meet_le g (valR g u) (valR g v) u v
      have hbm : ∀ b, betaInd g b (.meet u v) ≤ betaInd g b u + betaInd g b v := fun b => betaInd_meet_le g b u v
      have hbl : countNe g .bot (.meet u v) ≤ countNe g .bot u := by
        unfold countNe; apply countP_le_of_imp; intro w _ h
        simp only [evalNNF, Bool.not_eq_true'] at h ⊢
        exact decide_eq_false_iff_not.mpr fun h1 => decide_eq_false_iff_not.mp h (by rw [h1, Mk.meet_bot_left])
      have hbr : countNe g .bot (.meet u v) ≤ countNe g .bot v := by
        unfold countNe; apply countP_le_of_imp; intro w _ h
        simp only [evalNNF, Bool.not_eq_true'] at h ⊢
        exact decide_eq_false_iff_not.mpr fun h1 => decide_eq_false_iff_not.mp h (by rw [h1, Mk.meet_bot_right])
      dsimp only [B1Inv, valR, evalNNF] at ihu ihv heb hbb hcm ⊢
      generalize hu : evalNNF (embed g.rep) u = ux at ihu heb hbb hcm ⊢
      generalize hv : evalNNF (embed g.rep) v = vx at ihv heb hbb hcm ⊢
      have hbm_f := hbm false; have hbm_t := hbm true
      cases ux with
      | bot =>
          cases vx <;> simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_bot_left] at ihu ihv heb hbb ⊢ <;>
            b1_fin ihu ihv (eB g u) (eB g v)
      | top =>
          cases vx with
          | bot | top | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_top_left] at ihu ihv heb hbb hcm ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
          | atom _ s =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_top_left] at ihu ihv heb hbb hcm ⊢
              cases s <;> simp only [Bool.not_false, Bool.not_true] at ihu ihv ⊢ <;> b1_fin ihu ihv (eB g u) (eB g v)
      | neut =>
          cases vx with
          | bot | top | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_bot_right, Mk.meet_top_right, Mk.meet_self] at ihu ihv heb hbb hcm ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
          | atom o s =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at heb hbb
              rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)] at hcm ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
      | atom o1 s1 =>
          cases vx with
          | bot =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_bot_right] at ihu ihv heb hbb hcm ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
          | top =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.meet_top_right] at ihu ihv heb hbb hcm ⊢
              cases s1 <;> simp only [Bool.not_false, Bool.not_true] at ihu ihv ⊢ <;> b1_fin ihu ihv (eB g u) (eB g v)
          | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at heb hbb
              rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)] at hcm ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
          | atom o2 s2 =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at heb hbb
              by_cases he : Mk.atom o1 s1 = Mk.atom o2 s2
              · rw [he, Mk.meet_self] at hcm ⊢; rw [he] at ihu
                have := hbm (!s2); b1_fin ihu ihv (eB g u) (eB g v)
              · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he] at hcm ⊢
                b1_fin ihu ihv (eB g u) (eB g v)
  | .join u v => by
      have ihu := b1_inv_all g hb u
      have ihv := b1_inv_all g hb v
      have hu_in := evalNNF_rep_inRgExt g u
      have hv_in := evalNNF_rep_inRgExt g v
      have heb : eB g (.join u v) = eB g u + eB g v + indNat (isEBPair (valR g u) (valR g v)) := by
        simp [eB, countNodes]
      have hbb : bB g (.join u v) = bB g u + bB g v +
          indNat (isABPair (valR g u) (valR g v)) + 2 * indNat (isEBPair (valR g u) (valR g v)) := by
        simp only [bB, aB, eB, countNodes]; omega
      have hbu_def : bB g u = aB g u + 2 * eB g u := rfl
      have hbv_def : bB g v = aB g v + 2 * eB g v := rfl
      have hdl := sumDistTop_join_left g u v
      have hdr := sumDistTop_join_right g u v
      have hcj := countNe_join_le g (valR g u) (valR g v) u v
      have hbjl : ∀ b, betaInd g b (.join u v) ≤ betaInd g b u := fun b => betaInd_join_left g b u v
      have hbjr : ∀ b, betaInd g b (.join u v) ≤ betaInd g b v := fun b => betaInd_join_right g b u v
      have hbjl_f := hbjl false; have hbjl_t := hbjl true
      have hbjr_f := hbjr false; have hbjr_t := hbjr true
      dsimp only [B1Inv, valR, evalNNF] at ihu ihv heb hbb hcj ⊢
      generalize hu : evalNNF (embed g.rep) u = ux at ihu heb hbb hcj hu_in ⊢
      generalize hv : evalNNF (embed g.rep) v = vx at ihv heb hbb hcj hv_in ⊢
      cases ux with
      | bot =>
          cases vx with
          | bot | top | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_left] at ihu ihv heb hbb hcj ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
          | atom _ s =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_left] at ihu ihv heb hbb hcj ⊢
              cases s <;> simp only [Bool.not_false, Bool.not_true] at ihu ihv ⊢ <;> b1_fin ihu ihv (eB g u) (eB g v)
      | top =>
          cases vx <;>
            simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_top_left] at ihu ihv heb hbb hcj ⊢ <;>
            b1_fin ihu ihv (eB g u) (eB g v)
      | neut =>
          cases vx with
          | bot | top | neut =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_right, Mk.join_top_right, Mk.join_self] at ihu ihv heb hbb hcj ⊢
              b1_fin ihu ihv (eB g u) (eB g v)
          | atom o c =>
              have hoeq : o = g.blockOrbit ⟨0, g.hblocks_pos⟩ := Fin.ext (by dsimp [InRgExt, Cell.blockOrbit] at hv_in ⊢; omega)
              subst hoeq
              rw [Mk.join_ne_atoms .neut (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c) trivial trivial (fun h => by cases h)]
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at heb hbb
              have hcl := b1_inv_clash g hb u v c hu hv ihu ihv.1 (by omega)
              cases c <;> simp only [Bool.not_false, Bool.not_true] at hcl <;> exact ⟨by have _hc1 := hcl.1; clear ihu ihv hcl; omega, fun _ => hcl.2⟩
      | atom o1 c1 =>
          have hoeq1 : o1 = g.blockOrbit ⟨0, g.hblocks_pos⟩ := Fin.ext (by dsimp [InRgExt, Cell.blockOrbit] at hu_in ⊢; omega)
          subst hoeq1
          cases vx with
          | bot | top =>
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_bot_right, Mk.join_top_right] at ihu ihv heb hbb hcj ⊢
              cases c1 <;> simp only [Bool.not_false, Bool.not_true] at ihu ihv ⊢ <;> b1_fin ihu ihv (eB g u) (eB g v)
          | neut =>
              rw [Mk.join_ne_atoms (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c1) .neut trivial trivial (fun h => by cases h)]
              have hcomm_dt : sumDistTop g (.join u v) = sumDistTop g (.join v u) := by
                unfold sumDistTop; apply sumNat_congr; intro w _; simp [evalNNF, Mk.join_comm]
              have hcomm_b : ∀ b, betaInd g b (.join u v) = betaInd g b (.join v u) := fun b => by
                have heq : ∀ w : Word k n, evalNNF (embed w) (.join u v) = evalNNF (embed w) (.join v u) := fun _ => Mk.join_comm _ _
                unfold betaInd; simp only [heq]
              have hvu_bb : bB g (.join v u) = bB g v + bB g u + 2 := by
                have hst : bB g (.join v u) = bB g v + bB g u +
                    indNat (isABPair (valR g v) (valR g u)) + 2 * indNat (isEBPair (valR g v) (valR g u)) := by
                  simp only [bB, aB, eB, countNodes]; omega
                dsimp only [valR] at hst; rw [hu, hv] at hst
                simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hst; omega
              have hcl := b1_inv_clash g hb v u c1 hv hu ihv ihu.1 hvu_bb
              rw [hcomm_dt, hcomm_b false, hcomm_b true]
              have hbbeq : bB g (.join v u) = bB g (.join u v) := by
                simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at hbb; omega
              simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true] at heb hbb
              cases c1 <;> simp only [Bool.not_false, Bool.not_true] at hcl <;> exact ⟨by have _hc1 := hcl.1; clear ihu ihv hcl; omega, fun _ => by have _hc2 := hcl.2; clear ihu ihv hcl; omega⟩
          | atom o2 c2 =>
              have hoeq2 : o2 = g.blockOrbit ⟨0, g.hblocks_pos⟩ := Fin.ext (by dsimp [InRgExt, Cell.blockOrbit] at hv_in ⊢; omega)
              subst hoeq2
              by_cases hc : c1 = c2
              · subst hc
                simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, ite_true, Mk.join_self] at ihu ihv heb hbb hcj ⊢
                cases c1 <;> simp only [Bool.not_false, Bool.not_true] at ihu ihv ⊢ <;> b1_fin ihu ihv (eB g u) (eB g v)
              · have hne : Mk.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c1 ≠ Mk.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c2 :=
                  fun h => hc (by injection h)
                rw [Mk.join_ne_atoms (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c1) (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c2) trivial trivial hne]
                have hdt' := sumDistTop_join_atoms g
                  (u0 := .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c1)
                  (v0 := .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c2) trivial trivial hne u v
                simp only [isABPair, isEBPair, indNat, Bool.false_eq_true, ite_false, Nat.add_zero] at heb hbb
                cases c1 <;> cases c2
                · exact absurd rfl hc
                · simp only [Bool.not_false, Bool.not_true] at ihu ihv; b1_fin ihu ihv (eB g u) (eB g v)
                · simp only [Bool.not_false, Bool.not_true] at ihu ihv; b1_fin ihu ihv (eB g u) (eB g v)
                · exact absurd rfl hc

/-- **Lemma L2 (`b = 1` Neutral-Block Budget)**: `2h + 4 ≤ B_B(s)` for `b = 1, h ≥ 1`. -/
theorem b1_neutral_budget {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (hb : g.blocks = 1) (hh : 1 ≤ g.hLen) :
    2 * g.hLen + 4 ≤ bB g s := by
  obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
  have htop : valR g s = .top := by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp
  have hinv := b1_inv_all g hb s; dsimp only [B1Inv] at hinv; rw [htop] at hinv
  have hdt := sumDistTop_guard g s hs
  have hbeta2 : ∀ b : Bool, betaInd g b s = 2 := by
    intro b
    have hall : ∀ σ, evalNNF (embed (probeSign g σ)) s = .bot := by
      intro σ
      have hnm : cellOfWord (probeSign g σ) ≠ some g :=
        not_match_of_support_diff g (i := v0)
          (Or.inr ⟨by simp [probeSign, hv0], g.embed_inB_true hv0⟩)
      have hnd : ¬ g.disjointSupport (probeSign g σ) :=
        not_disjoint_of_supp_some g g.hj0
          (by simp only [probeSign, g.hj0, Bool.false_eq_true, ite_false]; rw [Cell.j0, g.repCoord_val]; intro h; cases h)
      rw [hs, if_neg hnm, if_neg hnd]
    unfold betaInd
    have hl : (enumSigns g.neutralList).all
        (fun σ => !Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!b)) (evalNNF (embed (probeSign g σ)) s)) = true :=
      List.all_eq_true.mpr fun σ _ => by rw [hall σ]; rfl
    have ha : (enumSigns g.neutralList).any
        (fun σ => !Mk.inUp (.atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) (!b)) (evalNNF (embed (probeSign g σ)) s)) = true := by
      cases hs' : enumSigns g.neutralList with
      | nil => exact absurd hs' (enumSigns_ne_nil _)
      | cons σ0 _ => exact List.any_eq_true.mpr ⟨σ0, List.Mem.head _, by rw [hall σ0]; rfl⟩
    dsimp only; rw [ha, hl]; rfl
  rw [hdt, hbeta2 false, hbeta2 true] at hinv
  exact hinv.1

/-! ### 5. Lemma L4: Outer `e_B`-Clash Bound -/

/-- List of outer `e_B`-clashes `(E, isJoin, c)` without recursing into `e`-valued children. -/
def outerClashes {k n : Nat} (g : Cell k n) : NNFTerm n → List (NNFTerm n × Bool × Mk k)
  | .lit _ _ => []
  | .meet u v =>
      match valR g u, valR g v with
      | .neut, .atom o s => (u, false, .atom o s) :: outerClashes g v
      | .atom o s, .neut => (v, false, .atom o s) :: outerClashes g u
      | .neut, .bot => outerClashes g v
      | .bot, .neut => outerClashes g u
      | .neut, _ => []
      | _, .neut => []
      | _, _ => outerClashes g u ++ outerClashes g v
  | .join u v =>
      match valR g u, valR g v with
      | .neut, .atom o s => (u, true, .atom o s) :: outerClashes g v
      | .atom o s, .neut => (v, true, .atom o s) :: outerClashes g u
      | .neut, .top => outerClashes g v
      | .top, .neut => outerClashes g u
      | .neut, _ => []
      | _, .neut => []
      | _, _ => outerClashes g u ++ outerClashes g v

def isClashActive {k n : Nat} (x' : Word k n) (cl : NNFTerm n × Bool × Mk k) : Bool :=
  let v := evalNNF (embed x') cl.1
  if cl.2.1 then decide (v = .bot ∨ v = cl.2.2) else decide (v = .top ∨ v = cl.2.2)

private theorem outerClashes_spec {k n : Nat} (g : Cell k n) :
    (s : NNFTerm n) →
    (∀ cl ∈ outerClashes g s, valR g cl.1 = .neut ∧ Mk.isNonFixed cl.2.2) ∧
    (outerClashes g s).length + sumNat (fun cl => eB g cl.1) (outerClashes g s) ≤ eB g s ∧
    sumNat (fun cl => aB g cl.1) (outerClashes g s) ≤ aB g s
  | .lit _ _ => ⟨(fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _⟩
  | .meet u v => by
      obtain ⟨hu1, hu2, hu3⟩ := outerClashes_spec g u
      obtain ⟨hv1, hv2, hv3⟩ := outerClashes_spec g v
      have heb : eB g (.meet u v) = eB g u + eB g v + indNat (isEBPair (valR g u) (valR g v)) := by simp [eB, countNodes]
      have hab : aB g (.meet u v) = aB g u + aB g v + indNat (isABPair (valR g u) (valR g v)) := by simp [aB, countNodes]
      unfold outerClashes
      cases hu : valR g u <;> cases hv : valR g v <;>
        simp only [hu, hv, isEBPair, isABPair, indNat, sumNat, sumNat_append, Mk.isNonFixed,
                   List.length_cons, List.length_append, List.length_nil, Bool.false_eq_true, ite_true, ite_false] at heb hab ⊢
      all_goals refine ⟨fun cl hcl => ?_, by omega, by omega⟩
      all_goals first
        | (exfalso; exact List.not_mem_nil hcl)
        | (exact hu1 cl hcl)
        | (exact hv1 cl hcl)
        | (cases hcl with | head => exact ⟨hu, trivial⟩ | tail _ hm => exact hv1 cl hm)
        | (cases hcl with | head => exact ⟨hv, trivial⟩ | tail _ hm => exact hu1 cl hm)
        | (rcases List.mem_append.mp hcl with hm | hm; exact hu1 cl hm; exact hv1 cl hm)
  | .join u v => by
      obtain ⟨hu1, hu2, hu3⟩ := outerClashes_spec g u
      obtain ⟨hv1, hv2, hv3⟩ := outerClashes_spec g v
      have heb : eB g (.join u v) = eB g u + eB g v + indNat (isEBPair (valR g u) (valR g v)) := by simp [eB, countNodes]
      have hab : aB g (.join u v) = aB g u + aB g v + indNat (isABPair (valR g u) (valR g v)) := by simp [aB, countNodes]
      unfold outerClashes
      cases hu : valR g u <;> cases hv : valR g v <;>
        simp only [hu, hv, isEBPair, isABPair, indNat, sumNat, sumNat_append, Mk.isNonFixed,
                   List.length_cons, List.length_append, List.length_nil, Bool.false_eq_true, ite_true, ite_false] at heb hab ⊢
      all_goals refine ⟨fun cl hcl => ?_, by omega, by omega⟩
      all_goals first
        | (exfalso; exact List.not_mem_nil hcl)
        | (exact hu1 cl hcl)
        | (exact hv1 cl hcl)
        | (cases hcl with | head => exact ⟨hu, trivial⟩ | tail _ hm => exact hv1 cl hm)
        | (cases hcl with | head => exact ⟨hv, trivial⟩ | tail _ hm => exact hu1 cl hm)
        | (rcases List.mem_append.mp hcl with hm | hm; exact hu1 cl hm; exact hv1 cl hm)

private theorem hasseDist_clash_join {k : Nat} (o : Fin k) (s : Bool) (u' v' : Mk k) :
    hasseDist .top (Mk.join u' v') ≤
      (if u' = .bot ∨ u' = .atom o s then 1 else 0) + hasseDist (.atom o s) v' := by
  have hd2 := hasseDist_le_two (.top : Mk k) (Mk.join u' v')
  cases u' with
  | bot =>
      simp only [Mk.join_bot_left, true_or, ite_true]
      have := hasseDist_triangle (.top : Mk k) (.atom o s) v'
      have h1 : hasseDist (.top : Mk k) (.atom o s) = 1 := rfl; omega
  | top => simp [Mk.join_top_left, hasseDist_refl]
  | neut =>
      simp only [show (Mk.neut : Mk k) ≠ .bot from (fun h => by cases h),
                 show (Mk.neut : Mk k) ≠ .atom o s from (fun h => by cases h), or_self, ite_false, Nat.zero_add]
      cases v' with
      | bot => simp [Mk.join_bot_right, hasseDist, Mk.isCarrierAtomBool]
      | top => simp [Mk.join_top_right, hasseDist_refl]
      | neut => simp [Mk.join_self, hasseDist, Mk.isCarrierAtomBool]
      | atom o2 s2 => rw [Mk.join_ne_atoms .neut (.atom o2 s2) trivial trivial (fun h => by cases h), hasseDist_refl]; omega
  | atom o1 s1 =>
      by_cases he : Mk.atom o1 s1 = Mk.atom o s
      · rw [he]; simp only [or_true, ite_true]
        by_cases hv : v' = .atom o s
        · rw [hv, Mk.join_self]; simp [hasseDist, Mk.isCarrierAtomBool]
        · have := hasseDist_pos_of_ne (Ne.symm hv); rw [he] at hd2; omega
      · simp only [show (Mk.atom o1 s1 : Mk k) ≠ .bot from (fun h => by cases h), he, or_self, ite_false, Nat.zero_add]
        cases v' with
        | bot => simp [Mk.join_bot_right, hasseDist, Mk.isCarrierAtomBool]
        | top => simp [Mk.join_top_right, hasseDist_refl]
        | neut => rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h), hasseDist_refl]; omega
        | atom o2 s2 =>
            by_cases h12 : Mk.atom o1 s1 = Mk.atom o2 s2
            · rw [h12, Mk.join_self]; rw [h12] at he
              simp [hasseDist, Mk.isCarrierAtomBool, Ne.symm he]
            · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial h12, hasseDist_refl]; omega

private theorem hasseDist_clash_meet {k : Nat} (o : Fin k) (s : Bool) (u' v' : Mk k) :
    hasseDist .bot (Mk.meet u' v') ≤
      (if u' = .top ∨ u' = .atom o s then 1 else 0) + hasseDist (.atom o s) v' := by
  have hd2 := hasseDist_le_two (.bot : Mk k) (Mk.meet u' v')
  cases u' with
  | top =>
      simp only [Mk.meet_top_left, true_or, ite_true]
      have := hasseDist_triangle (.bot : Mk k) (.atom o s) v'
      have h1 : hasseDist (.bot : Mk k) (.atom o s) = 1 := rfl; omega
  | bot => simp [Mk.meet_bot_left, hasseDist_refl]
  | neut =>
      simp only [show (Mk.neut : Mk k) ≠ .top from (fun h => by cases h),
                 show (Mk.neut : Mk k) ≠ .atom o s from (fun h => by cases h), or_self, ite_false, Nat.zero_add]
      cases v' with
      | top => simp [Mk.meet_top_right, hasseDist, Mk.isCarrierAtomBool]
      | bot => simp [Mk.meet_bot_right, hasseDist_refl]
      | neut => simp [Mk.meet_self, hasseDist, Mk.isCarrierAtomBool]
      | atom o2 s2 => rw [Mk.meet_ne_atoms .neut (.atom o2 s2) trivial trivial (fun h => by cases h), hasseDist_refl]; omega
  | atom o1 s1 =>
      by_cases he : Mk.atom o1 s1 = Mk.atom o s
      · rw [he]; simp only [or_true, ite_true]
        by_cases hv : v' = .atom o s
        · rw [hv, Mk.meet_self]; simp [hasseDist, Mk.isCarrierAtomBool]
        · have := hasseDist_pos_of_ne (Ne.symm hv); rw [he] at hd2; omega
      · simp only [show (Mk.atom o1 s1 : Mk k) ≠ .top from (fun h => by cases h), he, or_self, ite_false, Nat.zero_add]
        cases v' with
        | top => simp [Mk.meet_top_right, hasseDist, Mk.isCarrierAtomBool]
        | bot => simp [Mk.meet_bot_right, hasseDist_refl]
        | neut => rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h), hasseDist_refl]; omega
        | atom o2 s2 =>
            by_cases h12 : Mk.atom o1 s1 = Mk.atom o2 s2
            · rw [h12, Mk.meet_self]; rw [h12] at he
              simp [hasseDist, Mk.isCarrierAtomBool, Ne.symm he]
            · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial h12, hasseDist_refl]; omega

private theorem hasseDist_le_active {k n : Nat} (g : Cell k n) (x' : Word k n)
    (hxC : ∀ i, g.inB i = false → x' i = g.rep i) :
    (s : NNFTerm n) → valR g s ≠ .neut →
    hasseDist (valR g s) (evalNNF (embed x') s) ≤ (outerClashes g s).countP (isClashActive x')
  | .lit v f, hne => by
      have hvb : g.inB v = false := by
        unfold Cell.inB
        cases hrv : g.rep v with
        | none => exfalso; apply hne; simp [valR, evalNNF, embed, hrv, embedAtom, Mk.invPBool_neut]
        | some _ => rfl
      simp [valR, evalNNF, embed, hxC v hvb, hasseDist_refl]
  | .meet u v, hne => by
      have ihu := hasseDist_le_active g x' hxC u
      have ihv := hasseDist_le_active g x' hxC v
      unfold outerClashes
      change hasseDist (Mk.meet (valR g u) (valR g v)) (Mk.meet (evalNNF (embed x') u) (evalNNF (embed x') v)) ≤ _
      cases hu : valR g u <;> cases hv : valR g v <;> dsimp only
      all_goals first
        | (exfalso; apply hne; change Mk.meet (valR g u) (valR g v) = .neut; rw [hu, hv]; exact Mk.meet_self .neut)
        | (exfalso; apply hne; change Mk.meet (valR g u) (valR g v) = .neut; rw [hu, hv]; exact Mk.meet_top_left .neut)
        | (exfalso; apply hne; change Mk.meet (valR g u) (valR g v) = .neut; rw [hu, hv]; exact Mk.meet_top_right .neut)
        | (rw [List.countP_append]
           have hs := hasseDist_subadd_meet (valR g u) (evalNNF (embed x') u) (valR g v) (evalNNF (embed x') v)
           rw [hu] at ihu hs; rw [hv] at ihv hs
           have h1 := ihu (fun h => by cases h); have h2 := ihv (fun h => by cases h); omega)
        | (rw [Mk.meet_bot_left]
           have := hasseDist_meet_left .bot (evalNNF (embed x') u) (evalNNF (embed x') v)
           rw [Mk.meet_bot_left] at this; rw [hu] at ihu; have := ihu (fun h => by cases h); omega)
        | (rw [Mk.meet_bot_right, Mk.meet_comm]
           have := hasseDist_meet_left .bot (evalNNF (embed x') v) (evalNNF (embed x') u)
           rw [Mk.meet_bot_left] at this; rw [hv] at ihv; have := ihv (fun h => by cases h); omega)
        | (rename_i o s
           rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
           simp only [List.countP_cons, isClashActive]
           have hc := hasseDist_clash_meet o s (evalNNF (embed x') u) (evalNNF (embed x') v)
           rw [hv] at ihv; have := ihv (fun h => by cases h)
           split at hc <;> rename_i hp <;> simp only [hp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega)
        | (rename_i o s
           rw [Mk.meet_ne_atoms (.atom o s) .neut trivial trivial (fun h => by cases h), Mk.meet_comm]
           simp only [List.countP_cons, isClashActive]
           have hc := hasseDist_clash_meet o s (evalNNF (embed x') v) (evalNNF (embed x') u)
           rw [hu] at ihu; have := ihu (fun h => by cases h)
           split at hc <;> rename_i hp <;> simp only [hp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega)
  | .join u v, hne => by
      have ihu := hasseDist_le_active g x' hxC u
      have ihv := hasseDist_le_active g x' hxC v
      unfold outerClashes
      change hasseDist (Mk.join (valR g u) (valR g v)) (Mk.join (evalNNF (embed x') u) (evalNNF (embed x') v)) ≤ _
      cases hu : valR g u <;> cases hv : valR g v <;> dsimp only
      all_goals first
        | (exfalso; apply hne; change Mk.join (valR g u) (valR g v) = .neut; rw [hu, hv]; exact Mk.join_self .neut)
        | (exfalso; apply hne; change Mk.join (valR g u) (valR g v) = .neut; rw [hu, hv]; exact Mk.join_bot_left .neut)
        | (exfalso; apply hne; change Mk.join (valR g u) (valR g v) = .neut; rw [hu, hv]; exact Mk.join_bot_right .neut)
        | (rw [List.countP_append]
           have hs := hasseDist_subadd_join (valR g u) (evalNNF (embed x') u) (valR g v) (evalNNF (embed x') v)
           rw [hu] at ihu hs; rw [hv] at ihv hs
           have h1 := ihu (fun h => by cases h); have h2 := ihv (fun h => by cases h); omega)
        | (rw [Mk.join_top_left]
           have := hasseDist_join_left .top (evalNNF (embed x') u) (evalNNF (embed x') v)
           rw [Mk.join_top_left] at this; rw [hu] at ihu; have := ihu (fun h => by cases h); omega)
        | (rw [Mk.join_top_right, Mk.join_comm]
           have := hasseDist_join_left .top (evalNNF (embed x') v) (evalNNF (embed x') u)
           rw [Mk.join_top_left] at this; rw [hv] at ihv; have := ihv (fun h => by cases h); omega)
        | (rename_i o s
           rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h)]
           simp only [List.countP_cons, isClashActive]
           have hc := hasseDist_clash_join o s (evalNNF (embed x') u) (evalNNF (embed x') v)
           rw [hv] at ihv; have := ihv (fun h => by cases h)
           split at hc <;> rename_i hp <;> simp only [hp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega)
        | (rename_i o s
           rw [Mk.join_ne_atoms (.atom o s) .neut trivial trivial (fun h => by cases h), Mk.join_comm]
           simp only [List.countP_cons, isClashActive]
           have hc := hasseDist_clash_join o s (evalNNF (embed x') v) (evalNNF (embed x') u)
           rw [hu] at ihu; have := ihu (fun h => by cases h)
           split at hc <;> rename_i hp <;> simp only [hp, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false] <;> omega)

private theorem pick_avoid_two {k : Nat} (hk : 2 ≤ k) (b1 b2 : Mk k) :
    ∃ (o : Fin k) (s : Bool), Mk.atom o s ≠ b1 ∧ Mk.atom o s ≠ b2 := by
  let f0 : Fin k := ⟨0, by omega⟩
  let f1 : Fin k := ⟨1, by omega⟩
  let c0 : Mk k := .atom f0 false
  let c1 : Mk k := .atom f0 true
  let c2 : Mk k := .atom f1 false
  have hfne : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  have h01 : c0 ≠ c1 := fun h => by injection h with _ hs; cases hs
  have h02 : c0 ≠ c2 := fun h => by injection h with ho _; exact hfne ho
  have h12 : c1 ≠ c2 := fun h => by injection h with ho _; exact hfne ho
  by_cases h0 : c0 ≠ b1 ∧ c0 ≠ b2
  · exact ⟨f0, false, h0⟩
  · by_cases h1 : c1 ≠ b1 ∧ c1 ≠ b2
    · exact ⟨f0, true, h1⟩
    · refine ⟨f1, false, ?_, ?_⟩
      · intro heq; rw [← heq] at h0 h1
        by_cases h2 : c0 = b2
        · rw [← h2] at h1; exact h1 ⟨h12, h01.symm⟩
        · exact h0 ⟨h02, h2⟩
      · intro heq; rw [← heq] at h0 h1
        by_cases h2 : c0 = b1
        · rw [← h2] at h1; exact h1 ⟨h01.symm, h12⟩
        · exact h0 ⟨h2, h02⟩

private theorem not_active_of_ne_atom {k n : Nat} (x' : Word k n)
    (cl : NNFTerm n × Bool × Mk k) {o : Fin k} {s : Bool}
    (heval : evalNNF (embed x') cl.1 = .atom o s) (hne : Mk.atom o s ≠ cl.2.2) :
    isClashActive x' cl = false := by
  unfold isClashActive; rw [heval]
  cases cl.2.1 <;> simp [hne]

/-- **Lemma L4 (Outer `e_B`-Clash Bound)**: `2h + 3 + 1_{h ≤ 5} ≤ B_B(s)` for `b ≥ 2, h ≥ 1`. -/
theorem outer_eB_clash_bound {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    2 * g.hLen + 3 + (if g.hLen ≤ 5 then 1 else 0) ≤ bB g s := by
  have hk : 2 ≤ k := Nat.le_trans hb (nonfixed_block_count_le g)
  have htop : valR g s = .top := by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp
  obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
  obtain ⟨hcl_spec, hcl_e, hcl_a⟩ := outerClashes_spec g s
  have hact_ge2 : ∀ x' : Word k n, (∀ i, g.inB i = false → x' i = g.rep i) →
      (∃ v, g.inB v = true ∧ x' v ≠ none) → 2 ≤ (outerClashes g s).countP (isClashActive x') := by
    intro x' hxC ⟨v, hvB, hxv⟩
    have hnm := not_match_of_support_diff g (i := v) (Or.inr ⟨hxv, g.embed_inB_true hvB⟩)
    have hnd := not_disjoint_of_supp_some g (x := x') g.hj0
      (by have hj := hxC g.j0 g.hj0; rw [hj]; unfold Cell.j0; rw [g.repCoord_val]; intro h; cases h)
    have hbot : evalNNF (embed x') s = .bot := by rw [hs, if_neg hnm, if_neg hnd]
    have hle := hasseDist_le_active g x' hxC s (by rw [htop]; intro h; cases h)
    rw [htop, hbot] at hle; exact hle
  have hlen_ge2 : 2 ≤ (outerClashes g s).length := by
    have ha := hact_ge2 (probeNeut g v0)
      (fun i hi => by
        have hiv : i ≠ v0 := fun h => by subst h; rw [hv0] at hi; cases hi
        simp [probeNeut, hiv])
      ⟨v0, hv0, by simp [probeNeut]⟩
    exact Nat.le_trans ha List.countP_le_length
  have hlin := aB_add_eB_ge_two_h g s hs
  by_cases hq2 : (outerClashes g s).length = 2
  · cases hol : outerClashes g s with
    | nil => rw [hol] at hq2; cases hq2
    | cons cl1 rest =>
        cases rest with
        | nil => rw [hol] at hq2; cases hq2
        | cons cl2 rest2 =>
            cases rest2 with
            | cons _ _ => rw [hol] at hq2; cases hq2
            | nil =>
                rw [hol] at hcl_spec hcl_e hcl_a hact_ge2
                have hcl_cost : ∀ cl, cl ∈ [cl1, cl2] → g.hLen ≤ bB g cl.1 := by
                  intro cl hm
                  have ⟨hn, hnf⟩ := hcl_spec cl hm
                  have hall_ne : countNe g .neut cl.1 = g.hLen := by
                    unfold countNe Cell.hLen; rw [List.countP_eq_length]; intro v hv
                    have hvB := (List.mem_filter.mp hv).2
                    have ha := hact_ge2 (probeNeut g v)
                      (fun i hi => by
                        have hiv : i ≠ v := fun h => by subst h; rw [hvB] at hi; cases hi
                        simp [probeNeut, hiv])
                      ⟨v, hvB, by simp [probeNeut]⟩
                    have hact_cl : isClashActive (probeNeut g v) cl = true := by
                      cases hm with
                      | head =>
                          cases h1 : isClashActive (probeNeut g v) cl1
                          · cases h2 : isClashActive (probeNeut g v) cl2 <;> simp [h1, h2] at ha
                          · rfl
                      | tail _ hm2 =>
                          cases hm2 with
                          | head =>
                              cases h2 : isClashActive (probeNeut g v) cl2
                              · cases h1 : isClashActive (probeNeut g v) cl1 <;> simp [h1, h2] at ha
                              · rfl
                          | tail _ hnil => cases hnil
                    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
                    intro heq; unfold isClashActive at hact_cl; rw [heq] at hact_cl
                    cases cl.2.1 <;> simp at hact_cl <;> rw [← hact_cl] at hnf <;> cases hnf
                  by_cases he : 1 ≤ eB g cl.1
                  · have := countNe_neut_le_qCost g cl.1 hn; unfold bB; omega
                  · have he0 : eB g cl.1 = 0 := by omega
                    have hpure := (pure_e_term g cl.1 he0).2 hn
                    have hcn := countNe_le_pureW g cl.1 he0 hn
                    have hw_le_h : (List.finRange n).countP (pureData g cl.1).1 ≤ g.hLen := by
                      unfold Cell.hLen Cell.neutralList; rw [length_filter_eq_countP]
                      exact countP_le_of_imp _ _ _ (fun i _ hi => hpure.1 i hi)
                    by_cases htight : (List.finRange n).countP (pureData g cl.1).1 = aB g cl.1 + 1
                    · exfalso
                      cases hcc : cl.2.2 with
                      | bot | top | neut => rw [hcc] at hnf; cases hnf
                      | atom oc sc =>
                          let τ := (pureData g cl.1).2
                          let x' : Word k n := fun i =>
                            if g.inB i then invPRAtomBool (τ i) (some (oc, !sc)) else g.rep i
                          have hev : evalNNF (embed x') cl.1 = .atom oc (!sc) :=
                            hpure.2.2.2 htight (some (oc, !sc)) x'
                              (fun i hi => by simp [x', hi])
                              (fun i hi => by dsimp only [x']; rw [if_pos (hpure.1 i hi)])
                          have hna := not_active_of_ne_atom x' cl hev (by rw [hcc]; intro h; injection h with _ hs'; cases sc <;> simp at hs')
                          have ha := hact_ge2 x' (fun i hi => by simp [x', hi])
                            ⟨v0, hv0, by simp only [x', hv0, ite_true, invPRAtomBool, invPRAtom]; cases τ v0 <;> intro h <;> cases h⟩
                          cases hm with
                          | head => cases h2 : isClashActive x' cl2 <;> simp [hna, h2] at ha
                          | tail _ hm2 => cases hm2 with
                            | head => cases h1 : isClashActive x' cl1 <;> simp [hna, h1] at ha
                            | tail _ hnil => cases hnil
                    · unfold bB; omega
                have h1 := hcl_cost cl1 (List.Mem.head _)
                have h2 := hcl_cost cl2 (List.Mem.tail _ (List.Mem.head _))
                simp only [List.length_cons, List.length_nil, sumNat, Nat.add_zero] at hcl_e hcl_a
                unfold bB at h1 h2 ⊢
                split <;> omega
  · have hq3 : 3 ≤ (outerClashes g s).length := by omega
    by_cases hh5 : g.hLen ≤ 5
    · simp only [hh5, ite_true]
      by_cases hgt : 2 * g.hLen + 4 ≤ bB g s
      · exact hgt
      · exfalso
        have hlen3 : (outerClashes g s).length = 3 := by unfold bB at hgt; omega
        cases hol : outerClashes g s with
        | nil => rw [hol] at hlen3; cases hlen3
        | cons cl1 r1 => cases r1 with
          | nil => rw [hol] at hlen3; cases hlen3
          | cons cl2 r2 => cases r2 with
            | nil => rw [hol] at hlen3; cases hlen3
            | cons cl3 r3 => cases r3 with
              | cons _ _ => rw [hol] at hlen3; cases hlen3
              | nil =>
                  rw [hol] at hcl_spec hcl_e hcl_a hact_ge2
                  simp only [List.length_cons, List.length_nil, sumNat, Nat.add_zero] at hcl_e hcl_a
                  have he0_all : eB g s = 3 ∧ aB g s = 2 * g.hLen - 3 ∧ 2 ≤ g.hLen ∧
                      eB g cl1.1 = 0 ∧ eB g cl2.1 = 0 ∧ eB g cl3.1 = 0 := by
                    unfold bB at hgt
                    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
                  have hp1 := (pure_e_term g cl1.1 he0_all.2.2.2.1).2 (hcl_spec cl1 (List.Mem.head _)).1
                  have hp2 := (pure_e_term g cl2.1 he0_all.2.2.2.2.1).2 (hcl_spec cl2 (List.Mem.tail _ (List.Mem.head _))).1
                  have hp3 := (pure_e_term g cl3.1 he0_all.2.2.2.2.2).2 (hcl_spec cl3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).1
                  let W1 := (pureData g cl1.1).1
                  let W2 := (pureData g cl2.1).1
                  let W3 := (pureData g cl3.1).1
                  have hdeg : ∀ v : Fin n, g.inB v = true → 2 ≤ indNat (W1 v) + indNat (W2 v) + indNat (W3 v) := by
                    intro v hvB
                    have hact_to_W : ∀ (cl : NNFTerm n × Bool × Mk k),
                        (∀ y1 y2 : Word k n, (∀ i, g.inB i = false → y1 i = g.rep i) →
                          (∀ i, g.inB i = false → y2 i = g.rep i) →
                          (∀ i, (pureData g cl.1).1 i = true → y1 i = y2 i) →
                          evalNNF (embed y1) cl.1 = evalNNF (embed y2) cl.1) →
                        valR g cl.1 = .neut → Mk.isNonFixed cl.2.2 →
                        isClashActive (probeNeut g v) cl = true → (pureData g cl.1).1 v = true := by
                      intro cl hdep hn hnf ha
                      cases hw : (pureData g cl.1).1 v
                      · exfalso
                        have heq := hdep (probeNeut g v) g.rep
                          (fun i hi => by
                            have hiv : i ≠ v := fun h => by subst h; rw [hvB] at hi; cases hi
                            simp [probeNeut, hiv])
                          (fun _ _ => rfl)
                          (fun i hi => by
                            have hiv : i ≠ v := fun h => by subst h; rw [hw] at hi; cases hi
                            simp [probeNeut, hiv])
                        have hn' : evalNNF (embed g.rep) cl.1 = .neut := hn
                        unfold isClashActive at ha; rw [heq, hn'] at ha
                        cases cl.2.1 <;> simp at ha <;> rw [← ha] at hnf <;> cases hnf
                      · rfl
                    have ha := hact_ge2 (probeNeut g v)
                      (fun i hi => by
                        have hiv : i ≠ v := fun h => by subst h; rw [hvB] at hi; cases hi
                        simp [probeNeut, hiv])
                      ⟨v, hvB, by simp [probeNeut]⟩
                    simp only [List.countP_cons, List.countP_nil] at ha
                    have i1 : (if isClashActive (probeNeut g v) cl1 then 1 else 0) ≤ indNat (W1 v) := by
                      cases h : isClashActive (probeNeut g v) cl1
                      · simp
                      · have hw1 := hact_to_W cl1 hp1.2.2.1 (hcl_spec cl1 (List.Mem.head _)).1 (hcl_spec cl1 (List.Mem.head _)).2 h
                        dsimp only [W1, indNat]; rw [hw1]; exact Nat.le_refl 1
                    have i2 : (if isClashActive (probeNeut g v) cl2 then 1 else 0) ≤ indNat (W2 v) := by
                      cases h : isClashActive (probeNeut g v) cl2
                      · simp
                      · have hw2 := hact_to_W cl2 hp2.2.2.1 (hcl_spec cl2 (List.Mem.tail _ (List.Mem.head _))).1 (hcl_spec cl2 (List.Mem.tail _ (List.Mem.head _))).2 h
                        dsimp only [W2, indNat]; rw [hw2]; exact Nat.le_refl 1
                    have i3 : (if isClashActive (probeNeut g v) cl3 then 1 else 0) ≤ indNat (W3 v) := by
                      cases h : isClashActive (probeNeut g v) cl3
                      · simp
                      · have hw3 := hact_to_W cl3 hp3.2.2.1 (hcl_spec cl3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).1 (hcl_spec cl3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).2 h
                        dsimp only [W3, indNat]; rw [hw3]; exact Nat.le_refl 1
                    omega
                  have hsum_deg : 2 * g.hLen ≤ (List.finRange n).countP W1 + (List.finRange n).countP W2 + (List.finRange n).countP W3 := by
                    simp only [Cell.hLen, Cell.neutralList, length_filter_eq_countP, countP_eq_sumNat, ← sumNat_add, ← sumNat_mul_left]
                    apply sumNat_le; intro v _
                    cases hv : g.inB v
                    · simp
                    · simp only [ite_true, Nat.mul_one]; exact hdeg v hv
                  have htight : (List.finRange n).countP W1 = aB g cl1.1 + 1 ∧
                      (List.finRange n).countP W2 = aB g cl2.1 + 1 ∧
                      (List.finRange n).countP W3 = aB g cl3.1 + 1 := by
                    have h1 := hp1.2.1; have h2 := hp2.2.1; have h3 := hp3.2.1
                    have ha_eq := he0_all.2.1; have hh2 := he0_all.2.2.1
                    clear hp1 hp2 hp3 he0_all
                    dsimp only [W1, W2, W3] at hsum_deg ⊢; exact ⟨by omega, by omega, by omega⟩
                  have hpair_sum : (List.finRange n).countP (fun v => W1 v && W2 v) +
                      (List.finRange n).countP (fun v => W2 v && W3 v) +
                      (List.finRange n).countP (fun v => W3 v && W1 v) ≤ g.hLen := by
                    have hsum_eq : sumNat (fun v => indNat (W1 v) + indNat (W2 v) + indNat (W3 v)) (List.finRange n) = 2 * g.hLen := by
                      have ht1 := htight.1; have ht2 := htight.2.1; have ht3 := htight.2.2
                      have ha_eq := he0_all.2.1; have hh2 := he0_all.2.2.1
                      clear hp1 hp2 hp3 he0_all htight
                      rw [sumNat_add, sumNat_add]; simp only [← countP_eq_sumNat, indNat]; omega
                    have hsum_exact : ∀ v : Fin n, g.inB v = true → indNat (W1 v) + indNat (W2 v) + indNat (W3 v) = 2 := by
                      intro v hvB
                      by_cases h2 : indNat (W1 v) + indNat (W2 v) + indNat (W3 v) = 2
                      · exact h2
                      · have h3 : 3 ≤ indNat (W1 v) + indNat (W2 v) + indNat (W3 v) := by have := hdeg v hvB; omega
                        have hle := sumNat_le
                          (fun w : Fin n => (if g.inB w then 2 else 0) + (if w = v then 1 else 0))
                          (fun w : Fin n => indNat (W1 w) + indNat (W2 w) + indNat (W3 w))
                          (List.finRange n)
                          (fun w _ => by
                            by_cases hwv : w = v
                            · subst hwv; simp [hvB]; omega
                            · cases hwb : g.inB w
                              · simp [hwv]
                              · simp only [ite_true, hwv, ite_false, Nat.add_zero]; exact hdeg w hwb)
                        rw [sumNat_add, sumNat_ite_eq v 1 _ (List.nodup_finRange n), if_pos (List.mem_finRange v)] at hle
                        have h2h : sumNat (fun w : Fin n => if g.inB w then 2 else 0) (List.finRange n) = 2 * g.hLen := by
                          simp only [Cell.hLen, Cell.neutralList, length_filter_eq_countP, countP_eq_sumNat, ← sumNat_mul_left]
                          apply sumNat_congr; intro w _; cases g.inB w <;> simp
                        omega
                    simp only [Cell.hLen, Cell.neutralList, length_filter_eq_countP, countP_eq_sumNat, ← sumNat_add]
                    apply sumNat_le; intro v _
                    cases hvb : g.inB v
                    · have h1f : W1 v = false := by cases h : W1 v; rfl; rw [hp1.1 v h] at hvb; cases hvb
                      have h2f : W2 v = false := by cases h : W2 v; rfl; rw [hp2.1 v h] at hvb; cases hvb
                      have h3f : W3 v = false := by cases h : W3 v; rfl; rw [hp3.1 v h] at hvb; cases hvb
                      simp [h1f, h2f, h3f]
                    · have he2 := hsum_exact v hvb
                      dsimp only [indNat] at he2
                      cases hw1 : W1 v <;> cases hw2 : W2 v <;> cases hw3 : W3 v <;>
                        simp only [hw1, hw2, hw3, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ite_true, ite_false] at he2 ⊢ <;> omega
                  have hkill : ∀ (cla clb clc : NNFTerm n × Bool × Mk k),
                      (∀ x' : Word k n, [cl1, cl2, cl3].countP (isClashActive x') =
                        [cla, clb, clc].countP (isClashActive x')) →
                      eB g cla.1 = 0 → eB g clb.1 = 0 →
                      valR g cla.1 = .neut → valR g clb.1 = .neut →
                      (List.finRange n).countP (pureData g cla.1).1 = aB g cla.1 + 1 →
                      (List.finRange n).countP (pureData g clb.1).1 = aB g clb.1 + 1 →
                      (∀ v, g.inB v = true → (pureData g cla.1).1 v = true ∨ (pureData g clb.1).1 v = true) →
                      (List.finRange n).countP (fun v => (pureData g cla.1).1 v && (pureData g clb.1).1 v) ≤ 1 →
                      False := by
                    intro cla clb clc hperm hea heb hna hnb hta htb hcov hinter
                    have hpa := (pure_e_term g cla.1 hea).2 hna
                    have hpb := (pure_e_term g clb.1 heb).2 hnb
                    let Wa := (pureData g cla.1).1; let τa := (pureData g cla.1).2
                    let Wb := (pureData g clb.1).1; let τb := (pureData g clb.1).2
                    have hpick : ∃ (oa ob : Fin k) (sa sb : Bool),
                        Mk.atom oa sa ≠ cla.2.2 ∧ Mk.atom ob sb ≠ clb.2.2 ∧
                        ∀ v, Wa v = true → Wb v = true →
                          invPRAtomBool (τa v) (some (oa, sa)) = invPRAtomBool (τb v) (some (ob, sb)) := by
                      cases hpos : (List.finRange n).find? (fun v => Wa v && Wb v) with
                      | none =>
                          obtain ⟨oa, sa, ha1, _⟩ := pick_avoid_two hk cla.2.2 cla.2.2
                          obtain ⟨ob, sb, hb1, _⟩ := pick_avoid_two hk clb.2.2 clb.2.2
                          refine ⟨oa, ob, sa, sb, ha1, hb1, fun v hva hvb => ?_⟩
                          have := List.find?_eq_none.mp hpos v (List.mem_finRange v); simp [hva, hvb] at this
                      | some u0 =>
                          have hu0 := List.find?_some hpos
                          let Δ := xor (τa u0) (τb u0)
                          obtain ⟨oa, sa, ha1, ha2⟩ := pick_avoid_two hk cla.2.2 (Mk.invPBool Δ clb.2.2)
                          refine ⟨oa, oa, sa, xor Δ sa, ha1, ?_, fun v hva hvb => ?_⟩
                          · intro heq; apply ha2
                            have h1 := congrArg (Mk.invPBool Δ) heq
                            rw [← h1, Mk.invPBool_atom]; apply congrArg (Mk.atom oa)
                            cases Δ <;> cases sa <;> rfl
                          · have hvu : v = u0 := by
                              by_cases he : v = u0
                              · exact he
                              · have hle := countP_le_of_imp
                                  (fun w : Fin n => decide (w = v) || decide (w = u0))
                                  (fun w => Wa w && Wb w) (List.finRange n)
                                  (fun w _ hw => by
                                    rcases Bool.or_eq_true _ _ |>.mp hw with h | h
                                    · rw [decide_eq_true_iff.mp h]; simp [hva, hvb]
                                    · rw [decide_eq_true_iff.mp h]; exact hu0)
                                have hor := countP_or_add_and (fun w : Fin n => decide (w = v)) (fun w : Fin n => decide (w = u0)) (List.finRange n)
                                have hand0 : (List.finRange n).countP (fun w => decide (w = v) && decide (w = u0)) = 0 := by
                                  rw [countP_eq_zero_iff]; intro w _
                                  by_cases h : w = v <;> simp [h, he]
                                rw [countP_eq_beq v _ (List.nodup_finRange n), countP_eq_beq u0 _ (List.nodup_finRange n),
                                    if_pos (List.mem_finRange v), if_pos (List.mem_finRange u0)] at hor
                                dsimp only [Wa, Wb] at hle; omega
                            subst hvu; simp only [invPRAtomBool, invPRAtom, Δ]
                            cases τa v <;> cases τb v <;> cases sa <;> rfl
                    obtain ⟨oa, ob, sa, sb, hnea, hneb, hagree⟩ := hpick
                    let x' : Word k n := fun i =>
                      if g.inB i then
                        if Wa i then invPRAtomBool (τa i) (some (oa, sa))
                        else invPRAtomBool (τb i) (some (ob, sb))
                      else g.rep i
                    have heva : evalNNF (embed x') cla.1 = .atom oa sa :=
                      hpa.2.2.2 hta (some (oa, sa)) x' (fun i hi => by simp [x', hi])
                        (fun i hi => by dsimp only [x', Wa, τa]; rw [if_pos (hpa.1 i hi), if_pos hi])
                    have hevb : evalNNF (embed x') clb.1 = .atom ob sb :=
                      hpb.2.2.2 htb (some (ob, sb)) x' (fun i hi => by simp [x', hi])
                        (fun i hi => by
                          simp only [x', hpb.1 i hi, ite_true]
                          cases hwa : Wa i
                          · rfl
                          · exact hagree i hwa hi)
                    have hna' := not_active_of_ne_atom x' cla heva hnea
                    have hnb' := not_active_of_ne_atom x' clb hevb hneb
                    have ha := hact_ge2 x' (fun i hi => by simp [x', hi])
                      ⟨v0, hv0, by
                        simp only [x', hv0, ite_true]
                        cases Wa v0 with
                        | true => simp only [ite_true, invPRAtomBool, invPRAtom]; cases τa v0 <;> (intro h; cases h)
                        | false => simp only [Bool.false_eq_true, ite_false, invPRAtomBool, invPRAtom]; cases τb v0 <;> (intro h; cases h)⟩
                    rw [hperm x'] at ha
                    cases hc3 : isClashActive x' clc <;> simp [hna', hnb', hc3] at ha
                  have hcov12 : ∀ v, g.inB v = true → W1 v = true ∨ W2 v = true := fun v hv => by
                    have h := hdeg v hv; dsimp only [indNat] at h
                    cases hw1 : W1 v <;> cases hw2 : W2 v <;> cases hw3 : W3 v <;>
                      simp only [hw1, hw2, hw3, Bool.false_eq_true, ite_true, ite_false, true_or, or_true] at h ⊢ <;> (exfalso; omega)
                  have hcov23 : ∀ v, g.inB v = true → W2 v = true ∨ W3 v = true := fun v hv => by
                    have h := hdeg v hv; dsimp only [indNat] at h
                    cases hw1 : W1 v <;> cases hw2 : W2 v <;> cases hw3 : W3 v <;>
                      simp only [hw1, hw2, hw3, Bool.false_eq_true, ite_true, ite_false, true_or, or_true] at h ⊢ <;> (exfalso; omega)
                  have hcov31 : ∀ v, g.inB v = true → W3 v = true ∨ W1 v = true := fun v hv => by
                    have h := hdeg v hv; dsimp only [indNat] at h
                    cases hw1 : W1 v <;> cases hw2 : W2 v <;> cases hw3 : W3 v <;>
                      simp only [hw1, hw2, hw3, Bool.false_eq_true, ite_true, ite_false, true_or, or_true] at h ⊢ <;> (exfalso; omega)
                  by_cases hi12 : (List.finRange n).countP (fun v => W1 v && W2 v) ≤ 1
                  · exact hkill cl1 cl2 cl3 (fun _ => rfl) he0_all.2.2.2.1 he0_all.2.2.2.2.1
                      (hcl_spec cl1 (List.Mem.head _)).1 (hcl_spec cl2 (List.Mem.tail _ (List.Mem.head _))).1
                      htight.1 htight.2.1 hcov12 hi12
                  · by_cases hi23 : (List.finRange n).countP (fun v => W2 v && W3 v) ≤ 1
                    · exact hkill cl2 cl3 cl1 (fun x' => by simp [List.countP_cons]; omega)
                        he0_all.2.2.2.2.1 he0_all.2.2.2.2.2
                        (hcl_spec cl2 (List.Mem.tail _ (List.Mem.head _))).1
                        (hcl_spec cl3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).1
                        htight.2.1 htight.2.2 hcov23 hi23
                    · exact hkill cl3 cl1 cl2 (fun x' => by simp [List.countP_cons]; omega)
                        he0_all.2.2.2.2.2 he0_all.2.2.2.1
                        (hcl_spec cl3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))).1
                        (hcl_spec cl1 (List.Mem.head _)).1
                        htight.2.2 htight.1 hcov31 (by have hh5' := hh5; clear hp1 hp2 hp3 he0_all htight; dsimp only [W1, W2, W3] at hpair_sum hi12 hi23; omega)
    · simp only [hh5, ite_false, Nat.add_zero]; unfold bB; omega

/-! ### 6. Lemma L5: Signed-Multigraph Component Bound (Full General `h ≥ 1`) -/

/-- Extract a canonical neutral representative `(v, σ)` for every `e`-valued subterm. -/
def neutRep {k n : Nat} (g : Cell k n) (v0 : Fin n) : NNFTerm n → Fin n × Bool
  | .lit v f => if g.inB v then (v, f) else (v0, false)
  | .meet u v =>
      match valR g u, valR g v with
      | .neut, .neut => neutRep g v0 u
      | .neut, .top => neutRep g v0 u
      | .top, .neut => neutRep g v0 v
      | _, _ => (v0, false)
  | .join u v =>
      match valR g u, valR g v with
      | .neut, .neut => neutRep g v0 u
      | .neut, .bot => neutRep g v0 u
      | .bot, .neut => neutRep g v0 v
      | _, _ => (v0, false)

private theorem neutRep_inB {k n : Nat} (g : Cell k n) (v0 : Fin n) (hv0 : g.inB v0 = true) :
    (s : NNFTerm n) → g.inB (neutRep g v0 s).1 = true
  | .lit v f => by unfold neutRep; split <;> simp_all
  | .meet u v => by
      unfold neutRep; cases valR g u <;> cases valR g v <;>
        first | exact hv0 | exact neutRep_inB g v0 hv0 u | exact neutRep_inB g v0 hv0 v
  | .join u v => by
      unfold neutRep; cases valR g u <;> cases valR g v <;>
        first | exact hv0 | exact neutRep_inB g v0 hv0 u | exact neutRep_inB g v0 hv0 v

/-- Signed edges extracted from `a_B`-nodes of `s`. -/
def aBEdges {k n : Nat} (g : Cell k n) (v0 : Fin n) : NNFTerm n → List (Fin n × Fin n × Bool)
  | .lit _ _ => []
  | .meet u v =>
      aBEdges g v0 u ++ aBEdges g v0 v ++
      (match valR g u, valR g v with
       | .neut, .neut => [((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2)]
       | _, _ => [])
  | .join u v =>
      aBEdges g v0 u ++ aBEdges g v0 v ++
      (match valR g u, valR g v with
       | .neut, .neut => [((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2)]
       | _, _ => [])

private theorem aBEdges_length {k n : Nat} (g : Cell k n) (v0 : Fin n) :
    (s : NNFTerm n) → (aBEdges g v0 s).length = aB g s
  | .lit _ _ => rfl
  | .meet u v => by
      simp only [aBEdges, aB, countNodes, List.length_append, aBEdges_length g v0 u, aBEdges_length g v0 v]
      cases valR g u <;> cases valR g v <;> rfl
  | .join u v => by
      simp only [aBEdges, aB, countNodes, List.length_append, aBEdges_length g v0 u, aBEdges_length g v0 v]
      cases valR g u <;> cases valR g v <;> rfl

private theorem aBEdges_inB {k n : Nat} (g : Cell k n) (v0 : Fin n) (hv0 : g.inB v0 = true) :
    (s : NNFTerm n) → ∀ e ∈ aBEdges g v0 s, g.inB e.1 = true ∧ g.inB e.2.1 = true
  | .lit _ _, _, h => by cases h
  | .meet u v, e, he => by
      simp only [aBEdges, List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · exact aBEdges_inB g v0 hv0 u e h1
      · exact aBEdges_inB g v0 hv0 v e h2
      · cases hu : valR g u <;> cases hv : valR g v <;> simp only [hu, hv, List.not_mem_nil, List.mem_singleton] at h3
        rw [h3]; exact ⟨neutRep_inB g v0 hv0 u, neutRep_inB g v0 hv0 v⟩
  | .join u v, e, he => by
      simp only [aBEdges, List.mem_append] at he
      rcases he with (h1 | h2) | h3
      · exact aBEdges_inB g v0 hv0 u e h1
      · exact aBEdges_inB g v0 hv0 v e h2
      · cases hu : valR g u <;> cases hv : valR g v <;> simp only [hu, hv, List.not_mem_nil, List.mem_singleton] at h3
        rw [h3]; exact ⟨neutRep_inB g v0 hv0 u, neutRep_inB g v0 hv0 v⟩

/-- Constructive flat signed union-find maintaining a spanning forest, relative signs,
    and per-component surplus (cycle) edge counts. -/
private structure SignUF (n : Nat) where
  comp      : Fin n → Nat
  sgn       : Fin n → Bool
  extra     : Nat → Nat
  treeEdges : Nat

private def SignUF.init (n : Nat) : SignUF n where
  comp v := v.val
  sgn _ := false
  extra _ := 0
  treeEdges := 0

private def SignUF.insertEdge {n : Nat} (st : SignUF n) (e : Fin n × Fin n × Bool) : SignUF n :=
  let u := e.1; let v := e.2.1; let σ := e.2.2
  let cu := st.comp u; let cv := st.comp v
  if cu = cv then
    { st with extra := fun r => if r = cu then st.extra r + 1 else st.extra r }
  else
    let flip := xor (st.sgn u) (xor (st.sgn v) σ)
    { comp := fun w => if st.comp w = cu then cv else st.comp w
      sgn := fun w => if st.comp w = cu then xor (st.sgn w) flip else st.sgn w
      extra := fun r => if r = cv then st.extra cv + st.extra cu else if r = cu then 0 else st.extra r
      treeEdges := st.treeEdges + 1 }

private def SignUF.isRoot {n : Nat} (inB : Fin n → Bool) (st : SignUF n) (r : Nat) : Bool :=
  (List.finRange n).any (fun v => inB v && decide (st.comp v = r))

private def isFrustEdge {n : Nat} (comp : Fin n → Nat) (sgn : Fin n → Bool) (r : Nat)
    (e : Fin n × Fin n × Bool) : Bool :=
  decide (comp e.1 = r ∧ xor (sgn e.1) (sgn e.2.1) ≠ e.2.2)

private def UFInv {k n : Nat} (g : Cell k n) (edges : List (Fin n × Fin n × Bool)) (st : SignUF n) : Prop :=
  (∀ v : Fin n, g.inB v = true → st.comp v < n) ∧
  (List.range n).countP (SignUF.isRoot g.inB st) + st.treeEdges = g.hLen ∧
  (∀ e ∈ edges, st.comp e.1 = st.comp e.2.1) ∧
  (∀ r : Nat, edges.countP (isFrustEdge st.comp st.sgn r) ≤ st.extra r) ∧
  st.treeEdges + sumNat st.extra (List.range n) = edges.length ∧
  (∀ r : Nat, SignUF.isRoot g.inB st r = false → st.extra r = 0)

private theorem uf_inv_init {k n : Nat} (g : Cell k n) : UFInv g [] (SignUF.init n) := by
  refine ⟨fun v _ => v.isLt, ?_, (fun _ h => by cases h), fun _ => Nat.zero_le _, ?_, fun _ _ => rfl⟩
  · simp only [SignUF.init, Nat.add_zero]
    have hrf : ∀ m : Nat, (List.finRange m).map Fin.val = List.range m := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
          rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map,
              show (Fin.val ∘ @Fin.castSucc m) = Fin.val from rfl, ih, List.range_succ]; rfl
    have h1 : (List.range n).countP (SignUF.isRoot g.inB (SignUF.init n)) =
        (List.finRange n).countP (fun v => SignUF.isRoot g.inB (SignUF.init n) v.val) := by
      rw [← hrf n, List.countP_map]; rfl
    change (List.range n).countP (SignUF.isRoot g.inB (SignUF.init n)) = g.hLen
    rw [h1]; unfold Cell.hLen Cell.neutralList; rw [length_filter_eq_countP]
    rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro v _
    have hr : SignUF.isRoot g.inB (SignUF.init n) v.val = g.inB v := by
      unfold SignUF.isRoot SignUF.init
      cases hv : g.inB v
      · rw [List.any_eq_false]; intro w _
        by_cases hwv : w.val = v.val
        · rw [Fin.ext hwv, hv]; simp
        · simp [hwv]
      · exact List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [hv]⟩
    rw [hr]
  · simp [SignUF.init, sumNat_const]

private theorem uf_inv_insert {k n : Nat} (g : Cell k n)
    (edges : List (Fin n × Fin n × Bool)) (st : SignUF n) (e : Fin n × Fin n × Bool)
    (he : g.inB e.1 = true ∧ g.inB e.2.1 = true) (hinv : UFInv g edges st) :
    UFInv g (e :: edges) (st.insertEdge e) := by
  obtain ⟨hlt, hrc, hcl, hfr, htot, hzero⟩ := hinv
  rcases e with ⟨u, v, σ⟩
  rcases he with ⟨huB, hvB⟩
  unfold SignUF.insertEdge; dsimp only
  by_cases hsame : st.comp u = st.comp v
  · rw [if_pos hsame]
    have hcu_mem : st.comp u ∈ List.range n := List.mem_range.mpr (hlt u huB)
    refine ⟨hlt, hrc, fun e' hm => by cases hm with | head => exact hsame | tail _ h => exact hcl e' h,
      fun r => ?_, ?_, fun r hr => ?_⟩
    · simp only [List.countP_cons]; have := hfr r
      change edges.countP (isFrustEdge st.comp st.sgn r) + (if isFrustEdge st.comp st.sgn r (u, v, σ) = true then 1 else 0) ≤
        if r = st.comp u then st.extra r + 1 else st.extra r
      by_cases hrc' : r = st.comp u
      · rw [if_pos hrc']; split <;> omega
      · rw [if_neg hrc']
        have hf0 : isFrustEdge st.comp st.sgn r (u, v, σ) = false := decide_eq_false (fun h => hrc' h.1.symm)
        rw [hf0]; simp only [Bool.false_eq_true, ite_false]; omega
    · have hs : sumNat (fun r => if r = st.comp u then st.extra r + 1 else st.extra r) (List.range n) =
          sumNat st.extra (List.range n) + sumNat (fun r => if r = st.comp u then 1 else 0) (List.range n) := by
        rw [← sumNat_add]; apply sumNat_congr; intro r _; split <;> omega
      change st.treeEdges + sumNat (fun r => if r = st.comp u then st.extra r + 1 else st.extra r) (List.range n) = ((u, v, σ) :: edges).length
      rw [hs, sumNat_ite_eq (st.comp u) 1 _ (nodup_range_cf _), if_pos hcu_mem, List.length_cons]; omega
    · change SignUF.isRoot g.inB st r = false at hr
      change (if r = st.comp u then st.extra r + 1 else st.extra r) = 0
      have hne : r ≠ st.comp u := fun h => by
        subst h
        have ht : SignUF.isRoot g.inB st (st.comp u) = true :=
          List.any_eq_true.mpr ⟨u, List.mem_finRange u, by simp [huB]⟩
        rw [ht] at hr; cases hr
      rw [if_neg hne]; exact hzero r hr
  · simp only [hsame, ite_false]
    let cu := st.comp u; let cv := st.comp v
    let flip := xor (st.sgn u) (xor (st.sgn v) σ)
    let st' : SignUF n := {
      comp := fun w => if st.comp w = cu then cv else st.comp w
      sgn := fun w => if st.comp w = cu then xor (st.sgn w) flip else st.sgn w
      extra := fun r => if r = cv then st.extra cv + st.extra cu else if r = cu then 0 else st.extra r
      treeEdges := st.treeEdges + 1 }
    have hcu_lt : cu < n := hlt u huB
    have hcv_lt : cv < n := hlt v hvB
    have hcu_mem : cu ∈ List.range n := List.mem_range.mpr hcu_lt
    have hcv_mem : cv ∈ List.range n := List.mem_range.mpr hcv_lt
    have hcu_ne_cv : cu ≠ cv := hsame
    have hcv_ne_cu : cv ≠ cu := Ne.symm hsame
    have hroot_eq : ∀ r : Nat, SignUF.isRoot g.inB st' r =
        if r = cu then false else SignUF.isRoot g.inB st r := by
      intro r; unfold SignUF.isRoot
      by_cases hrc' : r = cu
      · subst hrc'; simp only [ite_true]; rw [List.any_eq_false]; intro w _
        dsimp only [st']; by_cases hw : st.comp w = cu <;> simp [hw, hcv_ne_cu]
      · simp only [hrc', ite_false]
        by_cases hrv' : r = cv
        · subst hrv'
          have h1 : (List.finRange n).any (fun w => g.inB w && decide (st'.comp w = cv)) = true :=
            List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [hvB, st', cv]⟩
          have h2 : (List.finRange n).any (fun w => g.inB w && decide (st.comp w = cv)) = true :=
            List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [hvB, cv]⟩
          rw [h1, h2]
        · cases hs' : (List.finRange n).any (fun w => g.inB w && decide (st.comp w = r))
          · rw [List.any_eq_false]; intro w _
            have hf := List.any_eq_false.mp hs' w (List.mem_finRange w)
            dsimp only [st']
            by_cases hw : st.comp w = cu
            · simp [hw, Ne.symm hrv']
            · simpa [hw] using hf
          · obtain ⟨w, hw, hwp⟩ := List.any_eq_true.mp hs'
            obtain ⟨hwB, hwr⟩ := Bool.and_eq_true _ _ |>.mp hwp
            have hwr' := decide_eq_true_iff.mp hwr
            exact List.any_eq_true.mpr ⟨w, hw, by simp [hwB, st', hwr', hrc']⟩
    refine ⟨fun w hw => by dsimp only [st']; split; exact hcv_lt; exact hlt w hw, ?_, ?_, ?_, ?_, ?_⟩
    · have hcu_r : SignUF.isRoot g.inB st cu = true :=
        List.any_eq_true.mpr ⟨u, List.mem_finRange u, by simp [huB, cu]⟩
      have hsum : (List.range n).countP (SignUF.isRoot g.inB st') + 1 =
          (List.range n).countP (SignUF.isRoot g.inB st) := by
        rw [countP_eq_sumNat, countP_eq_sumNat]
        have hstep1 : sumNat (fun r => if r = cu then 1 else 0) (List.range n) = 1 := by
          rw [sumNat_ite_eq cu 1 (List.range n) (nodup_range_cf _)]; simp only [hcu_mem, ite_true]
        apply Eq.trans (congrArg (fun t => _ + t) hstep1.symm)
        rw [← sumNat_add]; apply sumNat_congr; intro r _
        rw [hroot_eq r]; by_cases h : r = cu
        · subst h; simp only [ite_true, hcu_r, Bool.false_eq_true, ite_false, Nat.zero_add]
        · simp only [h, ite_false, Nat.add_zero]
      change (List.range n).countP (SignUF.isRoot g.inB st') + (st.treeEdges + 1) = g.hLen
      omega
    · intro e' hm; cases hm with
      | head => simp [cu, cv]
      | tail _ h =>
          have he := hcl e' h; dsimp only; rw [he]
    · intro r; simp only [List.countP_cons]
      have hnew0 : isFrustEdge st'.comp st'.sgn r (u, v, σ) = false := by
        unfold isFrustEdge; dsimp only [st', flip]
        change decide ((if cu = cu then cv else cu) = r ∧
          ((if cu = cu then xor (st.sgn u) (xor (st.sgn u) (xor (st.sgn v) σ)) else st.sgn u) ^^
           (if cv = cu then xor (st.sgn v) (xor (st.sgn u) (xor (st.sgn v) σ)) else st.sgn v)) ≠ σ) = false
        simp only [ite_true, hcv_ne_cu, ite_false]
        have hx : xor (xor (st.sgn u) (xor (st.sgn u) (xor (st.sgn v) σ))) (st.sgn v) = σ := by
          cases st.sgn u <;> cases st.sgn v <;> cases σ <;> rfl
        rw [hx]; exact decide_eq_false (fun h => h.2 rfl)
      have hfr_eq : ∀ e' ∈ edges,
          isFrustEdge st'.comp st'.sgn r e' =
            if r = cv then isFrustEdge st.comp st.sgn cv e' || isFrustEdge st.comp st.sgn cu e'
            else if r = cu then false
            else isFrustEdge st.comp st.sgn r e' := by
        intro e' hm; have he := hcl e' hm
        unfold isFrustEdge; dsimp only [st']
        simp only [he]
        by_cases hw : st.comp e'.2.1 = cu
        · simp only [hw, ite_true]
          have hx : xor (xor (st.sgn e'.1) flip) (xor (st.sgn e'.2.1) flip) = xor (st.sgn e'.1) (st.sgn e'.2.1) := by
            cases st.sgn e'.1 <;> cases st.sgn e'.2.1 <;> cases flip <;> rfl
          simp only [hx]
          by_cases hrv' : r = cv
          · subst hrv'; simp
          · by_cases hrc' : r = cu
            · rw [hrc', if_neg hcu_ne_cv, if_pos rfl]; exact decide_eq_false (fun h => hcv_ne_cu h.1)
            · rw [if_neg hrv', if_neg hrc']
              rw [decide_eq_false (fun h => hrv' h.1.symm), decide_eq_false (fun h => hrc' h.1.symm)]
        · simp only [hw, ite_false]
          by_cases hrv' : r = cv
          · rw [hrv', if_pos rfl]; simp [hw]
          · by_cases hrc' : r = cu
            · rw [hrc', if_neg hcu_ne_cv, if_pos rfl]; exact decide_eq_false (fun h => hw h.1)
            · rw [if_neg hrv', if_neg hrc']
      change (edges.countP (isFrustEdge st'.comp st'.sgn r) +
              if isFrustEdge st'.comp st'.sgn r (u, v, σ) = true then 1 else 0) ≤ st'.extra r
      rw [hnew0]; simp only [Bool.false_eq_true, ite_false]
      have hc_eq : edges.countP (isFrustEdge st'.comp st'.sgn r) =
          edges.countP (fun e' =>
            if r = cv then isFrustEdge st.comp st.sgn cv e' || isFrustEdge st.comp st.sgn cu e'
            else if r = cu then false
            else isFrustEdge st.comp st.sgn r e') := by
        rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro e' hm; rw [hfr_eq e' hm]
      rw [hc_eq]; dsimp only [st']
      by_cases hrv' : r = cv
      · subst hrv'; simp only [ite_true]
        have hor := countP_or_add_and (isFrustEdge st.comp st.sgn cv) (isFrustEdge st.comp st.sgn cu) edges
        have := hfr cv; have := hfr cu; omega
      · by_cases hrc' : r = cu
        · simp only [hrc', hcu_ne_cv, ite_false, ite_true, Nat.add_zero, countP_false_eq_zero]; exact Nat.zero_le _
        · simp only [hrv', hrc', ite_false]; exact hfr r
    · have hs : sumNat (fun r => if r = cv then st.extra cv + st.extra cu else if r = cu then 0 else st.extra r) (List.range n) +
          sumNat (fun r => if r = cu then st.extra cu else 0) (List.range n) =
          sumNat st.extra (List.range n) + sumNat (fun r => if r = cv then st.extra cu else 0) (List.range n) := by
        rw [← sumNat_add, ← sumNat_add]; apply sumNat_congr; intro r _
        by_cases h1 : r = cv
        · subst h1; simp [hcv_ne_cu]
        · by_cases h2 : r = cu
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [sumNat_ite_eq cu _ _ (nodup_range_cf _), sumNat_ite_eq cv _ _ (nodup_range_cf _),
          if_pos hcu_mem, if_pos hcv_mem] at hs
      change (st.treeEdges + 1) + sumNat (fun r => if r = cv then st.extra cv + st.extra cu else if r = cu then 0 else st.extra r) (List.range n) = ((u, v, σ) :: edges).length
      rw [List.length_cons]; omega
    · intro r hr
      change SignUF.isRoot g.inB st' r = false at hr
      rw [hroot_eq r] at hr
      change (if r = cv then st.extra cv + st.extra cu else if r = cu then 0 else st.extra r) = 0
      by_cases hrc' : r = cu
      · subst hrc'; simp [hcu_ne_cv]
      · simp only [hrc', ite_false] at hr ⊢
        by_cases hrv' : r = cv
        · subst hrv'
          have : SignUF.isRoot g.inB st cv = true :=
            List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [hvB, cv]⟩
          rw [this] at hr; cases hr
        · simp only [hrv', ite_false]; exact hzero r hr

private def buildUF {n : Nat} : List (Fin n × Fin n × Bool) → SignUF n
  | [] => SignUF.init n
  | e :: es => (buildUF es).insertEdge e

private theorem buildUF_inv {k n : Nat} (g : Cell k n) :
    (edges : List (Fin n × Fin n × Bool)) →
    (∀ e ∈ edges, g.inB e.1 = true ∧ g.inB e.2.1 = true) →
    UFInv g edges (buildUF edges)
  | [], _ => uf_inv_init g
  | e :: es, h => uf_inv_insert g es (buildUF es) e (h e (List.Mem.head _))
      (buildUF_inv g es (fun e' hm => h e' (List.Mem.tail _ hm)))

/-- Count `e_i`-clashes whose `e`-child has representative in component `r`. -/
private def eClsComp {k n : Nat} (g : Cell k n) (v0 : Fin n) (comp : Fin n → Nat)
    (r : Nat) (i : Fin g.blocks) : NNFTerm n → Nat
  | .lit _ _ => 0
  | .meet u v =>
      eClsComp g v0 comp r i u + eClsComp g v0 comp r i v +
      (match valR g u, valR g v with
       | .neut, .atom o _ => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 u).1 = r))
       | .atom o _, .neut => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 v).1 = r))
       | _, _ => 0)
  | .join u v =>
      eClsComp g v0 comp r i u + eClsComp g v0 comp r i v +
      (match valR g u, valR g v with
       | .neut, .atom o _ => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 u).1 = r))
       | .atom o _, .neut => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 v).1 = r))
       | _, _ => 0)

/-- Count matched `e_i`-clashes in component `r` for target sign `cb` (`c = atom oi cb`). -/
private def matchComp {k n : Nat} (g : Cell k n) (v0 : Fin n) (comp : Fin n → Nat) (τ : Fin n → Bool)
    (r : Nat) (i : Fin g.blocks) (cb : Bool) : NNFTerm n → Nat
  | .lit _ _ => 0
  | .meet u v =>
      matchComp g v0 comp τ r i cb u + matchComp g v0 comp τ r i cb v +
      (match valR g u, valR g v with
       | .neut, .atom o s =>
           let rp := neutRep g v0 u
           indNat (decide (o.val = i.val ∧ comp rp.1 = r ∧ xor (xor (τ rp.1) rp.2) cb = s))
       | .atom o s, .neut =>
           let rp := neutRep g v0 v
           indNat (decide (o.val = i.val ∧ comp rp.1 = r ∧ xor (xor (τ rp.1) rp.2) cb = s))
       | _, _ => 0)
  | .join u v =>
      matchComp g v0 comp τ r i cb u + matchComp g v0 comp τ r i cb v +
      (match valR g u, valR g v with
       | .neut, .atom o s =>
           let rp := neutRep g v0 u
           indNat (decide (o.val = i.val ∧ comp rp.1 = r ∧ xor (xor (τ rp.1) rp.2) cb = s))
       | .atom o s, .neut =>
           let rp := neutRep g v0 v
           indNat (decide (o.val = i.val ∧ comp rp.1 = r ∧ xor (xor (τ rp.1) rp.2) cb = s))
       | _, _ => 0)

private theorem matchComp_add_eq {k n : Nat} (g : Cell k n) (v0 : Fin n) (comp : Fin n → Nat)
    (τ : Fin n → Bool) (r : Nat) (i : Fin g.blocks) :
    (s : NNFTerm n) →
    matchComp g v0 comp τ r i false s + matchComp g v0 comp τ r i true s = eClsComp g v0 comp r i s
  | .lit _ _ => rfl
  | .meet u v => by
      have ih1 := matchComp_add_eq g v0 comp τ r i u
      have ih2 := matchComp_add_eq g v0 comp τ r i v
      simp only [matchComp, eClsComp]
      cases valR g u with
      | neut =>
          cases valR g v with
          | atom o s =>
              simp only [indNat, decide_eq_true_eq]
              have hbit : ∀ a : Bool, (if a = true then 1 else 0) + (if a = false then 1 else 0) = 1 := fun a => by cases a <;> rfl
              by_cases h1 : o.val = i.val <;> by_cases h2 : comp (neutRep g v0 u).1 = r
              · cases xor (τ (neutRep g v0 u).1) (neutRep g v0 u).2 <;> cases s <;> simp [h1, h2] <;> omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
          | _ => dsimp only; omega
      | atom o s =>
          cases valR g v with
          | neut =>
              simp only [indNat, decide_eq_true_eq]
              by_cases h1 : o.val = i.val <;> by_cases h2 : comp (neutRep g v0 v).1 = r
              · cases xor (τ (neutRep g v0 v).1) (neutRep g v0 v).2 <;> cases s <;> simp [h1, h2] <;> omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
          | _ => dsimp only; omega
      | _ => cases valR g v <;> dsimp only <;> omega
  | .join u v => by
      have ih1 := matchComp_add_eq g v0 comp τ r i u
      have ih2 := matchComp_add_eq g v0 comp τ r i v
      simp only [matchComp, eClsComp]
      cases valR g u with
      | neut =>
          cases valR g v with
          | atom o s =>
              simp only [indNat, decide_eq_true_eq]
              have hbit : ∀ a : Bool, (if a = true then 1 else 0) + (if a = false then 1 else 0) = 1 := fun a => by cases a <;> rfl
              by_cases h1 : o.val = i.val <;> by_cases h2 : comp (neutRep g v0 u).1 = r
              · cases xor (τ (neutRep g v0 u).1) (neutRep g v0 u).2 <;> cases s <;> simp [h1, h2] <;> omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
          | _ => dsimp only; omega
      | atom o s =>
          cases valR g v with
          | neut =>
              simp only [indNat, decide_eq_true_eq]
              by_cases h1 : o.val = i.val <;> by_cases h2 : comp (neutRep g v0 v).1 = r
              · cases xor (τ (neutRep g v0 v).1) (neutRep g v0 v).2 <;> cases s <;> simp [h1, h2] <;> omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
              · simp [h1, h2]; omega
          | _ => dsimp only; omega
      | _ => cases valR g v <;> dsimp only <;> omega

private theorem sum_eClsComp_le {k n : Nat} (g : Cell k n) (v0 : Fin n) (hv0 : g.inB v0 = true)
    (comp : Fin n → Nat) (hcomp_lt : ∀ v, g.inB v = true → comp v < n) (i : Fin g.blocks) :
    (s : NNFTerm n) → sumNat (fun r => eClsComp g v0 comp r i s) (List.range n) = eCls g i s
  | .lit _ _ => by simp [eClsComp, eCls, countNodes, sumNat_const]
  | .meet u v => by
      simp only [eClsComp, eCls, countNodes, sumNat_add]
      rw [sum_eClsComp_le g v0 hv0 comp hcomp_lt i u, sum_eClsComp_le g v0 hv0 comp hcomp_lt i v]; congr 1
      exact step_sum u v
  | .join u v => by
      simp only [eClsComp, eCls, countNodes, sumNat_add]
      rw [sum_eClsComp_le g v0 hv0 comp hcomp_lt i u, sum_eClsComp_le g v0 hv0 comp hcomp_lt i v]; congr 1
      exact step_sum u v
where
  step_sum (u v : NNFTerm n) :
      sumNat (fun r => match valR g u, valR g v with
        | .neut, .atom o _ => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 u).1 = r))
        | .atom o _, .neut => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 v).1 = r))
        | _, _ => 0) (List.range n) = indNat (isEClsPair i.val (valR g u) (valR g v)) := by
    have hlt_u := hcomp_lt _ (neutRep_inB g v0 hv0 u)
    have hlt_v := hcomp_lt _ (neutRep_inB g v0 hv0 v)
    cases valR g u <;> cases valR g v <;> try simp [isEClsPair, indNat, sumNat_const]
    · rename_i o _
      by_cases ho : o.val = i.val
      · simp only [isEClsPair, ho, decide_true, true_and, indNat, ite_true]
        rw [sumNat_congr _ (fun r => if r = comp (neutRep g v0 u).1 then 1 else 0) _
          (fun r _ => by simp [eq_comm]), sumNat_ite_eq _ 1 _ (nodup_range_cf _),
          if_pos (List.mem_range.mpr hlt_u)]
      · simp [isEClsPair, ho, indNat, sumNat_const]
    · rename_i o _
      by_cases ho : o.val = i.val
      · simp only [isEClsPair, ho, decide_true, true_and, indNat, ite_true]
        rw [sumNat_congr _ (fun r => if r = comp (neutRep g v0 v).1 then 1 else 0) _
          (fun r _ => by simp [eq_comm]), sumNat_ite_eq _ 1 _ (nodup_range_cf _),
          if_pos (List.mem_range.mpr hlt_v)]
      · simp [isEClsPair, ho, indNat, sumNat_const]

private theorem xor_shift_eq (a b c d e : Bool) (h : xor a b = xor c d) :
    xor (xor a c) e = xor (xor b d) e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> revert h <;> decide

private theorem xor_shift_ne (a b c d e : Bool) (h : xor a b ≠ xor c d) :
    xor (xor a c) e ≠ xor (xor b d) e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> revert h <;> decide

private abbrev predMk {k n : Nat} (g : Cell k n) (comp : Fin n → Nat) (τ : Fin n → Bool)
    (r : Nat) (i : Fin g.blocks) (cb : Bool) (x : Mk k) (rep : Fin n × Bool) : Mk k :=
  if x = .neut ∧ comp rep.1 = r then
    .atom (g.blockOrbit i) (xor (xor (τ rep.1) rep.2) cb)
  else x

private def predVal {k n : Nat} (g : Cell k n) (v0 : Fin n) (comp : Fin n → Nat) (τ : Fin n → Bool)
    (r : Nat) (i : Fin g.blocks) (cb : Bool) (u : NNFTerm n) : Mk k :=
  predMk g comp τ r i cb (valR g u) (neutRep g v0 u)

private theorem predMk_meet_le {k n : Nat} (g : Cell k n) (comp : Fin n → Nat) (τ : Fin n → Bool)
    (r : Nat) (i : Fin g.blocks) (cb : Bool) (v0 : Fin n) (ru rv : Fin n × Bool) (ux vx : Mk k) :
    (ux = .neut → vx = .neut → comp ru.1 = comp rv.1) →
    hasseDist
      (predMk g comp τ r i cb (Mk.meet ux vx)
        (match (generalizing := false) ux, vx with | .neut, .neut => ru | .neut, .top => ru | .top, .neut => rv | _, _ => (v0, false)))
      (Mk.meet (predMk g comp τ r i cb ux ru) (predMk g comp τ r i cb vx rv)) ≤
    (match (generalizing := false) ux, vx with
     | .neut, .neut => indNat (isFrustEdge comp τ r (ru.1, rv.1, xor ru.2 rv.2))
     | _, _ => 0) +
    (match (generalizing := false) ux, vx with
     | .neut, .atom o s => indNat (decide (o.val = i.val ∧ comp ru.1 = r ∧ xor (xor (τ ru.1) ru.2) cb = s))
     | .atom o s, .neut => indNat (decide (o.val = i.val ∧ comp rv.1 = r ∧ xor (xor (τ rv.1) rv.2) cb = s))
     | _, _ => 0) := by
  intro hcl
  have hneut_atom : ∀ (rep : Fin n × Bool) (o : Fin k) (s : Bool),
      hasseDist (predMk g comp τ r i cb .bot (v0, false))
        (Mk.meet (predMk g comp τ r i cb .neut rep) (.atom o s)) ≤
      indNat (decide (o.val = i.val ∧ comp rep.1 = r ∧ xor (xor (τ rep.1) rep.2) cb = s)) := by
    intro rep o s
    simp only [predMk, reduceCtorEq, false_and, ite_false, true_and]
    by_cases hc : comp rep.1 = r
    · simp only [hc, ite_true, true_and]
      by_cases hm : Mk.atom (g.blockOrbit i) (xor (xor (τ rep.1) rep.2) cb) = .atom o s
      · injection hm with ho hs; rw [← ho, hs, Mk.meet_self]
        simp [Cell.blockOrbit, hasseDist, Mk.isCarrierAtomBool, indNat]
      · rw [Mk.meet_ne_atoms (.atom (g.blockOrbit i) (xor (xor (τ rep.1) rep.2) cb)) (.atom o s) trivial trivial hm,
            hasseDist_refl]
        exact Nat.zero_le _
    · simp only [hc, ite_false]
      rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h), hasseDist_refl]
      exact Nat.zero_le _
  cases ux with
  | bot =>
      simp only [predMk, Mk.meet_bot_left, reduceCtorEq, false_and, ite_false, hasseDist_refl]
      exact Nat.zero_le _
  | top =>
      cases vx <;>
        simp only [predMk, Mk.meet_top_left, reduceCtorEq, false_and, ite_false, hasseDist_refl] <;>
        exact Nat.zero_le _
  | neut =>
      cases vx with
      | bot =>
          simp only [predMk, Mk.meet_bot_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | top =>
          simp only [predMk, Mk.meet_top_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | neut =>
          dsimp only
          simp only [predMk, Mk.meet_self, true_and, Nat.add_zero]
          by_cases hcu : comp ru.1 = r
          · have hcv : comp rv.1 = r := (hcl rfl rfl).symm.trans hcu
            simp only [hcu, hcv, ite_true]
            by_cases hx : xor (τ ru.1) (τ rv.1) = xor ru.2 rv.2
            · rw [xor_shift_eq _ _ _ _ cb hx, Mk.meet_self, hasseDist_refl]; exact Nat.zero_le _
            · have hb := xor_shift_ne _ _ _ _ cb hx
              rw [Mk.meet_ne_atoms (.atom (g.blockOrbit i) (xor (xor (τ ru.1) ru.2) cb))
                    (.atom (g.blockOrbit i) (xor (xor (τ rv.1) rv.2) cb)) trivial trivial (fun h => hb (by injection h))]
              simp [isFrustEdge, hcu, hx, hasseDist, Mk.isCarrierAtomBool, indNat]
          · have hcv : comp rv.1 ≠ r := fun h => hcu ((hcl rfl rfl).trans h)
            simp only [hcu, hcv, ite_false, Mk.meet_self, hasseDist_refl]; exact Nat.zero_le _
      | atom o s =>
          dsimp only
          rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h), Nat.zero_add]
          have hpa : predMk g comp τ r i cb (.atom o s) rv = .atom o s := by
            simp [predMk]
          rw [hpa]; exact hneut_atom ru o s
  | atom o1 s1 =>
      cases vx with
      | bot =>
          simp only [predMk, Mk.meet_bot_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | top =>
          simp only [predMk, Mk.meet_top_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | neut =>
          dsimp only
          rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h), Mk.meet_comm, Nat.zero_add]
          have hpa : predMk g comp τ r i cb (.atom o1 s1) ru = .atom o1 s1 := by
            simp [predMk]
          rw [hpa]; exact hneut_atom rv o1 s1
      | atom o2 s2 =>
          dsimp only
          have hpa1 : predMk g comp τ r i cb (.atom o1 s1) ru = .atom o1 s1 := by simp [predMk]
          have hpa2 : predMk g comp τ r i cb (.atom o2 s2) rv = .atom o2 s2 := by simp [predMk]
          rw [hpa1, hpa2]
          by_cases he : Mk.atom o1 s1 = .atom o2 s2
          · rw [he, Mk.meet_self]; simp [predMk, hasseDist_refl]
          · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]; simp [predMk, hasseDist_refl]

private theorem predMk_join_le {k n : Nat} (g : Cell k n) (comp : Fin n → Nat) (τ : Fin n → Bool)
    (r : Nat) (i : Fin g.blocks) (cb : Bool) (v0 : Fin n) (ru rv : Fin n × Bool) (ux vx : Mk k) :
    (ux = .neut → vx = .neut → comp ru.1 = comp rv.1) →
    hasseDist
      (predMk g comp τ r i cb (Mk.join ux vx)
        (match (generalizing := false) ux, vx with | .neut, .neut => ru | .neut, .bot => ru | .bot, .neut => rv | _, _ => (v0, false)))
      (Mk.join (predMk g comp τ r i cb ux ru) (predMk g comp τ r i cb vx rv)) ≤
    (match (generalizing := false) ux, vx with
     | .neut, .neut => indNat (isFrustEdge comp τ r (ru.1, rv.1, xor ru.2 rv.2))
     | _, _ => 0) +
    (match (generalizing := false) ux, vx with
     | .neut, .atom o s => indNat (decide (o.val = i.val ∧ comp ru.1 = r ∧ xor (xor (τ ru.1) ru.2) cb = s))
     | .atom o s, .neut => indNat (decide (o.val = i.val ∧ comp rv.1 = r ∧ xor (xor (τ rv.1) rv.2) cb = s))
     | _, _ => 0) := by
  intro hcl
  have hneut_atom : ∀ (rep : Fin n × Bool) (o : Fin k) (s : Bool),
      hasseDist (predMk g comp τ r i cb .top (v0, false))
        (Mk.join (predMk g comp τ r i cb .neut rep) (.atom o s)) ≤
      indNat (decide (o.val = i.val ∧ comp rep.1 = r ∧ xor (xor (τ rep.1) rep.2) cb = s)) := by
    intro rep o s
    simp only [predMk, reduceCtorEq, false_and, ite_false, true_and]
    by_cases hc : comp rep.1 = r
    · simp only [hc, ite_true, true_and]
      by_cases hm : Mk.atom (g.blockOrbit i) (xor (xor (τ rep.1) rep.2) cb) = .atom o s
      · injection hm with ho hs; rw [← ho, hs, Mk.join_self]
        simp [Cell.blockOrbit, hasseDist, Mk.isCarrierAtomBool, indNat]
      · rw [Mk.join_ne_atoms (.atom (g.blockOrbit i) (xor (xor (τ rep.1) rep.2) cb)) (.atom o s) trivial trivial hm,
            hasseDist_refl]
        exact Nat.zero_le _
    · simp only [hc, ite_false]
      rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h), hasseDist_refl]
      exact Nat.zero_le _
  cases ux with
  | top =>
      simp only [predMk, Mk.join_top_left, reduceCtorEq, false_and, ite_false, hasseDist_refl]
      exact Nat.zero_le _
  | bot =>
      cases vx <;>
        simp only [predMk, Mk.join_bot_left, reduceCtorEq, false_and, ite_false, hasseDist_refl] <;>
        exact Nat.zero_le _
  | neut =>
      cases vx with
      | top =>
          simp only [predMk, Mk.join_top_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | bot =>
          simp only [predMk, Mk.join_bot_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | neut =>
          dsimp only
          simp only [predMk, Mk.join_self, true_and, Nat.add_zero]
          by_cases hcu : comp ru.1 = r
          · have hcv : comp rv.1 = r := (hcl rfl rfl).symm.trans hcu
            simp only [hcu, hcv, ite_true]
            by_cases hx : xor (τ ru.1) (τ rv.1) = xor ru.2 rv.2
            · rw [xor_shift_eq _ _ _ _ cb hx, Mk.join_self, hasseDist_refl]; exact Nat.zero_le _
            · have hb := xor_shift_ne _ _ _ _ cb hx
              rw [Mk.join_ne_atoms (.atom (g.blockOrbit i) (xor (xor (τ ru.1) ru.2) cb))
                    (.atom (g.blockOrbit i) (xor (xor (τ rv.1) rv.2) cb)) trivial trivial (fun h => hb (by injection h))]
              simp [isFrustEdge, hcu, hx, hasseDist, Mk.isCarrierAtomBool, indNat]
          · have hcv : comp rv.1 ≠ r := fun h => hcu ((hcl rfl rfl).trans h)
            simp only [hcu, hcv, ite_false, Mk.join_self, hasseDist_refl]; exact Nat.zero_le _
      | atom o s =>
          dsimp only
          rw [Mk.join_ne_atoms .neut (.atom o s) trivial trivial (fun h => by cases h), Nat.zero_add]
          have hpa : predMk g comp τ r i cb (.atom o s) rv = .atom o s := by
            simp [predMk]
          rw [hpa]; exact hneut_atom ru o s
  | atom o1 s1 =>
      cases vx with
      | top =>
          simp only [predMk, Mk.join_top_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | bot =>
          simp only [predMk, Mk.join_bot_right, reduceCtorEq, false_and, ite_false, hasseDist_refl]
          exact Nat.zero_le _
      | neut =>
          dsimp only
          rw [Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h), Mk.join_comm, Nat.zero_add]
          have hpa : predMk g comp τ r i cb (.atom o1 s1) ru = .atom o1 s1 := by
            simp [predMk]
          rw [hpa]; exact hneut_atom rv o1 s1
      | atom o2 s2 =>
          dsimp only
          have hpa1 : predMk g comp τ r i cb (.atom o1 s1) ru = .atom o1 s1 := by simp [predMk]
          have hpa2 : predMk g comp τ r i cb (.atom o2 s2) rv = .atom o2 s2 := by simp [predMk]
          rw [hpa1, hpa2]
          by_cases he : Mk.atom o1 s1 = .atom o2 s2
          · rw [he, Mk.join_self]; simp [predMk, hasseDist_refl]
          · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]; simp [predMk, hasseDist_refl]

private def probeComp {k n : Nat} (g : Cell k n) (comp : Fin n → Nat) (τ : Fin n → Bool)
    (r : Nat) (i : Fin g.blocks) (cb : Bool) : Word k n :=
  fun w => if g.inB w && decide (comp w = r) then some (g.blockOrbit i, xor (τ w) cb) else g.rep w

private theorem predVal_dist_le {k n : Nat} (g : Cell k n) (v0 : Fin n) (comp : Fin n → Nat)
    (τ : Fin n → Bool) (r : Nat) (i : Fin g.blocks) (cb : Bool) :
    (u : NNFTerm n) →
    (∀ e ∈ aBEdges g v0 u, comp e.1 = comp e.2.1) →
    hasseDist (predVal g v0 comp τ r i cb u) (evalNNF (embed (probeComp g comp τ r i cb)) u) ≤
      (aBEdges g v0 u).countP (isFrustEdge comp τ r) + matchComp g v0 comp τ r i cb u
  | .lit w f, _ => by
      cases hrw : g.rep w with
      | none =>
          have hwB : g.inB w = true := by simp [Cell.inB, hrw]
          simp only [predVal, predMk, valR, evalNNF, embed, probeComp, neutRep, hrw, hwB, ite_true, Bool.true_and, embedAtom, Mk.invPBool_neut, true_and]
          by_cases hc : comp w = r
          · simp only [hc, decide_true, ite_true, embedAtom, Mk.invPBool_atom]
            have hx : xor (xor (τ w) f) cb = xor f (xor (τ w) cb) := by cases τ w <;> cases f <;> cases cb <;> rfl
            rw [hx, hasseDist_refl]; exact Nat.zero_le _
          · simp only [hc, decide_false, Bool.false_eq_true, ite_false, embedAtom, Mk.invPBool_neut, hasseDist_refl]
            exact Nat.zero_le _
      | some ob =>
          have hwB : g.inB w = false := by simp [Cell.inB, hrw]
          simp only [predVal, predMk, valR, evalNNF, embed, probeComp, hrw, hwB, Bool.false_and, ite_false, embedAtom, Mk.invPBool_atom, reduceCtorEq, false_and, hasseDist_refl]
          exact Nat.zero_le _
  | .meet u v, hcl => by
      have hcl_u : ∀ e ∈ aBEdges g v0 u, comp e.1 = comp e.2.1 := fun e he =>
        hcl e (by simp [aBEdges, he])
      have hcl_v : ∀ e ∈ aBEdges g v0 v, comp e.1 = comp e.2.1 := fun e he =>
        hcl e (by simp [aBEdges, he])
      have ih1 := predVal_dist_le g v0 comp τ r i cb u hcl_u
      have ih2 := predVal_dist_le g v0 comp τ r i cb v hcl_v
      have htri := hasseDist_triangle
        (predVal g v0 comp τ r i cb (.meet u v))
        (Mk.meet (predVal g v0 comp τ r i cb u) (predVal g v0 comp τ r i cb v))
        (Mk.meet (evalNNF (embed (probeComp g comp τ r i cb)) u) (evalNNF (embed (probeComp g comp τ r i cb)) v))
      have hsub := hasseDist_subadd_meet
        (predVal g v0 comp τ r i cb u) (evalNNF (embed (probeComp g comp τ r i cb)) u)
        (predVal g v0 comp τ r i cb v) (evalNNF (embed (probeComp g comp τ r i cb)) v)
      have hdef : hasseDist (predVal g v0 comp τ r i cb (.meet u v))
          (Mk.meet (predVal g v0 comp τ r i cb u) (predVal g v0 comp τ r i cb v)) ≤
          (match valR g u, valR g v with
           | .neut, .neut => indNat (isFrustEdge comp τ r ((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2))
           | _, _ => 0) +
          (match valR g u, valR g v with
           | .neut, .atom o s => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 u).1 = r ∧ xor (xor (τ (neutRep g v0 u).1) (neutRep g v0 u).2) cb = s))
           | .atom o s, .neut => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 v).1 = r ∧ xor (xor (τ (neutRep g v0 v).1) (neutRep g v0 v).2) cb = s))
           | _, _ => 0) := by
        exact predMk_meet_le g comp τ r i cb v0 (neutRep g v0 u) (neutRep g v0 v) (valR g u) (valR g v) fun hu hv =>
          hcl ((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2)
            (by simp [aBEdges, hu, hv])
      simp only [aBEdges, matchComp, List.countP_append, evalNNF]
      have hl : (match valR g u, valR g v with
        | .neut, .neut => [((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2)]
        | _, _ => []).countP (isFrustEdge comp τ r) =
        match valR g u, valR g v with
        | .neut, .neut => indNat (isFrustEdge comp τ r ((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2))
        | _, _ => 0 := by cases valR g u <;> cases valR g v <;> simp [List.countP_cons, indNat]
      rw [hl]; omega
  | .join u v, hcl => by
      have hcl_u : ∀ e ∈ aBEdges g v0 u, comp e.1 = comp e.2.1 := fun e he => hcl e (by simp [aBEdges, he])
      have hcl_v : ∀ e ∈ aBEdges g v0 v, comp e.1 = comp e.2.1 := fun e he => hcl e (by simp [aBEdges, he])
      have ih1 := predVal_dist_le g v0 comp τ r i cb u hcl_u
      have ih2 := predVal_dist_le g v0 comp τ r i cb v hcl_v
      have htri := hasseDist_triangle
        (predVal g v0 comp τ r i cb (.join u v))
        (Mk.join (predVal g v0 comp τ r i cb u) (predVal g v0 comp τ r i cb v))
        (Mk.join (evalNNF (embed (probeComp g comp τ r i cb)) u) (evalNNF (embed (probeComp g comp τ r i cb)) v))
      have hsub := hasseDist_subadd_join
        (predVal g v0 comp τ r i cb u) (evalNNF (embed (probeComp g comp τ r i cb)) u)
        (predVal g v0 comp τ r i cb v) (evalNNF (embed (probeComp g comp τ r i cb)) v)
      have hdef : hasseDist (predVal g v0 comp τ r i cb (.join u v))
          (Mk.join (predVal g v0 comp τ r i cb u) (predVal g v0 comp τ r i cb v)) ≤
          (match valR g u, valR g v with
           | .neut, .neut => indNat (isFrustEdge comp τ r ((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2))
           | _, _ => 0) +
          (match valR g u, valR g v with
           | .neut, .atom o s => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 u).1 = r ∧ xor (xor (τ (neutRep g v0 u).1) (neutRep g v0 u).2) cb = s))
           | .atom o s, .neut => indNat (decide (o.val = i.val ∧ comp (neutRep g v0 v).1 = r ∧ xor (xor (τ (neutRep g v0 v).1) (neutRep g v0 v).2) cb = s))
           | _, _ => 0) := by
        exact predMk_join_le g comp τ r i cb v0 (neutRep g v0 u) (neutRep g v0 v) (valR g u) (valR g v) fun hu hv =>
          hcl ((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2)
            (by simp [aBEdges, hu, hv])
      simp only [aBEdges, matchComp, List.countP_append, evalNNF]
      have hl : (match valR g u, valR g v with
        | .neut, .neut => [((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2)]
        | _, _ => []).countP (isFrustEdge comp τ r) =
        match valR g u, valR g v with
        | .neut, .neut => indNat (isFrustEdge comp τ r ((neutRep g v0 u).1, (neutRep g v0 v).1, xor (neutRep g v0 u).2 (neutRep g v0 v).2))
        | _, _ => 0 := by cases valR g u <;> cases valR g v <;> simp [List.countP_cons, indNat]
      rw [hl]; omega

/-- **Lemma L5 (Signed-Multigraph Component Bound)**, full general `b ≥ 2, h ≥ 1`. -/
theorem signed_multigraph_component_bound {k n : Nat} (g : Cell k n) (s : NNFTerm n)
    (hs : ∀ x : Word k n, evalNNF (embed x) s =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot)
    (hb : 2 ≤ g.blocks) (hh : 1 ≤ g.hLen) :
    4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) + g.hLen + 1 ≤ nnfLeafCount s := by
  obtain ⟨v0, hv0⟩ := g.exists_neutral_of_hLen_pos hh
  let edges := aBEdges g v0 s
  let st := buildUF edges
  obtain ⟨hlt, hrc, hcl, hfr, htot, hzero⟩ := buildUF_inv g edges (aBEdges_inB g v0 hv0 s)
  have hlen_e : edges.length = aB g s := aBEdges_length g v0 s
  have htop : valR g s = .top := by unfold valR; rw [hs g.rep, cellOfRepresentative g]; simp
  have hcomp_bound : ∀ r : Nat, SignUF.isRoot g.inB st r = true → ∀ i : Fin g.blocks,
      4 ≤ 2 * st.extra r + eClsComp g v0 st.comp r i s := by
    intro r hr i
    obtain ⟨vr, _, hvr⟩ := List.any_eq_true.mp hr
    obtain ⟨hvrB, hvrc⟩ := Bool.and_eq_true _ _ |>.mp hvr
    have hvrc' := decide_eq_true_iff.mp hvrc
    have hcb : ∀ cb : Bool, 2 ≤ edges.countP (isFrustEdge st.comp st.sgn r) + matchComp g v0 st.comp st.sgn r i cb s := by
      intro cb
      have hnm := not_match_of_support_diff g (x := probeComp g st.comp st.sgn r i cb) (i := vr)
        (Or.inr ⟨by simp [probeComp, hvrB, hvrc'], g.embed_inB_true hvrB⟩)
      have hnd := not_disjoint_of_supp_some g (x := probeComp g st.comp st.sgn r i cb) g.hj0
        (by simp only [probeComp, g.hj0, Bool.false_and, Bool.false_eq_true, ite_false]; unfold Cell.j0; rw [g.repCoord_val]; intro h; cases h)
      have hbot : evalNNF (embed (probeComp g st.comp st.sgn r i cb)) s = .bot := by
        rw [hs, if_neg hnm, if_neg hnd]
      have hd := predVal_dist_le g v0 st.comp st.sgn r i cb s hcl
      have hpv : predVal g v0 st.comp st.sgn r i cb s = .top := by unfold predVal; rw [htop]; simp
      rw [hpv, hbot] at hd; exact hd
    have hf := hcb false; have ht := hcb true
    have hm := matchComp_add_eq g v0 st.comp st.sgn r i s
    have hfe := hfr r; dsimp only [st] at hf ht hm ⊢; omega
  let α := (List.range n).countP (fun r => SignUF.isRoot g.inB st r && decide (st.extra r = 0))
  let γ := (List.range n).countP (fun r => SignUF.isRoot g.inB st r && decide (st.extra r = 1))
  let ρ := (List.range n).countP (fun r => SignUF.isRoot g.inB st r && decide (2 ≤ st.extra r))
  have hpart : α + γ + ρ = (List.range n).countP (SignUF.isRoot g.inB st) := by
    simp only [α, γ, ρ, countP_eq_sumNat, ← sumNat_add]
    apply sumNat_congr; intro r _
    cases SignUF.isRoot g.inB st r
    · simp
    · by_cases h0 : st.extra r = 0
      · simp [h0]
      · by_cases h1 : st.extra r = 1 <;> simp [h0, h1] <;> omega
  have hextra_ge : γ + 2 * ρ ≤ sumNat st.extra (List.range n) := by
    simp only [γ, ρ, countP_eq_sumNat, ← sumNat_mul_left, ← sumNat_add]
    apply sumNat_le; intro r _
    cases SignUF.isRoot g.inB st r
    · simp
    · by_cases h1 : st.extra r = 1
      · simp [h1]
      · by_cases h2 : 2 ≤ st.extra r <;> simp [h1, h2] <;> omega
  have haB_ge : g.hLen + ρ ≤ aB g s + α := by dsimp only [st] at hpart hextra_ge; omega
  have hred := leafCount_ge_reduced g s hs hb
  have hpe := activeBlocks_le_eB g s
  have hpb := activeBlocks_le_blocks g s
  have hsurplus : g.hLen + 1 + 2 * activeBlocks g s ≤ bB g s := by
    unfold bB
    by_cases hα : 1 ≤ α
    · have hei : ∀ i : Fin g.blocks, 4 * α ≤ eCls g i s := by
        intro i; rw [← sum_eClsComp_le g v0 hv0 st.comp hlt i s]
        simp only [α, countP_eq_sumNat, ← sumNat_mul_left]
        apply sumNat_le; intro r _
        cases hr : SignUF.isRoot g.inB st r
        · simp
        · by_cases h0 : st.extra r = 0
          · simp only [Bool.true_and, h0, decide_true, ite_true, Nat.mul_one]
            have := hcomp_bound r hr i; omega
          · simp [h0]
      have heB_ge : g.blocks * (4 * α) ≤ eB g s := by
        rw [← sum_eCls_eq_eB g s]
        have := sumNat_le (fun _ : Fin g.blocks => 4 * α) (fun i => eCls g i s) (List.finRange g.blocks) (fun i _ => hei i)
        rw [sumNat_const, List.length_finRange, Nat.mul_comm] at this; exact this
      have h8 : 8 * α ≤ 2 * (g.blocks * (4 * α)) := by
        have := Nat.mul_le_mul_right (4 * α) hb; omega
      have hmul : 2 * g.blocks + α + 1 ≤ 2 * (g.blocks * (4 * α)) := by
        have hba : g.blocks ≤ g.blocks * α := Nat.le_mul_of_pos_right g.blocks hα
        have haa : 2 * α ≤ g.blocks * α := Nat.mul_le_mul_right α hb
        have : g.blocks * (4 * α) = 4 * (g.blocks * α) := by rw [Nat.mul_left_comm]
        omega
      omega
    · by_cases hγ : 1 ≤ γ
      · have hei : ∀ i : Fin g.blocks, 2 * γ ≤ eCls g i s := by
          intro i; rw [← sum_eClsComp_le g v0 hv0 st.comp hlt i s]
          simp only [γ, countP_eq_sumNat, ← sumNat_mul_left]
          apply sumNat_le; intro r _
          cases hr : SignUF.isRoot g.inB st r
          · simp
          · by_cases h1 : st.extra r = 1
            · simp only [Bool.true_and, h1, decide_true, ite_true, Nat.mul_one]
              have := hcomp_bound r hr i; omega
            · simp [h1]
        have heB_ge : g.blocks * (2 * γ) ≤ eB g s := by
          rw [← sum_eCls_eq_eB g s]
          have := sumNat_le (fun _ : Fin g.blocks => 2 * γ) (fun i => eCls g i s) (List.finRange g.blocks) (fun i _ => hei i)
          rw [sumNat_const, List.length_finRange, Nat.mul_comm] at this; exact this
        have hmul : 2 * g.blocks + 1 ≤ 2 * (g.blocks * (2 * γ)) := by
          have hbg : g.blocks ≤ g.blocks * γ := Nat.le_mul_of_pos_right g.blocks hγ
          have : g.blocks * (2 * γ) = 2 * (g.blocks * γ) := by rw [Nat.mul_left_comm]
          omega
        omega
      · have hpos_roots : 1 ≤ (List.range n).countP (SignUF.isRoot g.inB st) := by
          have := (countP_pos_iff_exists (SignUF.isRoot g.inB st) (List.range n)).mpr
            ⟨st.comp v0, List.mem_range.mpr (hlt v0 hv0),
             List.any_eq_true.mpr ⟨v0, List.mem_finRange v0, by simp [hv0]⟩⟩
          omega
        omega
  omega

end OddFlatGuardComplexity