/-
  OddFlatGuardComplexity.NeutralExact — Theorem H (Exact Complexity with the
  Fixed Neutral Constant `e`):
  - For all `b ≥ 2`:
    * `L^e_var(k, g) = 4b^2 + 2n - 3b` (`T_0`-safe witness + universal lower bound)
    * `L^e_total(k, g) = exactMinLeaves g` (`T_0`-safe constant-free witness +
      universal lower bound reusing Lemmas C1–C5 and `rows_small_q_obstruction`
      via a single pinned trailing coordinate `pin := Fin.last n` in `snocCell g`).
  - For all `b = 1`:
    * `h = 0, c_1 = 1`: exact `(var, total) = (1, 2)` (with `T_0`-safe `var = 2`)
    * `h = 0, c_1 ≥ 2`: exact `(var, total) = (2n, 2n)`
    * `h ≥ 1, c_1 = 1`: exact `(var, total) = (2n, 2n + 2)`
    * `h ≥ 1, c_1 ≥ 2`: exact `(var, total) = (2n + 2, 2n + 4)`
    with `T_0`-safe witnesses attaining every lower bound (and `y ∨ e` at `(1, 2)`).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.CompleteClassification
import OddFlatGuardComplexity.Secondary

namespace OddFlatGuardComplexity

/-- Exact-guard specification on `R_k^n` for an `ETerm` (adjoining `e`). -/
def ExactETerm {k n : Nat} (g : Cell k n) (t : ETerm n) : Prop :=
  ∀ x : Word k n, evalETerm (embed x) t =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

/-- `T_0`-safety predicate: `t(bot^n) = bot`. -/
def IsT0SafeETerm (k : Nat) {n : Nat} (t : ETerm n) : Prop :=
  evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot

/-! ### 1. Embedding `ETerm n` into `NNFTerm (n + 1)` with a Pinned Neutral Coordinate -/

/-- Append `none` at the trailing coordinate `Fin.last n`. -/
def snocWord {k n : Nat} (x : Word k n) : Word k (n + 1) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else none

/-- Extend `g : Cell k n` by one trailing neutral coordinate `Fin.last n`. -/
def snocCell {k n : Nat} (g : Cell k n) : Cell k (n + 1) where
  rep := snocWord g.rep
  blocks := g.blocks
  hblocks_pos := g.hblocks_pos
  hrgs := by
    have hgo : ∀ (l : List (Fin n)) (s : Nat),
        rgsCheckAux (snocWord g.rep) (l.map Fin.castSucc) s = rgsCheckAux g.rep l s := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as ih =>
          intro s; simp only [List.map_cons, rgsCheckAux, snocWord, Fin.val_castSucc, a.isLt, dite_true]
          cases g.rep a with
          | none => exact ih s
          | some ob => dsimp only; split; exact ih s; split; exact ih (s + 1); rfl
    have happ : ∀ (l : List (Fin (n + 1))) (s r : Nat),
        rgsCheckAux (snocWord g.rep) l s = some r →
        rgsCheckAux (snocWord g.rep) (l ++ [Fin.last n]) s = some r := by
      intro l; induction l with
      | nil => intro s r h; simp only [List.nil_append, rgsCheckAux, snocWord, Fin.val_last, Nat.lt_irrefl, dite_false]; exact h
      | cons a as ih =>
          intro s r h; simp only [List.cons_append, rgsCheckAux] at h ⊢
          cases ha : snocWord g.rep a with
          | none => rw [ha] at h; exact ih s r h
          | some ob =>
              rw [ha] at h; dsimp only at h ⊢
              by_cases hlt : ob.1.val < s
              · rw [if_pos hlt] at h ⊢; exact ih s r h
              · rw [if_neg hlt] at h ⊢
                by_cases heq : ob.1.val = s ∧ ob.2 = false
                · rw [if_pos heq] at h ⊢; exact ih (s + 1) r h
                · rw [if_neg heq] at h; cases h
    rw [List.finRange_succ_last]
    exact happ _ 0 g.blocks ((hgo (List.finRange n) 0).trans g.hrgs)

/-- Push `invP` to leaves of an `ETerm n`, routing `.neut` to the pinned leaf `Fin.last n`. -/
def etermToPinNNF {n : Nat} (flip : Bool) : ETerm n → NNFTerm (n + 1)
  | .var i => .lit i.castSucc flip
  | .neut => .lit (Fin.last n) false
  | .invP t => etermToPinNNF (!flip) t
  | .meet u v => .meet (etermToPinNNF flip u) (etermToPinNNF flip v)
  | .join u v => .join (etermToPinNNF flip u) (etermToPinNNF flip v)

private theorem etermToPinNNF_spec {n : Nat} :
    (flip : Bool) → (t : ETerm n) →
    (∀ (k : Nat) (x : Word k n),
      evalNNF (embed (snocWord x)) (etermToPinNNF flip t) = Mk.invPBool flip (evalETerm (embed x) t)) ∧
    nnfLeafCount (etermToPinNNF flip t) = eTotalLeaves t ∧
    nonPinLeafCount (fun v : Fin (n + 1) => decide (v = Fin.last n)) (etermToPinNNF flip t) = eVarLeaves t
  | flip, .var i => ⟨fun _ x => by simp [etermToPinNNF, evalNNF, evalETerm, embed, snocWord, i.isLt],
      rfl, by simp [etermToPinNNF, nonPinLeafCount, eVarLeaves, Fin.ext_iff, Nat.ne_of_lt i.isLt]⟩
  | flip, .neut => ⟨fun _ _ => by simp [etermToPinNNF, evalNNF, evalETerm, embed, snocWord, embedAtom, Mk.invPBool_neut],
      rfl, by simp [etermToPinNNF, nonPinLeafCount, eVarLeaves]⟩
  | flip, .invP t => by
      obtain ⟨he, ht, hv⟩ := etermToPinNNF_spec (!flip) t
      refine ⟨fun k x => by rw [etermToPinNNF, he k x]; simp only [evalETerm]; cases flip <;> simp [Mk.invPBool, Mk.invP_invP],
        ht, hv⟩
  | flip, .meet u v => by
      obtain ⟨e1, t1, v1⟩ := etermToPinNNF_spec flip u
      obtain ⟨e2, t2, v2⟩ := etermToPinNNF_spec flip v
      exact ⟨fun k x => by simp [etermToPinNNF, evalNNF, evalETerm, e1, e2, Mk.invPBool_meet],
        by simp [etermToPinNNF, nnfLeafCount, eTotalLeaves, t1, t2],
        by simp [etermToPinNNF, nonPinLeafCount, eVarLeaves, v1, v2]⟩
  | flip, .join u v => by
      obtain ⟨e1, t1, v1⟩ := etermToPinNNF_spec flip u
      obtain ⟨e2, t2, v2⟩ := etermToPinNNF_spec flip v
      exact ⟨fun k x => by simp [etermToPinNNF, evalNNF, evalETerm, e1, e2, Mk.invPBool_join],
        by simp [etermToPinNNF, nnfLeafCount, eTotalLeaves, t1, t2],
        by simp [etermToPinNNF, nonPinLeafCount, eVarLeaves, v1, v2]⟩

private theorem snocCell_props {k n : Nat} (g : Cell k n) :
    let g' := snocCell g
    let isPin : Fin (n + 1) → Bool := fun v => decide (v = Fin.last n)
    (∀ v, isPin v = true → g'.inB v = true) ∧
    (List.finRange (n + 1)).countP (fun v => g'.inB v && !isPin v) = g.hLen ∧
    g'.mLen = g.mLen ∧
    (∀ r : Fin g.blocks, g'.blockSize r = g.blockSize r) ∧
    (∀ x' : Word k (n + 1), x' (Fin.last n) = none →
      let x : Word k n := fun i => x' i.castSucc
      snocWord x = x' ∧
      (cellOfWord x' = some g' ↔ cellOfWord x = some g) ∧
      (g'.disjointSupport x' ↔ g.disjointSupport x)) := by
  intro g' isPin
  have hpinB : ∀ v, isPin v = true → g'.inB v = true := fun v hv => by
    rw [decide_eq_true_iff.mp hv]; simp [g', snocCell, Cell.inB, snocWord]
  have hcnt : ∀ (p : Fin (n + 1) → Bool), p (Fin.last n) = false →
      (List.finRange (n + 1)).countP p = (List.finRange n).countP (fun i => p i.castSucc) := fun p hp => by
    rw [List.finRange_succ_last, List.countP_append, List.countP_singleton, List.countP_map, hp]; simp [Function.comp_def]
  refine ⟨hpinB, ?_, ?_, ?_, ?_⟩
  · rw [hcnt _ (by simp [isPin])]
    unfold Cell.hLen Cell.neutralList; rw [length_filter_eq_countP]
    rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro i _
    have hne : i.castSucc ≠ Fin.last n := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [isPin, hne, g', snocCell, Cell.inB, snocWord, i.isLt]
  · unfold Cell.mLen Cell.suppList; rw [length_filter_eq_countP, length_filter_eq_countP]
    rw [hcnt _ (by simp [g', snocCell, Cell.inB, snocWord])]
    rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro i _
    simp [g', snocCell, Cell.inB, snocWord, i.isLt]
  · intro r; unfold Cell.blockSize Cell.blockList; rw [length_filter_eq_countP, length_filter_eq_countP]
    rw [hcnt _ (by simp [g', snocCell, Cell.inBlock, snocWord])]
    rw [countP_eq_sumNat, countP_eq_sumNat]; apply sumNat_congr; intro i _
    simp [g', snocCell, Cell.inBlock, snocWord, i.isLt]; rfl
  · intro x' hlast x
    have hsn : snocWord x = x' := by
      funext i; dsimp only [snocWord, x]
      by_cases hlt : i.val < n
      · simp [hlt]
      · have he : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        simp [hlt, he, hlast]
    refine ⟨hsn, ?_, ?_⟩
    · rw [word_matches_unique_cell, word_matches_unique_cell]
      constructor
      · intro ⟨h1, h2⟩; refine ⟨fun i => ?_, fun i j oi oj bi bj oi' oj' bi' bj' e1 e2 e3 e4 => ?_⟩
        · have hi := h1 i.castSucc; simpa [x, g', snocCell, snocWord, i.isLt] using hi
        · exact h2 i.castSucc j.castSucc oi oj bi bj oi' oj' bi' bj' e1 e2
            (by simpa [g', snocCell, snocWord, i.isLt] using e3)
            (by simpa [g', snocCell, snocWord, j.isLt] using e4)
      · intro ⟨h1, h2⟩; refine ⟨fun i => ?_, fun i j oi oj bi bj oi' oj' bi' bj' e1 e2 e3 e4 => ?_⟩
        · by_cases hlt : i.val < n
          · have hi := h1 ⟨i.val, hlt⟩; simpa [x, g', snocCell, snocWord, hlt] using hi
          · have he : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); subst he; simp [hlast, g', snocCell, snocWord]
        · by_cases hi : i.val < n
          · by_cases hj : j.val < n
            · exact h2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ oi oj bi bj oi' oj' bi' bj'
                (by simpa [x] using e1) (by simpa [x] using e2)
                (by simpa [g', snocCell, snocWord, hi] using e3)
                (by simpa [g', snocCell, snocWord, hj] using e4)
            · have he : j = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); rw [he, hlast] at e2; cases e2
          · have he : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); rw [he, hlast] at e1; cases e1
    · constructor
      · intro hd i hi; exact hd i.castSucc (by simpa [g', snocCell, Cell.inB, snocWord, i.isLt] using hi)
      · intro hd i hi; by_cases hlt : i.val < n
        · exact hd ⟨i.val, hlt⟩ (by simpa [g', snocCell, Cell.inB, snocWord, hlt] using hi)
        · have he : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega); rw [he, hlast]

/-- Special `b = 1, h ≥ 1, q = 3` obstruction: a pruned guard with `s_tot = 2h` cannot have 3 rows. -/
private theorem b1_q3_obstruction {k n : Nat} (g : Cell k n) (isPin : Fin n → Bool)
    (hb : g.blocks = 1) (s : NNFTerm n) (hp : IsPruned g s) (htop : valR g s = .top)
    (hpinB : ∀ v, isPin v = true → g.inB v = true)
    (hbot : ∀ x : Word k n, (∀ v, isPin v = true → x v = none) →
      cellOfWord x ≠ some g → ¬ g.disjointSupport x → evalNNF (embed x) s = .bot) :
    let h := (List.finRange n).countP (fun v => g.inB v && !isPin v)
    1 ≤ h → eB g s = 3 → 2 * h + 1 ≤ aB g s + eB g s := by
  intro h hh1 hq3
  obtain ⟨hrc_len, _, hrc_aB, hrc_pin, hrc_w⟩ := neutRows_accounting g isPin hpinB s hp
  rw [htop] at hrc_aB hrc_pin; simp only [reduceCtorEq, ite_false, Nat.add_zero] at hrc_aB hrc_pin
  have hstot : sumNat (fun r => r.2.length) (neutRows g s) = aB g s + eB g s := by
    have hgo : ∀ rs : List (NeutRow k n), (∀ r ∈ rs, 1 ≤ r.2.length) →
        sumNat (fun r => r.2.length) rs = sumNat (fun r => r.2.length - 1) rs + rs.length := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons r rt ih => intro hr; have := hr r (List.Mem.head _); have := ih (fun u hu => hr u (List.Mem.tail _ hu)); simp only [sumNat, List.length_cons]; omega
    rw [hgo _ (fun r hr => (hrc_w r hr).1), hrc_aB, hrc_len]
  have hdef : ∀ x : Word k n, (∀ v, isPin v = true → x v = none) →
      (∃ v, g.inB v = true ∧ x v ≠ none) → 2 ≤ (neutRows g s).countP (isDefective x) := by
    intro x hxp ⟨v, hvB, hxv⟩
    let x' : Word k n := fun w => if g.inB w then x w else g.rep w
    have hd := defective_row_inequality g s hp htop x' (fun i hi => by simp [x', hi])
    have hb' := hbot x' (fun w hw => by simp [x', hpinB w hw, hxp w hw])
      (not_match_of_support_diff g (x := x') (i := v) (Or.inr ⟨by simp [x', hvB, hxv], g.embed_inB_true hvB⟩))
      (not_disjoint_of_supp_some g (x := x') g.hj0 (by have h0 := g.hj0; dsimp only [Cell.j0] at h0; simp [x', Cell.j0, h0, g.repCoord_val]))
    rw [hb', hasseDist_top_bot] at hd
    have hsame : (neutRows g s).countP (isDefective x') = (neutRows g s).countP (isDefective x) := by
      have hgo : ∀ rs : List (NeutRow k n), (∀ r ∈ rs, ∀ p ∈ r.2, g.inB p.1 = true) →
          rs.countP (isDefective x') = rs.countP (isDefective x) := by
        intro rs; induction rs with
        | nil => intro _; rfl
        | cons r rt ih =>
            intro hrr
            have hc : ∀ l : List (Fin n × Bool), (∀ u ∈ l, g.inB u.1 = true) → eCoreVal x' l = eCoreVal x l := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons u us ihu => intro hu; simp only [eCoreVal, embed, x', hu u (List.Mem.head _), ite_true, ihu (fun w hw => hu w (List.Mem.tail _ hw))]
            simp only [List.countP_cons, isDefective, hc r.2 (hrr r (List.Mem.head _)), ih (fun u hu => hrr u (List.Mem.tail _ hu))]; rfl
      exact hgo _ (fun r hr => (hrc_w r hr).2)
    omega
  have hk1 : 1 ≤ k := Nat.le_trans g.hblocks_pos (nonfixed_block_count_le g)
  obtain ⟨hcov, hsvar, _, _⟩ := rows_defective_bounds g.inB isPin hk1 (neutRows g s) hrc_w hpinB hdef
  have hstot_ge : 2 * h ≤ sumNat (fun r => r.2.length) (neutRows g s) :=
    Nat.le_trans hsvar (sumNat_le _ _ _ (fun _ _ => List.countP_le_length))
  by_cases he : aB g s + eB g s = 2 * h
  · exfalso
    rw [he] at hstot
    have hpart_orb : ∀ r ∈ neutRows g s, r.1.1 = g.blockOrbit ⟨0, g.hblocks_pos⟩ := by
      intro r hr
      have hgo : ∀ u : NNFTerm n, IsPruned g u → ∀ row ∈ neutRows g u, row.1.1 = g.blockOrbit ⟨0, g.hblocks_pos⟩ := by
        intro u; induction u with
        | lit _ _ => intro _ _ h; cases h
        | meet u1 u2 i1 i2 => intro ⟨_, p1, p2⟩ row hm; rcases List.mem_append.mp hm with h | h; exact i1 p1 row h; exact i2 p2 row h
        | join u1 u2 i1 i2 =>
            intro ⟨_, _, _, p1, p2⟩ row hm
            have hin1 := evalNNF_rep_inRgExt g u1; have hin2 := evalNNF_rep_inRgExt g u2
            simp only [neutRows, List.mem_append] at hm
            rcases hm with (h | h) | h
            · exact i1 p1 row h
            · exact i2 p2 row h
            · cases hu1 : valR g u1 <;> cases hu2 : valR g u2 <;> simp [hu1, hu2] at h
              · subst h; simp only [valR] at hu2; rw [hu2] at hin2; unfold InRgExt at hin2; apply Fin.ext; dsimp [Cell.blockOrbit]; omega
              · subst h; simp only [valR] at hu1; rw [hu1] at hin1; unfold InRgExt at hin1; apply Fin.ext; dsimp [Cell.blockOrbit]; omega
      exact hgo s hp r hr
    cases hrows : neutRows g s with
    | nil => rw [hrows] at hrc_len; simp at hrc_len; omega
    | cons r0 rs1 => cases rs1 with
      | nil => rw [hrows] at hrc_len; simp at hrc_len; omega
      | cons r1 rs2 => cases rs2 with
        | nil => rw [hrows] at hrc_len; simp at hrc_len; omega
        | cons r2 rs3 => cases rs3 with
          | cons _ _ => rw [hrows] at hrc_len; simp at hrc_len; omega
          | nil =>
              rw [hrows] at hrc_w hstot hcov hsvar hdef hpart_orb
              have hvar_eq : ∀ r ∈ [r0, r1, r2], r.2.countP (fun p => !isPin p.1) = r.2.length := by
                have h0 : r0.2.countP (fun p => !isPin p.1) ≤ r0.2.length := List.countP_le_length
                have h1 : r1.2.countP (fun p => !isPin p.1) ≤ r1.2.length := List.countP_le_length
                have h2 : r2.2.countP (fun p => !isPin p.1) ≤ r2.2.length := List.countP_le_length
                simp only [sumNat] at hstot hsvar
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega
              have hnop : ∀ r ∈ [r0, r1, r2], ∀ v, isPin v = true → ∀ f, (v, f) ∉ r.2 := by
                intro r hr v hv f hm
                have := List.countP_eq_length.mp (hvar_eq r hr) (v, f) hm; rw [hv] at this; cases this
              have huniq : ∀ r ∈ [r0, r1, r2], ∀ v f1 f2, (v, f1) ∈ r.2 → (v, f2) ∈ r.2 → f1 = f2 := by
                let has (r : NeutRow k n) (v : Fin n) : Bool := r.2.any (fun p => decide (p.1 = v))
                have hd0 := countP_distinct_vars_le r0.2
                have hd1 := countP_distinct_vars_le r1.2
                have hd2 := countP_distinct_vars_le r2.2
                have hlb : 2 * h ≤ (List.finRange n).countP (has r0) + (List.finRange n).countP (has r1) + (List.finRange n).countP (has r2) := by
                  rw [countP_eq_sumNat, countP_eq_sumNat, countP_eq_sumNat, ← sumNat_add, ← sumNat_add,
                      show 2 * h = sumNat (fun v => if g.inB v && !isPin v then 2 else 0) (List.finRange n) by
                        dsimp only [h]; rw [countP_eq_sumNat, ← sumNat_mul_left]; apply sumNat_congr; intro v _; cases g.inB v && !isPin v <;> simp]
                  apply sumNat_le; intro v _; cases hB : g.inB v <;> cases hP : isPin v <;> simp [hP]
                  have := hcov v hB hP; simp only [List.countP_cons, List.countP_nil] at this
                  dsimp only [has]
                  omega
                simp only [sumNat] at hstot; dsimp only [has] at hlb
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl
                · exact hd0.2 (by omega)
                · exact hd1.2 (by omega)
                · exact hd2.2 (by omega)
              have ho0 := g.blockOrbit ⟨0, g.hblocks_pos⟩
              have hp0 := hpart_orb r0 (List.Mem.head _)
              have hp1 := hpart_orb r1 (List.Mem.tail _ (List.Mem.head _))
              have hp2 := hpart_orb r2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              have hpick : ∃ (c : Bool) (rx : NeutRow k n), rx ∈ [r0, r1, r2] ∧
                  ∀ r ∈ [r0, r1, r2], r = rx ∨ r.1.2 = c := by
                cases h0 : r0.1.2 <;> cases h1 : r1.1.2 <;> cases h2 : r2.1.2
                · exact ⟨false, r0, List.Mem.head _, fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨false, r2, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨false, r1, List.Mem.tail _ (List.Mem.head _), fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨true, r0, List.Mem.head _, fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨false, r0, List.Mem.head _, fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨true, r1, List.Mem.tail _ (List.Mem.head _), fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨true, r2, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
                · exact ⟨true, r0, List.Mem.head _, fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
              obtain ⟨c, rx, hrx_mem, hrx_all⟩ := hpick
              let x : Word k n := fun v =>
                if g.inB v then
                  if isPin v then none
                  else match findSign v rx.2 with
                    | some f => some (g.blockOrbit ⟨0, g.hblocks_pos⟩, xor c f)
                    | none => some (g.blockOrbit ⟨0, g.hblocks_pos⟩, c)
                else g.rep v
              have hup_core : eCoreVal x rx.2 = .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c :=
                read_once_align rx.2 (hrc_w rx hrx_mem).1 (huniq rx hrx_mem) _ c x (fun v f hf => by
                  have hm := findSign_mem v rx.2 f hf
                  have hvB := (hrc_w rx hrx_mem).2 (v, f) hm
                  have hvP : isPin v = false := by cases h : isPin v; rfl; exact absurd hm (hnop rx hrx_mem v h f)
                  simp [x, hvB, hvP, hf])
              let tgt : Mk k := .atom (g.blockOrbit ⟨0, g.hblocks_pos⟩) c
              have htgt_a : Mk.isCarrierAtom tgt := trivial
              have hstay : ∀ u : NNFTerm n, IsPruned g u →
                  (∀ row ∈ neutRows g u, row = rx ∨ row.1 = (g.blockOrbit ⟨0, g.hblocks_pos⟩, c)) →
                  (valR g u = .top ∨ valR g u = tgt → Mk.inUp tgt (evalNNF (embed x) u) = true) ∧
                  (valR g u = .neut → eCoreVal x (eArmLits g u) = tgt → Mk.inUp tgt (evalNNF (embed x) u) = true) := by
                intro u; induction u with
                | lit v f =>
                    intro _ _; constructor
                    · intro hvt; simp only [valR, evalNNF, embed] at hvt ⊢
                      have hB : g.inB v = false := by
                        cases hr : g.rep v with
                        | none => simp [hr, embedAtom, Mk.invPBool_neut, tgt] at hvt
                        | some _ => simp [Cell.inB, hr]
                      simp only [x, hB, Bool.false_eq_true, ite_false]
                      rcases hvt with hc' | hc'
                      · cases hr : g.rep v <;> simp [hr, embedAtom, Mk.invPBool_atom, Mk.invPBool_neut] at hc'
                      · rw [hc']; simp [Mk.inUp, tgt]
                    · intro hnw hcw
                      have hvB : g.inB v = true := by
                        cases hr : g.rep v with
                        | none => simp [Cell.inB, hr]
                        | some _ => simp [valR, evalNNF, embed, hr, embedAtom, Mk.invPBool_atom] at hnw
                      simp only [eArmLits, hvB, ite_true, eCoreVal, Mk.meet_top_right] at hcw
                      simp [evalNNF, hcw, Mk.inUp, tgt]
                | meet u1 u2 i1 i2 =>
                    intro ⟨_, p1, p2⟩ hrows_u
                    obtain ⟨ih1a, ih1b⟩ := i1 p1 (fun r hr => hrows_u r (List.mem_append.mpr (Or.inl hr)))
                    obtain ⟨ih2a, ih2b⟩ := i2 p2 (fun r hr => hrows_u r (List.mem_append.mpr (Or.inr hr)))
                    constructor
                    · intro hvt
                      simp only [evalNNF]; rw [Mk.inUp_meet tgt _ _ htgt_a, Bool.and_eq_true]
                      rcases hvt with ht | ha
                      · obtain ⟨h1, h2⟩ := (Mk.meet_eq_top_iff _ _).mp ht
                        exact ⟨ih1a (Or.inl h1), ih2a (Or.inl h2)⟩
                      · cases hv1 : valR g u1 <;> cases hv2 : valR g u2 <;> (simp only [valR, evalNNF] at hv1 hv2 ha; rw [hv1, hv2] at ha)
                        all_goals (try exact absurd hv1 (isPruned_ne_bot p1))
                        all_goals (try exact absurd hv2 (isPruned_ne_bot p2))
                        · rw [Mk.meet_top_left] at ha; simp [tgt] at ha
                        · rw [Mk.meet_top_left] at ha; simp [tgt] at ha
                        · rw [Mk.meet_top_left] at ha; exact ⟨ih1a (Or.inl hv1), ih2a (Or.inr (hv2.trans ha))⟩
                        · rw [Mk.meet_top_right] at ha; simp [tgt] at ha
                        · rw [Mk.meet_self] at ha; simp [tgt] at ha
                        · rw [Mk.meet_ne_atoms .neut (.atom _ _) trivial trivial (fun h => by cases h)] at ha; dsimp only [tgt] at ha; cases ha
                        · rw [Mk.meet_top_right] at ha; exact ⟨ih1a (Or.inr (hv1.trans ha)), ih2a (Or.inl hv2)⟩
                        · rw [Mk.meet_ne_atoms (.atom _ _) .neut trivial trivial (fun h => by cases h)] at ha; dsimp only [tgt] at ha; cases ha
                        · rename_i o1 s1 o2 s2
                          by_cases he' : Mk.atom o1 s1 = .atom o2 s2
                          · rw [he', Mk.meet_self] at ha; exact ⟨ih1a (Or.inr (hv1.trans (he'.trans ha))), ih2a (Or.inr (hv2.trans ha))⟩
                          · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he'] at ha; dsimp only [tgt] at ha; cases ha
                    · intro hnw hcw
                      simp only [evalNNF]; rw [Mk.inUp_meet tgt _ _ htgt_a, Bool.and_eq_true]
                      simp only [valR, evalNNF] at hnw; simp only [eArmLits, eCoreVal_append] at hcw
                      cases ha1 : valR g u1 <;> cases ha2 : valR g u2
                      all_goals (try exact absurd ha1 (isPruned_ne_bot p1))
                      all_goals (try exact absurd ha2 (isPruned_ne_bot p2))
                      all_goals (simp only [valR] at ha1 ha2; rw [ha1, ha2] at hnw; try rw [Mk.meet_top_left] at hnw; try rw [Mk.meet_top_right] at hnw; try rw [Mk.meet_self] at hnw)
                      all_goals (try (cases hnw; done))
                      · simp only [ha1, ha2, reduceCtorEq, ite_false, ite_true, eCoreVal, Mk.meet_top_left] at hcw
                        exact ⟨ih1a (Or.inl ha1), ih2b ha2 hcw⟩
                      · simp only [ha1, ha2, reduceCtorEq, ite_true, ite_false, eCoreVal, Mk.meet_top_right] at hcw
                        exact ⟨ih1b ha1 hcw, ih2a (Or.inl ha2)⟩
                      · simp only [ha1, ha2, ite_true] at hcw
                        rw [← eCoreVal_append] at hcw
                        have hall := (eCoreVal_eq_atom_iff x tgt htgt_a _ (by rw [List.length_append]; have := (eArmLits_props g u1 p1 ha1).1; omega)).mp hcw
                        exact ⟨ih1b ha1 ((eCoreVal_eq_atom_iff x tgt htgt_a _ (eArmLits_props g u1 p1 ha1).1).mpr (fun p hp => hall p (List.mem_append.mpr (Or.inl hp)))),
                               ih2b ha2 ((eCoreVal_eq_atom_iff x tgt htgt_a _ (eArmLits_props g u2 p2 ha2).1).mpr (fun p hp => hall p (List.mem_append.mpr (Or.inr hp))))⟩
                      · rename_i o1 s1 o2 s2
                        by_cases he' : Mk.atom o1 s1 = .atom o2 s2
                        · rw [he', Mk.meet_self] at hnw; cases hnw
                        · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he'] at hnw; cases hnw
                | join u1 u2 i1 i2 =>
                    intro ⟨hua, hva, hne, p1, p2⟩ hrows_u
                    obtain ⟨ih1a, ih1b⟩ := i1 p1 (fun r hr => hrows_u r (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hr)))))
                    obtain ⟨ih2a, ih2b⟩ := i2 p2 (fun r hr => hrows_u r (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hr)))))
                    constructor
                    · intro _
                      simp only [evalNNF]
                      cases hv1 : valR g u1 with
                      | bot | top => rw [hv1] at hua; cases hua
                      | neut =>
                          cases hv2 : valR g u2 with
                          | bot | top => rw [hv2] at hva; cases hva
                          | neut => exact absurd (hv1.trans hv2.symm) hne
                          | atom o2 s2 =>
                              have hmem : ((o2, s2), eArmLits g u1) ∈ neutRows g (.join u1 u2) := by
                                simp [neutRows, hv1, hv2]
                              rcases hrows_u _ hmem with heq | hpar
                              · exact Mk.inUp_join_of_left tgt _ _ htgt_a (ih1b hv1 (by
                                  have := congrArg Prod.snd heq; dsimp only at this; rw [this]; exact hup_core))
                              · exact Mk.inUp_join_of_right tgt _ _ htgt_a (ih2a (Or.inr (by
                                  rw [hv2]; dsimp only at hpar; injection hpar with e1 e2; rw [e1, e2])))
                      | atom o1 s1 =>
                          cases hv2 : valR g u2 with
                          | bot | top => rw [hv2] at hva; cases hva
                          | neut =>
                              have hmem : ((o1, s1), eArmLits g u2) ∈ neutRows g (.join u1 u2) := by
                                simp [neutRows, hv1, hv2]
                              rcases hrows_u _ hmem with heq | hpar
                              · exact Mk.inUp_join_of_right tgt _ _ htgt_a (ih2b hv2 (by
                                  have := congrArg Prod.snd heq; dsimp only at this; rw [this]; exact hup_core))
                              · exact Mk.inUp_join_of_left tgt _ _ htgt_a (ih1a (Or.inr (by
                                  rw [hv1]; dsimp only at hpar; injection hpar with e1 e2; rw [e1, e2])))
                          | atom o2 s2 =>
                              have h1 := evalNNF_rep_inRgExt g u1; have h2 := evalNNF_rep_inRgExt g u2
                              rw [hv1, hv2] at hne
                              have hv1' : evalNNF (embed g.rep) u1 = .atom o1 s1 := hv1
                              have hv2' : evalNNF (embed g.rep) u2 = .atom o2 s2 := hv2
                              rw [hv1'] at h1; rw [hv2'] at h2; unfold InRgExt at h1 h2
                              have eo1 : o1 = g.blockOrbit ⟨0, g.hblocks_pos⟩ := by apply Fin.ext; dsimp [Cell.blockOrbit]; omega
                              have eo2 : o2 = g.blockOrbit ⟨0, g.hblocks_pos⟩ := by apply Fin.ext; dsimp [Cell.blockOrbit]; omega
                              subst eo1; subst eo2
                              by_cases hs1 : s1 = c
                              · exact Mk.inUp_join_of_left tgt _ _ htgt_a (ih1a (Or.inr (by rw [hv1, hs1])))
                              · have hs2 : s2 = c := by cases s1 <;> cases s2 <;> cases c <;> first | rfl | exact absurd rfl hne | exact absurd rfl hs1
                                exact Mk.inUp_join_of_right tgt _ _ htgt_a (ih2a (Or.inr (by rw [hv2, hs2])))
                    · intro hnw _; simp only [valR, evalNNF] at hnw
                      rw [Mk.join_ne_atoms _ _ hua hva hne] at hnw; cases hnw
              have hup := (hstay s hp (fun row hm => by
                rw [hrows] at hm
                rcases hrx_all row hm with e | ec
                · exact Or.inl e
                · right; exact Prod.ext (hpart_orb row hm) ec)).1 (Or.inl htop)
              obtain ⟨v0, _, hv0⟩ := (countP_pos_iff_exists _ _).mp hh1
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv0
              have hb' := hbot x (fun v hv => by simp [x, hpinB v hv, hv])
                (not_match_of_support_diff g (x := x) (i := v0) (Or.inr ⟨(by
                  simp only [x, hv0.1, hv0.2, Bool.false_eq_true, ite_true, ite_false]; cases findSign v0 rx.2 <;> intro hc <;> cases hc),
                  g.embed_inB_true hv0.1⟩))
                (not_disjoint_of_supp_some g (x := x) g.hj0 (by have h0 := g.hj0; dsimp only [Cell.j0] at h0; simp [x, Cell.j0, h0, g.repCoord_val]))
              rw [hb'] at hup; simp [Mk.inUp, tgt] at hup
  · omega

/-! ### 2. Theorem H: Exact Variable-Leaf & Total-Leaf Minima with `e` -/

/-- **Theorem H (Part 1 — `b ≥ 2`)**: adjoining `e` yields exact `L^e_var = 4b^2 + 2n - 3b`
    and exact `L^e_total = exactMinLeaves g`, both attained by `T_0`-safe witnesses. -/
theorem theorem_H_e_exact_b_ge2 {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) :
    (∀ t : ETerm n, ExactETerm g t →
      4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks ≤ eVarLeaves t ∧
      exactMinLeaves g ≤ eTotalLeaves t) ∧
    (∃ t : ETerm n, ExactETerm g t ∧ IsT0SafeETerm k t ∧
      eVarLeaves t = 4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks) ∧
    (∃ t : ETerm n, ExactETerm g t ∧ IsT0SafeETerm k t ∧
      eTotalLeaves t = exactMinLeaves g) := by
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen; have hbn := g.blocks_le_n
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · let g' := snocCell g
    let isPin : Fin (n + 1) → Bool := fun v => decide (v = Fin.last n)
    obtain ⟨hpinB, hh_eq, hm_eq, _, hsnoc⟩ := snocCell_props g
    let s0 := etermToPinNNF false t
    obtain ⟨hs0_ev, hs0_tot, hs0_var⟩ := etermToPinNNF_spec false t
    let s := prune g' s0
    obtain ⟨hval, hle, hlc_tot, hlc_var, hpr⟩ := prune_spec g' isPin s0
    have htop0 : valR g' s0 = .top := by
      unfold valR; dsimp only [g', snocCell]; rw [hs0_ev k g.rep, ht g.rep, cellOfRepresentative g]; simp [Mk.invPBool]
    have htop : valR g' s = .top := hval.trans htop0
    have hpr' : IsPruned g' s := hpr (by rw [htop0]; intro hc; cases hc)
    have hbot : ∀ x' : Word k (n + 1), (∀ v, isPin v = true → x' v = none) →
        cellOfWord x' ≠ some g' → ¬ g'.disjointSupport x' → evalNNF (embed x') s = .bot := by
      intro x' hxp hnm hnd
      have hlast : x' (Fin.last n) = none := hxp (Fin.last n) (by simp [isPin])
      obtain ⟨hsn, hm_iff, hd_iff⟩ := hsnoc x' hlast
      apply mkLe_bot_eq
      have h0 : evalNNF (embed x') s0 = .bot := by
        rw [← hsn, hs0_ev k, ht, if_neg (fun h => hnm (hm_iff.mpr h)), if_neg (fun h => hnd (hd_iff.mpr h))]; rfl
      exact h0 ▸ hle (embed x')
    have hbotB : ∀ x' : Word k (n + 1), (∀ v, g'.inB v = true → x' v = none) →
        cellOfWord x' ≠ some g' → ¬ g'.disjointSupport x' → evalNNF (embed x') s = .bot :=
      fun x' hxB => hbot x' (fun v hv => hxB v (hpinB v hv))
    have hred := leafCount_ge_reduced_pruned g' s htop hbotB hb
    obtain ⟨hq2, hpin_lb, hdel, hc5, hb2_5, hb3_5⟩ := row_deletion_and_budget g' isPin s hpr' htop hpinB hbot
    rw [hh_eq] at hq2 hpin_lb hdel hc5 hb2_5 hb3_5
    have hsplit := pin_add_nonPin_eq_leafCount isPin s
    have hpe := activeBlocks_le_eB g' s
    have hpb := activeBlocks_le_blocks g' s
    have hgb : g'.blocks = g.blocks := rfl
    change nnfLeafCount s ≤ nnfLeafCount s0 at hlc_tot
    change nonPinLeafCount isPin s ≤ nonPinLeafCount isPin s0 at hlc_var
    change nnfLeafCount s0 = eTotalLeaves t at hs0_tot
    change nonPinLeafCount isPin s0 = eVarLeaves t at hs0_var
    have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
    have hsq : 1 * g.blocks ≤ g.blocks * g.blocks := Nat.mul_le_mul_right _ (by omega)
    unfold bB at hred; rw [hgb, hm_eq] at hred; rw [hgb] at hpb hc5 hb2_5 hb3_5
    have hpb' : activeBlocks g' s ≤ g.blocks := hpb
    refine ⟨by clear hq2 hdel hc5 hb2_5 hb3_5; omega, ?_⟩
    unfold exactMinLeaves
    simp only [show g.blocks ≠ 1 by clear hq2 hdel hc5 hb2_5 hb3_5; omega, ite_false]
    by_cases hb2e : g.blocks = 2
    · simp only [hb2e, ite_true]
      by_cases h5 : g.hLen ≤ 5
      · simp only [h5, ite_true]
        by_cases h0 : g.hLen = 0
        · rw [hb2e] at hred hbm hpb'; clear hq2 hdel hc5 hb2_5 hb3_5; omega
        · have h5b := hb2_5 hb2e (Nat.pos_of_ne_zero h0) h5; rw [hb2e] at hred hbm hpb'; clear hq2 hdel hc5 hb2_5 hb3_5; omega
      · simp only [h5, ite_false]
        have hqge := hq2 (by clear hq2 hdel hc5 hb2_5 hb3_5; omega)
        rw [hb2e] at hred hbm hpb'
        by_cases hqp : eB g' s = activeBlocks g' s
        · have hq2e : eB g' s = 2 := by clear hq2 hdel hc5 hb2_5 hb3_5; omega
          obtain ⟨hrc_len, _, hrc_aB, _, _⟩ := neutRows_accounting g' isPin hpinB s hpr'
          rw [htop] at hrc_aB; simp only [reduceCtorEq, ite_false, Nat.add_zero] at hrc_aB
          cases hrl : neutRows g' s with
          | nil => rw [hrl] at hrc_len; simp only [List.length_nil] at hrc_len; clear hq2 hdel hc5 hb2_5 hb3_5; omega
          | cons r0 rs1 => cases rs1 with
            | nil => rw [hrl] at hrc_len; simp only [List.length_cons, List.length_nil] at hrc_len; clear hq2 hdel hc5 hb2_5 hb3_5; omega
            | cons r1 rs2 => cases rs2 with
              | cons _ _ => rw [hrl] at hrc_len; simp only [List.length_cons] at hrc_len; clear hq2 hdel hc5 hb2_5 hb3_5; omega
              | nil =>
                  have d0 := hdel hqp 0 (by rw [hrl]; simp)
                  have d1 := hdel hqp 1 (by rw [hrl]; simp)
                  simp only [hrl, List.getElem_cons_zero, List.getElem_cons_succ, sumNat] at d0 d1 hrc_aB
                  clear hq2 hdel hc5 hb2_5 hb3_5; omega
        · clear hq2 hdel hc5 hb2_5 hb3_5; omega
    · simp only [hb2e, ite_false]; unfold eta
      by_cases h0 : g.hLen = 0
      · simp only [h0, ite_true, Nat.sub_zero]; clear hq2 hdel hc5 hb2_5 hb3_5; omega
      · have hh1 : 1 ≤ g.hLen := by clear hq2 hdel hc5 hb2_5 hb3_5; omega
        have h5 := hc5 hb hh1
        by_cases hlt : g.hLen < g.blocks
        · simp only [h0, hlt, ite_false, ite_true] at h5 ⊢; clear hq2 hdel hc5 hb2_5 hb3_5; omega
        · by_cases hle' : g.hLen ≤ g.blocks + 1
          · simp only [h0, hlt, hle', ite_false, ite_true] at h5 ⊢; clear hq2 hdel hc5 hb2_5 hb3_5; omega
          · by_cases h35 : g.blocks = 3 ∧ g.hLen = 5
            · have h3b := hb3_5 h35.1 h35.2; have hb3e := h35.1; have hh5e := h35.2; rw [if_neg h0, if_neg hlt, if_neg hle', if_pos h35]; rw [hb3e] at hred hbm hpb' ⊢; rw [hh5e] at hmn h3b; clear hq2 hdel hc5 hb2_5 hb3_5 h35; omega
            · rw [if_neg h0, if_neg hlt, if_neg hle', if_neg h35]
              clear h5 hc5 hb2_5 hb3_5 hdel hq2 h35; omega
  · obtain ⟨t, ht, ht0, hvar, _⟩ := theorem_T6_e_guard_b_ge2 g hb
    exact ⟨t, ht, ht0, hvar⟩
  · obtain ⟨t, ht, hlc, _⟩ := theorem_A_complete_classification g
    obtain ⟨hev, _, htot⟩ := liftClone_spec t
    exact ⟨liftClone t, fun x => (hev k (embed x)).trans (ht x),
      (hev k (fun _ => .bot)).trans (t0_safety_all_terms t), htot.trans hlc⟩

/-- **Theorem H (Part 2 — `b = 1`)**: exact variable-leaf and total-leaf minima across all 4
    single-block regimes (with `T_0`-safe witnesses, and the unsafe 1-var/2-total witness `y ∨ e`
    at `h = 0, c_1 = 1` paired with the `T_0`-safe minimum of `2` variable leaves). -/
theorem theorem_H_e_exact_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (g.hLen = 0 → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 →
      (∀ t : ETerm n, ExactETerm g t → 1 ≤ eVarLeaves t ∧ 2 ≤ eTotalLeaves t) ∧
      (∀ t : ETerm n, ExactETerm g t → IsT0SafeETerm k t → 2 ≤ eVarLeaves t) ∧
      (∃ t : ETerm n, ExactETerm g t ∧ ¬ IsT0SafeETerm k t ∧ eVarLeaves t = 1 ∧ eTotalLeaves t = 2) ∧
      (∃ t : ETerm n, ExactETerm g t ∧ IsT0SafeETerm k t ∧ eVarLeaves t = 2 ∧ eTotalLeaves t = 2)) ∧
    (g.hLen = 0 → 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ →
      (∀ t : ETerm n, ExactETerm g t → 2 * n ≤ eVarLeaves t ∧ 2 * n ≤ eTotalLeaves t) ∧
      (∃ t : ETerm n, ExactETerm g t ∧ IsT0SafeETerm k t ∧ eVarLeaves t = 2 * n ∧ eTotalLeaves t = 2 * n)) ∧
    (1 ≤ g.hLen → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 →
      (∀ t : ETerm n, ExactETerm g t → 2 * n ≤ eVarLeaves t ∧ 2 * n + 2 ≤ eTotalLeaves t) ∧
      (∃ t : ETerm n, ExactETerm g t ∧ IsT0SafeETerm k t ∧ eVarLeaves t = 2 * n ∧ eTotalLeaves t = 2 * n + 2)) ∧
    (1 ≤ g.hLen → 2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ →
      (∀ t : ETerm n, ExactETerm g t → 2 * n + 2 ≤ eVarLeaves t ∧ 2 * n + 4 ≤ eTotalLeaves t) ∧
      (∃ t : ETerm n, ExactETerm g t ∧ IsT0SafeETerm k t ∧ eVarLeaves t = 2 * n + 2 ∧ eTotalLeaves t = 2 * n + 4)) := by
  have hrm := g.b1_mLen_eq_blockSize hb; have hmn := g.hLen_add_mLen
  obtain ⟨hub_even, hub_ms, hub_mm⟩ := theorem_T6_e_guard_b1_t0_safe g hb
  have hsetup : ∀ (t : ETerm n), ExactETerm g t →
      let g' := snocCell g
      let isPin : Fin (n + 1) → Bool := fun v => decide (v = Fin.last n)
      ∃ s : NNFTerm (n + 1), IsPruned g' s ∧ valR g' s = .top ∧
        nnfLeafCount s ≤ eTotalLeaves t ∧ nonPinLeafCount isPin s ≤ eVarLeaves t ∧
        bInt g' ⟨0, g'.hblocks_pos⟩ s + aB g' s + 2 * eB g' s ≤ nnfLeafCount s ∧
        2 * g.hLen + pinLeafCount isPin s ≤ aB g' s + eB g' s ∧
        (1 ≤ g.hLen → 2 * g.hLen + 4 ≤ aB g' s + 2 * eB g' s ∧ 2 ≤ eB g' s) ∧
        (2 ≤ g.blockSize ⟨0, g.hblocks_pos⟩ → 2 * g.blockSize ⟨0, g.hblocks_pos⟩ ≤ bInt g' ⟨0, g'.hblocks_pos⟩ s) := by
    intro t ht g' isPin
    obtain ⟨hpinB, hh_eq, _, hbs_eq, hsnoc⟩ := snocCell_props g
    let s0 := etermToPinNNF false t
    obtain ⟨hs0_ev, hs0_tot, hs0_var⟩ := etermToPinNNF_spec false t
    let s := prune g' s0
    obtain ⟨hval, hle, hlc_tot, hlc_var, hpr⟩ := prune_spec g' isPin s0
    have htop0 : valR g' s0 = .top := by
      unfold valR; dsimp only [g', snocCell]; rw [hs0_ev k g.rep, ht g.rep, cellOfRepresentative g]; simp [Mk.invPBool]
    have htop : valR g' s = .top := hval.trans htop0
    have hpr' : IsPruned g' s := hpr (by rw [htop0]; intro hc; cases hc)
    have hbot : ∀ x' : Word k (n + 1), (∀ v, isPin v = true → x' v = none) →
        cellOfWord x' ≠ some g' → ¬ g'.disjointSupport x' → evalNNF (embed x') s = .bot := by
      intro x' hxp hnm hnd
      obtain ⟨hsn, hm_iff, hd_iff⟩ := hsnoc x' (hxp (Fin.last n) (by simp [isPin]))
      apply mkLe_bot_eq
      have h0 : evalNNF (embed x') s0 = .bot := by
        rw [← hsn, hs0_ev k, ht, if_neg (fun h => hnm (hm_iff.mpr h)), if_neg (fun h => hnd (hd_iff.mpr h))]; rfl
      exact h0 ▸ hle (embed x')
    have hacc := leafCount_accounting g' s
    have h1 := single_le_sumNat (fun i => bCls g' i s) (List.finRange g'.blocks) (List.mem_finRange ⟨0, g'.hblocks_pos⟩)
    have he := eCls_b1_eq_eB g' hb s
    have hbc := bCls_eq g' ⟨0, g'.hblocks_pos⟩ s
    obtain ⟨hq2, hpin_lb, _, _, _, _⟩ := row_deletion_and_budget g' isPin s hpr' htop hpinB hbot
    rw [hh_eq] at hq2 hpin_lb
    change nnfLeafCount s ≤ nnfLeafCount s0 at hlc_tot
    change nonPinLeafCount isPin s ≤ nonPinLeafCount isPin s0 at hlc_var
    change nnfLeafCount s0 = eTotalLeaves t at hs0_tot
    change nonPinLeafCount isPin s0 = eVarLeaves t at hs0_var
    unfold bB at hacc
    refine ⟨s, hpr', htop, by omega, by omega, by omega, hpin_lb, fun hh1 => ?_, fun hc2 => ?_⟩
    · have hq := hq2 hh1
      refine ⟨?_, hq⟩
      by_cases h4 : 4 ≤ eB g' s
      · omega
      · by_cases h3 : eB g' s = 3
        · have hq3' := b1_q3_obstruction g' isPin hb s hpr' htop hpinB hbot (hh_eq.symm ▸ hh1) h3; rw [hh_eq] at hq3'; omega
        · obtain ⟨hrc_len, _, hrc_aB, _, hrc_w⟩ := neutRows_accounting g' isPin hpinB s hpr'
          rw [htop] at hrc_aB; simp only [reduceCtorEq, ite_false, Nat.add_zero] at hrc_aB
          have hstot : sumNat (fun r => r.2.length) (neutRows g' s) = aB g' s + eB g' s := by
            have hgo : ∀ rs : List (NeutRow k (n + 1)), (∀ r ∈ rs, 1 ≤ r.2.length) →
                sumNat (fun r => r.2.length) rs = sumNat (fun r => r.2.length - 1) rs + rs.length := by
              intro rs; induction rs with
              | nil => intro _; rfl
              | cons r rt ih => intro hr; have := hr r (List.Mem.head _); have := ih (fun u hu => hr u (List.Mem.tail _ hu)); simp only [sumNat, List.length_cons]; omega
            rw [hgo _ (fun r hr => (hrc_w r hr).1), hrc_aB, hrc_len]
          have hdef : ∀ x' : Word k (n + 1), (∀ v, isPin v = true → x' v = none) →
              (∃ v, g'.inB v = true ∧ x' v ≠ none) → 2 ≤ (neutRows g' s).countP (isDefective x') := by
            intro x' hxp ⟨v, hvB, hxv⟩
            let x'' : Word k (n + 1) := fun w => if g'.inB w then x' w else g'.rep w
            have hd := defective_row_inequality g' s hpr' htop x'' (fun i hi => by simp [x'', hi])
            have hb' := hbot x'' (fun w hw => by dsimp only [x'']; rw [if_pos (hpinB w hw)]; exact hxp w hw)
              (not_match_of_support_diff g' (x := x'') (i := v) (Or.inr ⟨by simp [x'', hvB, hxv], g'.embed_inB_true hvB⟩))
              (not_disjoint_of_supp_some g' (x := x'') g'.hj0 (by have h0 := g'.hj0; dsimp only [Cell.j0] at h0; simp [x'', Cell.j0, h0, g'.repCoord_val]))
            rw [hb', hasseDist_top_bot] at hd
            have hsame : (neutRows g' s).countP (isDefective x'') = (neutRows g' s).countP (isDefective x') := by
              have hgo : ∀ rs : List (NeutRow k (n + 1)), (∀ r ∈ rs, ∀ p ∈ r.2, g'.inB p.1 = true) →
                  rs.countP (isDefective x'') = rs.countP (isDefective x') := by
                intro rs; induction rs with
                | nil => intro _; rfl
                | cons r rt ih =>
                    intro hrr
                    have hc : ∀ l : List (Fin (n + 1) × Bool), (∀ u ∈ l, g'.inB u.1 = true) → eCoreVal x'' l = eCoreVal x' l := by
                      intro l; induction l with
                      | nil => intro _; rfl
                      | cons u us ihu => intro hu; simp only [eCoreVal, embed, x'', hu u (List.Mem.head _), ite_true, ihu (fun w hw => hu w (List.Mem.tail _ hw))]
                    simp only [List.countP_cons, isDefective, hc r.2 (hrr r (List.Mem.head _)), ih (fun u hu => hrr u (List.Mem.tail _ hu))]; rfl
              exact hgo _ (fun r hr => (hrc_w r hr).2)
            omega
          have hob2 := (rows_small_q_obstruction g'.inB isPin (Nat.le_trans g'.hblocks_pos (nonfixed_block_count_le g'))
            (neutRows g' s) hrc_w hpinB hdef).1 (by omega) (hh_eq.symm ▸ hh1)
          rw [hh_eq] at hob2; omega
    · have hbs' : g'.blockSize ⟨0, g'.hblocks_pos⟩ = g.blockSize ⟨0, g.hblocks_pos⟩ := hbs_eq ⟨0, g.hblocks_pos⟩
      have := b1_bInt_ge_two_c_pruned g' s htop (fun x' hxB => hbot x' (fun v hv => hxB v (hpinB v hv))) (by omega)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hh0 hc1
    obtain ⟨t2, ht2, ht02, hv2, htot2⟩ := hub_even hh0
    have hn1 : n = 1 := by omega
    have htu := theorem_T6_e_guard_b1_single_even g hb hh0 hc1
    dsimp only at htu
    refine ⟨fun t ht => ?_,
      fun t ht ht0 => theorem_T6_e_guard_b1_t0_safe_min g t (by rw [ht g.rep, cellOfRepresentative g]; simp) ht0,
      ⟨.join (liftClone (repLit g ⟨0, g.hblocks_pos⟩)) .neut, htu.1,
        (fun hc => by dsimp only [IsT0SafeETerm] at hc; rw [htu.2.1] at hc; cases hc), htu.2.2.1, htu.2.2.2⟩,
      ⟨t2, ht2, ht02, by omega, by omega⟩⟩
    obtain ⟨s, _, htop, hlt, hlv, _, _, _, _⟩ := hsetup t ht
    have hvar1 : 1 ≤ eVarLeaves t := by
      by_cases hv0 : eVarLeaves t = 0
      · exfalso
        have hconst : ∀ u : ETerm n, eVarLeaves u = 0 → evalETerm (embed g.rep) u = .neut := by
          intro u; induction u with
          | var _ => intro h; cases h
          | neut => intro _; rfl
          | invP a ih => intro h; simp [evalETerm, ih h, Mk.invP]
          | meet a c i1 i2 => intro h; simp only [eVarLeaves] at h; simp [evalETerm, i1 (by omega), i2 (by omega), Mk.meet_self]
          | join a c i1 i2 => intro h; simp only [eVarLeaves] at h; simp [evalETerm, i1 (by omega), i2 (by omega), Mk.join_self]
        have := ht g.rep; rw [cellOfRepresentative g, hconst t hv0] at this; simp at this
      · omega
    have htot2' : 2 ≤ eTotalLeaves t := by
      cases hs : s with
      | lit v f =>
          exfalso; simp only [hs, valR, evalNNF, embed, ← embedAtom_invPBool] at htop
          have := embedAtom_isCarrierAtom (invPRAtomBool f ((snocCell g).rep v))
          rw [htop] at this; cases this
      | meet u v | join u v =>
          have hpos : ∀ a : NNFTerm (n + 1), 1 ≤ nnfLeafCount a := by
            intro a; induction a with | lit _ _ => exact Nat.le_refl 1 | meet _ _ i1 i2 | join _ _ i1 i2 => simp [nnfLeafCount]; omega
          have := hpos u; have := hpos v; simp only [hs, nnfLeafCount] at hlt; omega
    exact ⟨hvar1, htot2'⟩
  · intro hh0 hc2
    refine ⟨fun t ht => ?_, hub_even hh0⟩
    obtain ⟨s, _, _, hlt, hlv, hacc, hpin, _, hbi⟩ := hsetup t ht
    have hsp := pin_add_nonPin_eq_leafCount (fun v : Fin (n + 1) => decide (v = Fin.last n)) s
    have := hbi hc2; exact ⟨by omega, by omega⟩
  · intro hh1 hc1
    refine ⟨fun t ht => ?_, hub_ms hh1 hc1⟩
    obtain ⟨s, _, _, hlt, hlv, hacc, hpin, hq, _⟩ := hsetup t ht
    have hsp := pin_add_nonPin_eq_leafCount (fun v : Fin (n + 1) => decide (v = Fin.last n)) s
    obtain ⟨hq4, hq2⟩ := hq hh1; exact ⟨by omega, by omega⟩
  · intro hh1 hc2
    refine ⟨fun t ht => ?_, hub_mm hh1⟩
    obtain ⟨s, _, _, hlt, hlv, hacc, hpin, hq, hbi⟩ := hsetup t ht
    have hsp := pin_add_nonPin_eq_leafCount (fun v : Fin (n + 1) => decide (v = Fin.last n)) s
    obtain ⟨hq4, hq2⟩ := hq hh1; have := hbi hc2; exact ⟨by omega, by omega⟩

/-- **Lemma C5 (`ETerm` version)**: every exact `e`-augmented guard `t` for a cell `g`
    with `b ≥ 2` and `h ≥ 1` satisfies
    `4b^2 + 2(m - b) + (if h < b then h + 1 else h + 2) ≤ eTotalLeaves t`. -/
theorem improved_neutral_budget_eterm {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks)
    (hh : 1 ≤ g.hLen) (t : ETerm n) (ht : ExactETerm g t) :
    4 * g.blocks * g.blocks + 2 * (g.mLen - g.blocks) +
      (if g.hLen < g.blocks then g.hLen + 1 else g.hLen + 2) ≤ eTotalLeaves t := by
  have htot := ((theorem_H_e_exact_b_ge2 g hb).1 t ht).2
  have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
  clear ht
  unfold exactMinLeaves at htot
  have hb1 : g.blocks ≠ 1 := by omega
  rw [if_neg hb1] at htot
  by_cases hb2 : g.blocks = 2
  · rw [if_pos hb2] at htot
    rw [hb2] at hbm ⊢
    by_cases h5 : g.hLen ≤ 5
    · rw [if_pos h5] at htot
      by_cases hlt : g.hLen < 2
      · rw [if_pos hlt]; omega
      · rw [if_neg hlt]; omega
    · rw [if_neg h5] at htot
      rw [if_neg (show ¬ g.hLen < 2 by omega)]; omega
  · rw [if_neg hb2] at htot; unfold eta at htot
    have h0 : g.hLen ≠ 0 := by omega
    rw [if_neg h0] at htot
    by_cases hlt : g.hLen < g.blocks
    · rw [if_pos hlt] at htot ⊢; omega
    · rw [if_neg hlt] at htot ⊢
      by_cases hle : g.hLen ≤ g.blocks + 1
      · rw [if_pos hle] at htot; omega
      · rw [if_neg hle] at htot
        by_cases h35 : g.blocks = 3 ∧ g.hLen = 5
        · rw [if_pos h35] at htot; have _ := h35.1; have _ := h35.2; clear h35; omega
        · rw [if_neg h35] at htot; clear h35; omega

end OddFlatGuardComplexity
