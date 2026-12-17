/-
  OddFlatGuardComplexity.Secondary — Theorem T6 (Secondary Metrics & Constants):
  1. Binary-gate formula depth `depth` (`leafCount_le_two_pow_depth`, balanced
     conjunction tree via `mergePairs`, and `O(log n)` upper bounds matching T6(1)).
  2. DAG (circuit) binary-gate size `Dag n` (`theorem_T6_dag_lower`:
     `max (n - 1) (b * b)`, plus explicit upper bounds `3b^2 + n - 1` general,
     `4b^2 + n + m - 2b - 1` leaf-`P`, and all `b = 1` regimes).
  3. Constant extensions:
     - `ExtTerm n` adjoining `bot, top`: strict elimination `elimConst` with no
       increase in variable-leaf count.
     - `ETerm n` adjoining `neut` (`e`): explicit `e`-augmented guards for
       `b ≥ 2` (`4b^2 + 2n - 3b` var leaves / `4b^2 + 2(n - b)` total leaves,
       `T_0`-safe) and `b = 1` (all 4 regimes, plus exact `T_0`-safety analysis
       at `b = 1, h = 0, c_1 = 1` showing `y ∨ e` maps `bot ↦ e` while any
       `T_0`-safe exact `e`-guard requires `≥ 2` variable leaves).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.MainTheorems

namespace OddFlatGuardComplexity

/-! ### 1. Binary-gate formula depth (Theorem T6(1)) -/

/-- Binary-gate formula depth (unary `invP` contributes 0). -/
def depth {n : Nat} : CloneTerm n → Nat
  | .var _    => 0
  | .invP t   => depth t
  | .meet u v => 1 + max (depth u) (depth v)
  | .join u v => 1 + max (depth u) (depth v)

theorem leafCount_le_two_pow_depth {n : Nat} :
    (t : CloneTerm n) → leafCount t ≤ 2 ^ depth t
  | .var _ => Nat.le_refl 1
  | .invP t => leafCount_le_two_pow_depth t
  | .meet u v => by
      have h1 := leafCount_le_two_pow_depth u
      have h2 := leafCount_le_two_pow_depth v
      have hm1 : 2 ^ depth u ≤ 2 ^ max (depth u) (depth v) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : 2 ^ depth v ≤ 2 ^ max (depth u) (depth v) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      simp only [leafCount, depth, Nat.add_comm 1, Nat.pow_succ]; omega
  | .join u v => by
      have h1 := leafCount_le_two_pow_depth u
      have h2 := leafCount_le_two_pow_depth v
      have hm1 : 2 ^ depth u ≤ 2 ^ max (depth u) (depth v) := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hm2 : 2 ^ depth v ≤ 2 ^ max (depth u) (depth v) := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      simp only [leafCount, depth, Nat.add_comm 1, Nat.pow_succ]; omega

/-- Computable `⌈log_2 m⌉` via iterative doubling (with `ceilLog2 0 = ceilLog2 1 = 0`). -/
def ceilLog2Aux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, target, acc =>
      if target ≤ 2 ^ acc then acc else ceilLog2Aux fuel target (acc + 1)

def ceilLog2 (m : Nat) : Nat := ceilLog2Aux m m 0

private theorem ceilLog2Aux_spec :
    (fuel target acc : Nat) → target ≤ 2 ^ (acc + fuel) →
    target ≤ 2 ^ ceilLog2Aux fuel target acc ∧
    (∀ d, acc ≤ d → target ≤ 2 ^ d → ceilLog2Aux fuel target acc ≤ d)
  | 0, target, acc, hle => ⟨hle, fun _ hd _ => hd⟩
  | fuel + 1, target, acc, hle => by
      unfold ceilLog2Aux
      by_cases h : target ≤ 2 ^ acc
      · simp only [h, ite_true]; exact ⟨trivial, fun _ hd _ => hd⟩
      · simp only [h, ite_false]
        have hle' : target ≤ 2 ^ (acc + 1 + fuel) := by rwa [show acc + 1 + fuel = acc + (fuel + 1) by omega]
        obtain ⟨h1, h2⟩ := ceilLog2Aux_spec fuel target (acc + 1) hle'
        refine ⟨h1, fun d hd htd => ?_⟩
        by_cases he : d = acc
        · subst he; exact absurd htd h
        · exact h2 d (by omega) htd

private theorem nat_le_two_pow : (m : Nat) → m ≤ 2 ^ m
  | 0 => Nat.zero_le 1
  | m + 1 => by
      have ih := nat_le_two_pow m
      have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega

theorem le_two_pow_ceilLog2 (m : Nat) : m ≤ 2 ^ ceilLog2 m :=
  (ceilLog2Aux_spec m m 0 (by simpa using nat_le_two_pow m)).1

theorem ceilLog2_min {m d : Nat} (h : m ≤ 2 ^ d) : ceilLog2 m ≤ d :=
  (ceilLog2Aux_spec m m 0 (by simpa using nat_le_two_pow m)).2 d (Nat.zero_le d) h

/-- **Theorem T6(1a)**: `ceilLog2 (leafCount t) ≤ depth t` (so `⌈log_2 L_min⌉ ≤ D_min`). -/
theorem depth_ge_ceilLog2_leafCount {n : Nat} (t : CloneTerm n) :
    ceilLog2 (leafCount t) ≤ depth t :=
  ceilLog2_min (leafCount_le_two_pow_depth t)

/-- One round of pairwise meets over a list of terms. -/
def mergePairs {n : Nat} : List (CloneTerm n) → List (CloneTerm n)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => .meet a b :: mergePairs rest

def maxNatList : List Nat → Nat
  | [] => 0
  | a :: as => max a (maxNatList as)

private theorem mergePairs_spec {k n : Nat} (x : Fin n → Mk k) :
    (l : List (CloneTerm n)) →
    (mergePairs l).length = (l.length + 1) / 2 ∧
    maxNatList ((mergePairs l).map depth) ≤ maxNatList (l.map depth) + 1 ∧
    ∀ hd tl, l = hd :: tl → ∃ hd' tl', mergePairs l = hd' :: tl' ∧
      evalTerm x (meetAll hd' tl') = evalTerm x (meetAll hd tl)
  | [] => ⟨(by simp [mergePairs]), Nat.zero_le 1, fun _ _ h => by cases h⟩
  | [a] => ⟨(by simp [mergePairs]), (by simp [mergePairs, maxNatList]), fun _ _ h => by
      injection h with h1 h2; subst h1; subst h2; exact ⟨a, [], rfl, rfl⟩⟩
  | a :: b :: rest => by
      obtain ⟨hl, hd_, hev⟩ := mergePairs_spec x rest
      refine ⟨by simp [mergePairs, hl]; omega, ?_, fun h0 t0 heq => ?_⟩
      · simp only [mergePairs, List.map_cons, maxNatList, depth]; omega
      · injection heq with e1 e2; subst e1; subst e2
        cases hr : rest with
        | nil => exact ⟨.meet a b, [], rfl, rfl⟩
        | cons c cs =>
            obtain ⟨hd', tl', hm', he'⟩ := hev c cs hr
            rw [hr] at hm'
            refine ⟨.meet a b, hd' :: tl', by simp [mergePairs, hm'], ?_⟩
            change Mk.meet (Mk.meet (evalTerm x a) (evalTerm x b)) (evalTerm x (meetAll hd' tl')) =
                   Mk.meet (evalTerm x a) (Mk.meet (evalTerm x b) (evalTerm x (meetAll c cs)))
            rw [he', Mk.meet_assoc]

def iterMerge {n : Nat} : Nat → List (CloneTerm n) → List (CloneTerm n)
  | 0, l => l
  | d + 1, l => iterMerge d (mergePairs l)

private theorem iterMerge_spec :
    (d : Nat) → {n : Nat} → (l : List (CloneTerm n)) →
    1 ≤ l.length → l.length ≤ 2 ^ d →
    ∃ t : CloneTerm n, iterMerge d l = [t] ∧
      depth t ≤ maxNatList (l.map depth) + d ∧
      ∀ (k : Nat) (x : Fin n → Mk k) (hd : CloneTerm n) (tl : List (CloneTerm n)),
        l = hd :: tl → evalTerm x t = evalTerm x (meetAll hd tl)
  | 0, _, l, h1, h2 => by
      cases l with
      | nil => cases h1
      | cons a as => cases as with
        | cons _ _ => simp at h2
        | nil => exact ⟨a, rfl, by simp [maxNatList], fun _ _ _ _ h => by
            injection h with e1 e2; subst e1; subst e2; rfl⟩
  | d + 1, _, l, h1, h2 => by
      have hmp := mergePairs_spec (k := 0) (fun _ => .bot) l
      have hl1 : 1 ≤ (mergePairs l).length := by omega
      have hl2 : (mergePairs l).length ≤ 2 ^ d := by rw [Nat.pow_succ] at h2; omega
      obtain ⟨t, ht, hdt, hev⟩ := iterMerge_spec d (mergePairs l) hl1 hl2
      refine ⟨t, ht, by omega, fun k x hd tl hl => ?_⟩
      obtain ⟨hd', tl', hm', he'⟩ := (mergePairs_spec x l).2.2 hd tl hl
      rw [hev k x hd' tl' hm', he']

/-- Balanced conjunction of a nonempty list of terms, semantically equal to `meetAll` with
    depth at most `maxDepth + ⌈log_2 len⌉`. -/
def balancedMeet {n : Nat} (hd : CloneTerm n) (tl : List (CloneTerm n)) : CloneTerm n :=
  match iterMerge (ceilLog2 (tl.length + 1)) (hd :: tl) with
  | [t] => t
  | _ => meetAll hd tl

theorem balancedMeet_spec {n : Nat} (hd : CloneTerm n) (tl : List (CloneTerm n)) :
    (∀ (k : Nat) (x : Fin n → Mk k), evalTerm x (balancedMeet hd tl) = evalTerm x (meetAll hd tl)) ∧
    depth (balancedMeet hd tl) ≤ maxNatList ((hd :: tl).map depth) + ceilLog2 (tl.length + 1) := by
  obtain ⟨t, ht, hdt, hev⟩ := iterMerge_spec (ceilLog2 (tl.length + 1)) (hd :: tl)
    (by simp) (le_two_pow_ceilLog2 (tl.length + 1))
  unfold balancedMeet; rw [ht]
  exact ⟨fun k x => hev k x hd tl rfl, hdt⟩

private theorem maxNatList_le_of_all (B : Nat) :
    (l : List Nat) → (∀ a ∈ l, a ≤ B) → maxNatList l ≤ B
  | [], _ => Nat.zero_le B
  | a :: as, h => by
      simp only [maxNatList]
      have h1 := h a (List.Mem.head _)
      have h2 := maxNatList_le_of_all B as (fun x hx => h x (List.Mem.tail _ hx))
      omega

private theorem leaf_exact_transfer {k n : Nat} {g : Cell k n} {t1 t2 : CloneTerm n}
    (h1 : IsExactGuardFor g t1) (heq : ∀ x : Word k n, evalTerm (embed x) t2 = evalTerm (embed x) t1) :
    IsExactGuardFor g t2 := fun x => (heq x).trans (h1 x)

private def balBlockConj {k n : Nat} (g : Cell k n) (r : Fin g.blocks) : CloneTerm n :=
  match g.blockList r with
  | [] => normLit g (g.repCoord r)
  | j :: js => balancedMeet (normLit g j) (js.map (normLit g))

private theorem balBlockConj_spec {k n : Nat} (g : Cell k n) (r : Fin g.blocks) :
    (∀ x : Word k n, evalTerm (embed x) (balBlockConj g r) = evalTerm (embed x) (blockConj g r)) ∧
    depth (balBlockConj g r) ≤ ceilLog2 (g.blockSize r) := by
  have hd_lit : ∀ j, depth (normLit g j) = 0 := fun j => by
    unfold normLit litTerm; cases g.coordSign j <;> rfl
  unfold balBlockConj blockConj Cell.blockSize
  cases hb : g.blockList r with
  | nil => exact ⟨fun _ => rfl, by rw [hd_lit]; exact Nat.zero_le _⟩
  | cons j js =>
      obtain ⟨hev, hd⟩ := balancedMeet_spec (normLit g j) (js.map (normLit g))
      have hm0 : maxNatList ((normLit g j :: js.map (normLit g)).map depth) ≤ 0 := by
        apply maxNatList_le_of_all; intro a ha; rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
        cases ht with
        | head => rw [hd_lit]; omega
        | tail _ hm => rcases List.mem_map.mp hm with ⟨j', _, rfl⟩; rw [hd_lit]; omega
      refine ⟨fun x => hev k (embed x), by simp only [List.length_map, List.length_cons] at hd ⊢; omega⟩

private def balNeutGuard {n : Nat} (v0 : Fin n) (vs : List (Fin n)) : CloneTerm n :=
  balancedMeet (.invP (.var v0)) (.var v0 :: vs.map .var)

private theorem balNeutGuard_spec {n : Nat} (v0 : Fin n) (vs : List (Fin n)) :
    (∀ (k : Nat) (x : Word k n), evalTerm (embed x) (balNeutGuard v0 vs) = evalTerm (embed x) (neutGuard v0 vs)) ∧
    depth (balNeutGuard v0 vs) ≤ ceilLog2 (vs.length + 2) := by
  obtain ⟨hev, hd⟩ := balancedMeet_spec (.invP (.var v0)) (.var v0 :: vs.map .var)
  have hm0 : maxNatList ((.invP (.var v0) :: .var v0 :: vs.map CloneTerm.var).map depth) ≤ 0 := by
    apply maxNatList_le_of_all; intro a ha; rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
    cases ht with
    | head => exact Nat.le_refl 0
    | tail _ h1 => cases h1 with
      | head => exact Nat.le_refl 0
      | tail _ h2 => rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; exact Nat.le_refl 0
  refine ⟨fun k x => ?_, ?_⟩
  · unfold balNeutGuard; rw [hev k (embed x)]
    simp only [meetAll, neutGuard, evalTerm, Mk.meet_comm]
  · unfold balNeutGuard; simp only [List.length_cons, List.length_map] at hd
    rw [show vs.length + 1 + 1 = vs.length + 2 by omega] at hd; omega

/-- **Theorem T6(1b)**: Balanced depth upper bounds for `b = 1` (all 3 regimes) and `b ≥ 2`. -/
theorem theorem_T6_depth_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (g.hLen = 0 → ∃ t, IsExactGuardFor g t ∧ depth t ≤ ceilLog2 n + 1) ∧
    (1 ≤ g.hLen → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 →
      ∃ t, IsExactGuardFor g t ∧ depth t ≤ ceilLog2 (g.hLen + 1) + 2) ∧
    (1 ≤ g.hLen →
      ∃ t, IsExactGuardFor g t ∧
        depth t ≤ max (ceilLog2 (g.blockSize ⟨0, g.hblocks_pos⟩) + 1) (ceilLog2 (g.hLen + 1) + 2) + 1) := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  obtain ⟨hze, hzd⟩ := balBlockConj_spec g r0
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    have hrm := g.b1_mLen_eq_blockSize hb; have hmn := g.hLen_add_mLen
    have heq : g.blockSize r0 = n := by dsimp only [r0]; omega
    refine ⟨nuTerm (balBlockConj g r0), leaf_exact_transfer (t1GuardEven_spec g hb hh).1
      (fun x => by simp [nuTerm, t1GuardEven, evalTerm, r0, hze x]), ?_⟩
    simp only [nuTerm, depth]; rw [heq] at hzd; omega
  · intro hh hc
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        obtain ⟨hee, hed⟩ := balNeutGuard_spec v0 vs
        let eT := balNeutGuard v0 vs; let y := repLit g r0
        refine ⟨.meet (.join eT y) (.join eT (.invP y)),
          leaf_exact_transfer (t1GuardMixedSingle_spec g hb hh hc).1
            (fun x => by simp [t1GuardMixedSingle, hnl, evalTerm, eT, y, r0, hee k x]), ?_⟩
        rw [hhh, show vs.length + 1 + 1 = vs.length + 2 by omega]; simp only [depth, repLit, eT, y]; omega
  · intro hh
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        obtain ⟨hee, hed⟩ := balNeutGuard_spec v0 vs
        let eT := balNeutGuard v0 vs; let y := repLit g r0; let z := balBlockConj g r0
        refine ⟨.meet (nuTerm z) (.meet (.join eT y) (.join eT (.invP y))),
          leaf_exact_transfer (t1GuardMixedMulti_spec g hb hh).1
            (fun x => by simp [t1GuardMixedMulti, hnl, nuTerm, evalTerm, eT, y, z, r0, hee k x, hze x]), ?_⟩
        rw [hhh, show vs.length + 1 + 1 = vs.length + 2 by omega]
        have hzd' : depth z ≤ ceilLog2 (g.blockSize ⟨0, g.hblocks_pos⟩) := hzd
        have hed' : depth eT ≤ ceilLog2 (vs.length + 2) := hed
        have hy0 : depth y = 0 := rfl
        simp only [depth, nuTerm]; rw [hy0]; omega

theorem theorem_T6_depth_b_ge2 {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) :
    let dQ := if g.hLen = 0 then 1 else ceilLog2 (g.hLen + 1) + 1
    let dC := maxNatList ((List.finRange g.blocks).map (fun i => ceilLog2 (g.blockSize i)))
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧
      depth t ≤ max (4 + ceilLog2 (choose g.blocks 2)) (3 + ceilLog2 g.blocks + max dC dQ) := by
  intro dQ dC
  let bQ (i : Fin g.blocks) : CloneTerm n :=
    let nxt := repLit g (cycShift g.hblocks_pos i 1)
    match g.neutralList with
    | [] => nuTerm nxt
    | v0 :: vs => if i.val < 2 then .join (balNeutGuard v0 vs) nxt else nuTerm nxt
  let bF (i : Fin g.blocks) : CloneTerm n :=
    let z := balBlockConj g i
    .join z (.meet (.invP z) (bQ i))
  have hbQ_spec : ∀ i, (∀ x : Word k n, evalTerm (embed x) (bQ i) = evalTerm (embed x) (gammaStarQ g i)) ∧
      depth (bQ i) ≤ dQ := by
    intro i; dsimp only [bQ, dQ]; unfold gammaStarQ
    cases hnl : g.neutralList with
    | nil =>
        have hh : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
        exact ⟨fun _ => rfl, by simp [hh, nuTerm, depth, repLit]⟩
    | cons v0 vs =>
        have hh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        have hne : g.hLen ≠ 0 := by omega
        obtain ⟨hee, hed⟩ := balNeutGuard_spec v0 vs
        by_cases hlt : i.val < 2
        · simp only [hlt, ite_true]
          exact ⟨fun x => by simp [evalTerm, hee k x], by
            simp only [hne, ite_false, depth, repLit]
            rw [show g.hLen = vs.length + 1 by unfold Cell.hLen; rw [hnl]; rfl,
                show vs.length + 1 + 1 = vs.length + 2 by omega]; omega⟩
        · simp only [hlt, ite_false]
          exact ⟨fun _ => trivial, by simp only [hne, ite_false, nuTerm, depth, repLit]; omega⟩
  have hle_dC : ∀ i : Fin g.blocks, ceilLog2 (g.blockSize i) ≤ dC := by
    intro i; dsimp only [dC]
    have hgen : ∀ (a : Nat) (l : List Nat), a ∈ l → a ≤ maxNatList l := by
      intro a l; induction l with
      | nil => intro h; cases h
      | cons u us ih => intro h; cases h with
        | head => exact Nat.le_max_left _ _
        | tail _ hm => exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)
    exact hgen _ _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  let bfs := (List.finRange g.blocks).map bF
  let dxs := (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))
  cases hbfs : bfs with
  | nil => exfalso; have := congrArg List.length hbfs; simp [bfs] at this; omega
  | cons f0 fr =>
      cases hdxs : dxs with
      | nil =>
          have := congrArg List.length hdxs
          simp only [dxs, List.length_map, List.length_nil, allPairs_length, List.length_finRange] at this
          have hc := choose_two_mul_two g.blocks
          have : 2 ≤ g.blocks * (g.blocks - 1) := Nat.mul_le_mul hb (show 1 ≤ g.blocks - 1 by omega)
          exfalso; omega
      | cons d0 dr =>
          let tF := balancedMeet f0 fr
          let tD := balancedMeet d0 dr
          obtain ⟨hFe, hFd⟩ := balancedMeet_spec f0 fr
          obtain ⟨hDe, hDd⟩ := balancedMeet_spec d0 dr
          have hmf : maxNatList ((f0 :: fr).map depth) ≤ 2 + max dC dQ := by
            apply maxNatList_le_of_all; intro a ha; rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
            rw [← hbfs] at ht; rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
            have h1 := (balBlockConj_spec g i).2; have h2 := (hbQ_spec i).2; have h3 := hle_dC i
            simp only [bF, depth]; omega
          have hmd : maxNatList ((d0 :: dr).map depth) ≤ 3 := by
            apply maxNatList_le_of_all; intro a ha; rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
            rw [← hdxs] at ht; rcases List.mem_map.mp ht with ⟨_, _, rfl⟩
            simp [dxTerm, repLit, depth]
          have hlen_f : fr.length + 1 = g.blocks := by
            have := congrArg List.length hbfs; simp [bfs] at this; omega
          have hlen_d : dr.length + 1 = choose g.blocks 2 := by
            have := congrArg List.length hdxs; simp [dxs, allPairs_length] at this; omega
          have hmeet_app : ∀ (x : Word k n) (a : CloneTerm n) (l1 : List (CloneTerm n))
              (b : CloneTerm n) (l2 : List (CloneTerm n)),
              Mk.meet (evalTerm (embed x) (meetAll a l1)) (evalTerm (embed x) (meetAll b l2)) =
              evalTerm (embed x) (meetAll a (l1 ++ b :: l2)) := by
            intro x a l1 b l2; induction l1 generalizing a with
            | nil => rfl
            | cons u us ih =>
                simp only [List.cons_append, meetAll, evalTerm]
                rw [Mk.meet_assoc, ih u]
          refine ⟨.meet tF tD, leaf_exact_transfer (gammaStar_exact g hb) (fun x => ?_), ?_⟩
          · simp only [evalTerm, tF, tD, hFe k (embed x), hDe k (embed x), hmeet_app, ← hdxs]
            have hmap_eq : ∀ (l : List (Fin g.blocks)) (a1 a2 : Fin g.blocks),
                evalTerm (embed x) (meetAll (bF a1) (l.map bF)) =
                evalTerm (embed x) (meetAll (gammaStarF g a1) (l.map (gammaStarF g))) := by
              intro l a1 _
              induction l generalizing a1 with
              | nil => simp [meetAll, bF, gammaStarF, evalTerm, (balBlockConj_spec g a1).1 x, (hbQ_spec a1).1 x]
              | cons u us ih =>
                  simp only [List.map_cons, meetAll, evalTerm, ih u]
                  simp only [bF, gammaStarF, evalTerm, (balBlockConj_spec g a1).1 x, (hbQ_spec a1).1 x]
            cases hfr : List.finRange g.blocks with
            | nil => exfalso; have := congrArg List.length hfr; simp at this; have := g.hblocks_pos; omega
            | cons i0 ir =>
                have hgs : gammaStar g = meetAll (gammaStarF g i0) (ir.map (gammaStarF g) ++ dxs) := by
                  unfold gammaStar; simp [hfr, dxs]
                dsimp only [bfs] at hbfs; rw [hfr, List.map_cons] at hbfs
                injection hbfs with e1 e2; subst e1; subst e2
                rw [hgs, hdxs, ← hmeet_app, ← hmeet_app, hmap_eq ir i0 i0]
          · simp only [depth, tF, tD]; rw [hlen_f] at hFd; rw [hlen_d] at hDd; omega

/-! ### 1b. Uniform Additive Depth Bound (`+4`) via Kraft Prefix-Tree Balancing (S02) -/

theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b :=
  ceilLog2_min (Nat.le_trans h (le_two_pow_ceilLog2 b))

theorem two_pow_ceilLog2_le {m : Nat} (hm : 1 ≤ m) : 2 ^ ceilLog2 m ≤ 2 * m - 1 := by
  cases hc : ceilLog2 m with
  | zero => simp only [Nat.pow_zero]; omega
  | succ d =>
      have hgt : 2 ^ d < m := by
        by_cases hle : m ≤ 2 ^ d
        · exfalso; have := ceilLog2_min hle; omega
        · omega
      rw [Nat.pow_succ]; omega

theorem two_pow_ceilLog2_succ_le {h : Nat} (hh : 1 ≤ h) : 2 ^ ceilLog2 (h + 1) ≤ 2 * h := by
  cases hc : ceilLog2 (h + 1) with
  | zero => exfalso; have := le_two_pow_ceilLog2 (h + 1); rw [hc] at this; simp at this; omega
  | succ d =>
      have hgt : 2 ^ d < h + 1 := by
        by_cases hle : h + 1 ≤ 2 ^ d
        · exfalso; have := ceilLog2_min hle; omega
        · omega
      rw [Nat.pow_succ]; omega

private def evalListMeet {k n : Nat} (x : Fin n → Mk k) : List (CloneTerm n) → Mk k
  | [] => .top
  | t :: ts => Mk.meet (evalTerm x t) (evalListMeet x ts)

private theorem evalListMeet_append {k n : Nat} (x : Fin n → Mk k) :
    (l1 l2 : List (CloneTerm n)) →
    evalListMeet x (l1 ++ l2) = Mk.meet (evalListMeet x l1) (evalListMeet x l2)
  | [], l2 => (Mk.meet_top_left _).symm
  | a :: as, l2 => by
      simp only [List.cons_append, evalListMeet, evalListMeet_append x as l2, Mk.meet_assoc]

private theorem evalListMeet_eq_meetAll {k n : Nat} (x : Fin n → Mk k) :
    (hd : CloneTerm n) → (tl : List (CloneTerm n)) →
    evalListMeet x (hd :: tl) = evalTerm x (meetAll hd tl)
  | hd, [] => Mk.meet_top_right _
  | hd, a :: as => by
      simp only [evalListMeet, meetAll, evalTerm]
      rw [show Mk.meet (evalTerm x a) (evalListMeet x as) = evalListMeet x (a :: as) from rfl,
          evalListMeet_eq_meetAll x a as]

private theorem evalListMeet_filter_split {k n : Nat} (x : Fin n → Mk k)
    (p : CloneTerm n × Nat → Bool) :
    (l : List (CloneTerm n × Nat)) →
    Mk.meet (evalListMeet x ((l.filter p).map Prod.fst))
            (evalListMeet x ((l.filter (fun a => !p a)).map Prod.fst)) =
      evalListMeet x (l.map Prod.fst)
  | [] => Mk.meet_top_left _
  | a :: as => by
      have ih := evalListMeet_filter_split x p as
      cases hpa : p a with
      | true =>
          simp only [List.filter_cons, hpa, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
            List.map_cons, evalListMeet, Mk.meet_assoc, ih]
      | false =>
          simp only [List.filter_cons, hpa, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
            List.map_cons, evalListMeet, ← ih]
          rw [← Mk.meet_assoc, Mk.meet_comm (evalListMeet x _) (evalTerm x a.1), Mk.meet_assoc]

private theorem evalListMeet_mergePairs {k n : Nat} (x : Fin n → Mk k) :
    (l : List (CloneTerm n)) → evalListMeet x (mergePairs l) = evalListMeet x l
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      simp only [mergePairs, evalListMeet, evalTerm, evalListMeet_mergePairs x rest, Mk.meet_assoc]

private theorem depth_mergePairs_le (d : Nat) {n : Nat} :
    (l : List (CloneTerm n)) → (∀ t ∈ l, depth t ≤ d) →
    ∀ t ∈ mergePairs l, depth t ≤ d + 1
  | [], _, _, h => by cases h
  | [a], ha, t, ht => by
      simp only [mergePairs] at ht
      cases ht with
      | head => exact Nat.le_trans (ha a (List.Mem.head _)) (Nat.le_succ d)
      | tail _ h => cases h
  | a :: b :: rest, hab, t, ht => by
      simp only [mergePairs] at ht
      cases ht with
      | head =>
          have h1 := hab a (List.Mem.head _)
          have h2 := hab b (List.Mem.tail _ (List.Mem.head _))
          simp only [depth]; omega
      | tail _ hm =>
          exact depth_mergePairs_le d rest (fun u hu => hab u (List.Mem.tail _ (List.Mem.tail _ hu))) t hm

private theorem sumNat_filter_split {α : Type} (f : α → Nat) (p : α → Bool) :
    (l : List α) → sumNat f (l.filter p) + sumNat f (l.filter (fun a => !p a)) = sumNat f l
  | [] => rfl
  | a :: as => by
      have ih := sumNat_filter_split f p as
      cases hpa : p a <;> simp only [List.filter_cons, hpa, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false, sumNat] <;> omega

private theorem two_pow_dvd_of_ge {d w : Nat} (h : d ≤ w) : ∃ q, 2 ^ w = q * 2 ^ d :=
  ⟨2 ^ (w - d), by rw [Nat.mul_comm, ← Nat.pow_add, Nat.add_sub_cancel' h]⟩

private theorem sumNat_two_pow_dvd (d : Nat) {α : Type} (f : α → Nat) :
    (l : List α) → (∀ a ∈ l, d ≤ f a) → ∃ q, sumNat (fun a => 2 ^ f a) l = q * 2 ^ d
  | [], _ => ⟨0, (Nat.zero_mul _).symm⟩
  | a :: as, hall => by
      obtain ⟨q1, h1⟩ := two_pow_dvd_of_ge (hall a (List.Mem.head _))
      obtain ⟨q2, h2⟩ := sumNat_two_pow_dvd d f as (fun b hb => hall b (List.Mem.tail _ hb))
      exact ⟨q1 + q2, by simp only [sumNat, h1, h2, Nat.add_mul]⟩

private def kraftStep {n : Nat} (d : Nat) (l : List (CloneTerm n × Nat)) : List (CloneTerm n × Nat) :=
  let cur := (l.filter (fun p => decide (p.2 = d))).map Prod.fst
  let rest := l.filter (fun p => !decide (p.2 = d))
  (mergePairs cur).map (fun t => (t, d + 1)) ++ rest

private def kraftIter {n : Nat} : Nat → Nat → List (CloneTerm n × Nat) → List (CloneTerm n × Nat)
  | 0, _, l => l
  | fuel + 1, d, l => kraftIter fuel (d + 1) (kraftStep d l)

private theorem kraftStep_spec {n : Nat} (M d : Nat) (hdM : d < M)
    (l : List (CloneTerm n × Nat))
    (hne : 1 ≤ l.length)
    (hinv : ∀ p ∈ l, depth p.1 ≤ p.2 ∧ d ≤ p.2)
    (hsum : sumNat (fun p => 2 ^ p.2) l ≤ 2 ^ M) :
    let l' := kraftStep d l
    1 ≤ l'.length ∧
    (∀ p ∈ l', depth p.1 ≤ p.2 ∧ d + 1 ≤ p.2) ∧
    sumNat (fun p => 2 ^ p.2) l' ≤ 2 ^ M ∧
    ∀ (k : Nat) (x : Fin n → Mk k),
      evalListMeet x (l'.map Prod.fst) = evalListMeet x (l.map Prod.fst) := by
  let fCur := l.filter (fun p => decide (p.2 = d))
  let rest := l.filter (fun p => !decide (p.2 = d))
  let cur := fCur.map Prod.fst
  have hlen_split : fCur.length + rest.length = l.length := by
    have := sumNat_filter_split (fun _ : CloneTerm n × Nat => 1) (fun p => decide (p.2 = d)) l
    simp only [sumNat_const, Nat.one_mul] at this; exact this
  have hmp_len : (mergePairs cur).length = (fCur.length + 1) / 2 := by
    have := (mergePairs_spec (k := 0) (fun _ => .bot) cur).1
    simp only [cur, List.length_map] at this; exact this
  have hrest_ge : ∀ p ∈ rest, d + 1 ≤ p.2 := by
    intro p hp
    obtain ⟨hpm, hpf⟩ := List.mem_filter.mp hp
    have hpd := (hinv p hpm).2
    have hne' : p.2 ≠ d := by intro he; simp [he] at hpf
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [kraftStep, List.length_append, List.length_map]; change 1 ≤ (mergePairs cur).length + rest.length
    omega
  · intro p hp
    simp only [kraftStep, List.mem_append] at hp
    rcases hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
      refine ⟨depth_mergePairs_le d cur ?_ t ht, Nat.le_refl _⟩
      intro u hu; rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
      obtain ⟨hqm, hqf⟩ := List.mem_filter.mp hq
      have hqd : q.2 = d := decide_eq_true_iff.mp hqf
      exact hqd ▸ (hinv q hqm).1
    · obtain ⟨hpm, _⟩ := List.mem_filter.mp h2
      exact ⟨(hinv p hpm).1, hrest_ge p h2⟩
  · have hsum_split : sumNat (fun p => 2 ^ p.2) fCur + sumNat (fun p => 2 ^ p.2) rest =
        sumNat (fun p => 2 ^ p.2) l :=
      sumNat_filter_split (fun p => 2 ^ p.2) (fun p => decide (p.2 = d)) l
    have hfcur_sum : sumNat (fun p => 2 ^ p.2) fCur = fCur.length * 2 ^ d := by
      rw [sumNat_congr _ (fun _ => 2 ^ d) fCur (fun p hp => by
            have := decide_eq_true_iff.mp (List.mem_filter.mp hp).2; rw [this]),
          sumNat_const, Nat.mul_comm]
    have hnew_sum : sumNat (fun p => 2 ^ p.2) ((mergePairs cur).map (fun t => (t, d + 1))) =
        (mergePairs cur).length * 2 ^ (d + 1) := by
      rw [sumNat_map]; dsimp only; rw [sumNat_const, Nat.mul_comm]
    obtain ⟨q, hq⟩ := sumNat_two_pow_dvd (d + 1) Prod.snd rest hrest_ge
    obtain ⟨P, hP⟩ := two_pow_dvd_of_ge (show d + 1 ≤ M by omega)
    have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
    have hmul_le : (fCur.length + 2 * q) * 2 ^ d ≤ (2 * P) * 2 ^ d := by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : fCur.length * 2 ^ d + q * (2 * 2 ^ d) ≤ P * (2 * 2 ^ d) := by
        rw [← hpow, ← hfcur_sum, ← hq, ← hP]; omega
      have ha : (fCur.length + 2 * q) * 2 ^ d = fCur.length * 2 ^ d + q * (2 * 2 ^ d) := by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2 q]
      have hb : (2 * P) * 2 ^ d = P * (2 * 2 ^ d) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm 2 P]
      omega
    have hdiv : fCur.length + 2 * q ≤ 2 * P := Nat.le_of_mul_le_mul_right hmul_le hpos
    have hdiv' : (fCur.length + 1) / 2 + q ≤ P := by omega
    have hfin := Nat.mul_le_mul_right (2 ^ (d + 1)) hdiv'
    rw [Nat.add_mul] at hfin
    simp only [kraftStep, sumNat_append]
    change sumNat (fun p => 2 ^ p.2) ((mergePairs cur).map (fun t => (t, d + 1))) +
           sumNat (fun p => 2 ^ p.2) rest ≤ 2 ^ M
    rw [hnew_sum, hmp_len, hq, hP]; exact hfin
  · intro k x
    simp only [kraftStep, List.map_append, evalListMeet_append, List.map_map]
    have hfst : (Prod.fst ∘ fun t : CloneTerm n => (t, d + 1)) = id := rfl
    rw [hfst, List.map_id, evalListMeet_mergePairs]
    exact evalListMeet_filter_split x (fun p => decide (p.2 = d)) l

private theorem kraftIter_spec {n : Nat} :
    (fuel d : Nat) → (l : List (CloneTerm n × Nat)) →
    1 ≤ l.length →
    (∀ p ∈ l, depth p.1 ≤ p.2 ∧ d ≤ p.2) →
    sumNat (fun p => 2 ^ p.2) l ≤ 2 ^ (d + fuel) →
    let res := kraftIter fuel d l
    1 ≤ res.length ∧
    (∀ p ∈ res, depth p.1 ≤ p.2 ∧ d + fuel ≤ p.2) ∧
    sumNat (fun p => 2 ^ p.2) res ≤ 2 ^ (d + fuel) ∧
    ∀ (k : Nat) (x : Fin n → Mk k),
      evalListMeet x (res.map Prod.fst) = evalListMeet x (l.map Prod.fst)
  | 0, _, l, h1, h2, h3 => ⟨h1, h2, h3, fun _ _ => rfl⟩
  | fuel + 1, d, l, h1, h2, h3 => by
      obtain ⟨s1, s2, s3, s4⟩ := kraftStep_spec (d + (fuel + 1)) d (by omega) l h1 h2 h3
      have heq : d + 1 + fuel = d + (fuel + 1) := by omega
      rw [← heq] at s3
      obtain ⟨r1, r2, r3, r4⟩ := kraftIter_spec fuel (d + 1) (kraftStep d l) s1 s2 s3
      rw [heq] at r2 r3
      exact ⟨r1, r2, r3, fun k x => (r4 k x).trans (s4 k x)⟩

/-- **Kraft Weighted-Meet Lemma**: if `∑ 2^{depth t_i} ≤ 2^M` for a nonempty list of terms,
    their meet can be parenthesized to binary-gate depth at most `M`. -/
theorem kraft_weighted_meet {n : Nat} (hd : CloneTerm n) (tl : List (CloneTerm n)) (M : Nat)
    (hsum : sumNat (fun t => 2 ^ depth t) (hd :: tl) ≤ 2 ^ M) :
    ∃ t : CloneTerm n, depth t ≤ M ∧
      ∀ (k : Nat) (x : Fin n → Mk k), evalTerm x t = evalTerm x (meetAll hd tl) := by
  let l0 := (hd :: tl).map (fun t => (t, depth t))
  have hs0 : sumNat (fun p => 2 ^ p.2) l0 ≤ 2 ^ (0 + M) := by
    simp only [l0, sumNat_map, Nat.zero_add]; exact hsum
  obtain ⟨r1, r2, r3, r4⟩ := kraftIter_spec M 0 l0 (by simp [l0])
    (fun p hp => by rcases List.mem_map.mp hp with ⟨t, _, rfl⟩; exact ⟨Nat.le_refl _, Nat.zero_le _⟩)
    hs0
  simp only [Nat.zero_add] at r2 r3
  let res := kraftIter M 0 l0
  have hle_sum : res.length * 2 ^ M ≤ sumNat (fun p => 2 ^ p.2) res := by
    have := sumNat_le (fun _ => 2 ^ M) (fun p => 2 ^ p.2) res
      (fun p hp => Nat.pow_le_pow_right (by omega) (r2 p hp).2)
    rw [sumNat_const, Nat.mul_comm] at this; exact this
  have hlen1 : res.length = 1 := by
    have hmul : res.length * 2 ^ M ≤ 1 * 2 ^ M := by rw [Nat.one_mul]; exact Nat.le_trans hle_sum r3
    have hle := Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos M)
    have hr1' : 1 ≤ res.length := r1
    omega
  cases hres : res with
  | nil => rw [hres] at hlen1; cases hlen1
  | cons p ps =>
      cases ps with
      | cons _ _ => rw [hres] at hlen1; simp only [List.length_cons] at hlen1; exfalso; omega
      | nil =>
          obtain ⟨hdp, _⟩ := r2 p (show p ∈ res by rw [hres]; exact List.Mem.head _)
          have hpw : 2 ^ p.2 ≤ 2 ^ M := by
            have := r3; change sumNat (fun p => 2 ^ p.2) res ≤ 2 ^ M at this
            rw [hres] at this; simp only [sumNat, Nat.add_zero] at this; exact this
          have hwM : p.2 ≤ M := by
            by_cases hgt : M < p.2
            · exfalso
              have h1 : 2 ^ (M + 1) ≤ 2 ^ p.2 := Nat.pow_le_pow_right (by omega) hgt
              have h2 := Nat.two_pow_pos M
              rw [Nat.pow_succ] at h1; omega
            · omega
          refine ⟨p.1, Nat.le_trans hdp hwM, fun k x => ?_⟩
          have hev := r4 k x
          change evalListMeet x (res.map Prod.fst) = evalListMeet x (l0.map Prod.fst) at hev
          rw [hres] at hev
          simp only [List.map_cons, List.map_nil, evalListMeet, Mk.meet_top_right] at hev
          have hl0f : l0.map Prod.fst = hd :: tl := by
            simp only [l0, List.map_map]; exact List.map_id _
          rw [hl0f, evalListMeet_eq_meetAll] at hev
          exact hev

/-- **Theorem T6(1c) — Uniform Additive Depth Bound (`+4`)**: every cell admits an exact guard
    whose binary-gate depth exceeds `⌈log_2 L(t')⌉` by at most `4` for every exact guard `t'`. -/
theorem theorem_T6_depth_uniform_additive {k n : Nat} (g : Cell k n) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧
      ∀ t' : CloneTerm n, IsExactGuardFor g t' → depth t ≤ ceilLog2 (leafCount t') + 4 := by
  have hbpos := g.hblocks_pos
  have hbm := g.blocks_le_mLen
  have hmn := g.hLen_add_mLen
  by_cases hb1 : g.blocks = 1
  · have hrm := g.b1_mLen_eq_blockSize hb1
    obtain ⟨he, hs, hm⟩ := theorem_T6_depth_b1 g hb1
    by_cases hh0 : g.hLen = 0
    · obtain ⟨t, ht, hd⟩ := he hh0
      refine ⟨t, ht, fun t' ht' => ?_⟩
      have hl := (theorem_T1_even g hb1 hh0).1 t' ht'
      have hmo := ceilLog2_mono (show n ≤ leafCount t' by omega); omega
    · by_cases hc1 : g.blockSize ⟨0, g.hblocks_pos⟩ = 1
      · obtain ⟨t, ht, hd⟩ := hs (by omega) hc1
        refine ⟨t, ht, fun t' ht' => ?_⟩
        have hl := (theorem_T1_mixed_single g hb1 (by omega) hc1).1 t' ht'
        have hmo := ceilLog2_mono (show g.hLen + 1 ≤ leafCount t' by omega); omega
      · obtain ⟨t, ht, hd⟩ := hm (by omega)
        have hcp := g.blockSize_pos ⟨0, g.hblocks_pos⟩
        refine ⟨t, ht, fun t' ht' => ?_⟩
        have hl := (theorem_T1_mixed_multi g hb1 (by omega) (by omega)).1 t' ht'
        have hm1 := ceilLog2_mono (show g.blockSize ⟨0, g.hblocks_pos⟩ ≤ leafCount t' by omega)
        have hm2 := ceilLog2_mono (show g.hLen + 1 ≤ leafCount t' by omega)
        omega
  · have hb : 2 ≤ g.blocks := by omega
    let bQ (i : Fin g.blocks) : CloneTerm n :=
      let nxt := repLit g (cycShift g.hblocks_pos i 1)
      match g.neutralList with
      | [] => nuTerm nxt
      | v0 :: vs => if i.val < 2 then .join (balNeutGuard v0 vs) nxt else nuTerm nxt
    let bF (i : Fin g.blocks) : CloneTerm n :=
      let z := balBlockConj g i
      .join z (.meet (.invP z) (bQ i))
    let bfs := (List.finRange g.blocks).map bF
    let dxs := (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))
    cases hbfs : bfs with
    | nil => exfalso; have := congrArg List.length hbfs; simp [bfs] at this; omega
    | cons f0 fr =>
        let W := sumNat (fun t => 2 ^ depth t) (f0 :: (fr ++ dxs))
        obtain ⟨t, hdt, htev⟩ := kraft_weighted_meet f0 (fr ++ dxs) (ceilLog2 W) (le_two_pow_ceilLog2 W)
        have hbQ_eq : ∀ (i : Fin g.blocks) (x : Word k n), evalTerm (embed x) (bQ i) = evalTerm (embed x) (gammaStarQ g i) := by
          intro i x; dsimp only [bQ]; unfold gammaStarQ
          cases g.neutralList with
          | nil => rfl
          | cons v0 vs =>
              by_cases hlt : i.val < 2
              · simp [hlt, evalTerm, (balNeutGuard_spec v0 vs).1 k x]
              · simp [hlt]
        have hW_bound : W ≤ 4 * (g.blocks * (g.blocks - 1)) + 8 * g.mLen + 32 * g.hLen := by
          have hW_eq : W = sumNat (fun i => 2 ^ depth (bF i)) (List.finRange g.blocks) +
              sumNat (fun t => 2 ^ depth t) dxs := by
            dsimp only [W]
            rw [← List.cons_append, sumNat_append, ← hbfs]
            simp only [bfs, sumNat_map]
          have hdx_sum : sumNat (fun t => 2 ^ depth t) dxs ≤ 4 * (g.blocks * (g.blocks - 1)) := by
            simp only [dxs, sumNat_map]
            have hd8 : ∀ a : Fin g.blocks × Fin g.blocks,
                2 ^ depth (dxTerm (repLit g a.1) (repLit g a.2)) = 8 := by
              intro a; simp [dxTerm, repLit, normLit, litTerm, depth]
            rw [sumNat_congr (fun a => 2 ^ depth (dxTerm (repLit g a.1) (repLit g a.2)))
                  (fun _ => 8) (allPairs (List.finRange g.blocks)) (fun a _ => hd8 a),
                sumNat_const, allPairs_length, List.length_finRange]
            have hc := choose_two_mul_two g.blocks; omega
          have hbF_w : ∀ i : Fin g.blocks, 2 ^ depth (bF i) ≤
              8 * g.blockSize i + (if i.val < 2 then 16 * g.hLen else 0) := by
            intro i
            have hcz := (balBlockConj_spec g i).2
            have hci := g.blockSize_pos i
            have hz_pow : 2 ^ depth (balBlockConj g i) ≤ 2 * g.blockSize i :=
              Nat.le_trans (Nat.pow_le_pow_right (by omega) hcz)
                (Nat.le_trans (two_pow_ceilLog2_le hci) (by omega))
            have hq_pow : 2 ^ depth (bQ i) ≤
                2 + (if i.val < 2 then 4 * g.hLen else 0) := by
              dsimp only [bQ]
              cases hnl : g.neutralList with
              | nil =>
                  have hh : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
                  simp [nuTerm, depth, repLit, hh]
              | cons v0 vs =>
                  have hh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
                  by_cases hlt : i.val < 2
                  · simp only [hlt, ite_true, depth, repLit]
                    have hed := (balNeutGuard_spec v0 vs).2
                    rw [show vs.length + 2 = g.hLen + 1 by omega] at hed
                    have hp := Nat.le_trans (Nat.pow_le_pow_right (by omega) hed)
                      (two_pow_ceilLog2_succ_le (by omega : 1 ≤ g.hLen))
                    have hmx : max (depth (balNeutGuard v0 vs)) 0 = depth (balNeutGuard v0 vs) := by omega
                    rw [hmx, Nat.add_comm 1, Nat.pow_succ]; omega
                  · simp only [hlt, ite_false, nuTerm, depth, repLit]; exact Nat.le_refl 2
            have hdF : depth (bF i) = max (depth (balBlockConj g i) + 2) (depth (bQ i) + 2) - 0 := by
              simp only [bF, depth, Nat.sub_zero]; omega
            by_cases hcmp : depth (balBlockConj g i) ≤ depth (bQ i)
            · have he : depth (bF i) = depth (bQ i) + 2 := by omega
              rw [he, Nat.pow_succ, Nat.pow_succ]
              by_cases hlt : i.val < 2 <;> simp only [hlt, ite_true, ite_false] at hq_pow ⊢ <;> omega
            · have he : depth (bF i) = depth (balBlockConj g i) + 2 := by omega
              rw [he, Nat.pow_succ, Nat.pow_succ]; omega
          have hf_sum : sumNat (fun i => 2 ^ depth (bF i)) (List.finRange g.blocks) ≤
              8 * g.mLen + 32 * g.hLen := by
            have h1 := sumNat_le _ _ (List.finRange g.blocks) (fun i _ => hbF_w i)
            rw [sumNat_add, sumNat_mul_left, g.sum_blockSize] at h1
            let i0 : Fin g.blocks := ⟨0, by omega⟩; let i1 : Fin g.blocks := ⟨1, by omega⟩
            have h2 : sumNat (fun i : Fin g.blocks => if i.val < 2 then 16 * g.hLen else 0) (List.finRange g.blocks) =
                32 * g.hLen := by
              rw [sumNat_congr _ (fun i => (if i = i0 then 16 * g.hLen else 0) + (if i = i1 then 16 * g.hLen else 0)) _
                (fun i _ => by
                  by_cases h0 : i = i0
                  · subst h0; simp [i0, i1]
                  · by_cases h1' : i = i1
                    · subst h1'; simp [i0, i1]
                    · have hnt : ¬ i.val < 2 := fun hlt => by
                        have : i.val = 0 ∨ i.val = 1 := by omega
                        rcases this with e | e
                        · exact h0 (Fin.ext e)
                        · exact h1' (Fin.ext e)
                      simp [h0, h1', hnt]),
                sumNat_add, sumNat_ite_eq i0 _ _ (List.nodup_finRange _),
                sumNat_ite_eq i1 _ _ (List.nodup_finRange _),
                if_pos (List.mem_finRange i0), if_pos (List.mem_finRange i1)]; omega
            omega
          omega
        refine ⟨t, leaf_exact_transfer (gammaStar_exact g hb) (fun x => ?_), fun t' ht' => ?_⟩
        · rw [htev k (embed x)]
          have hstep : ∀ (l : List (Fin g.blocks)) (a : Fin g.blocks),
              evalTerm (embed x) (meetAll (bF a) (l.map bF ++ dxs)) =
              evalTerm (embed x) (meetAll (gammaStarF g a) (l.map (gammaStarF g) ++ dxs)) := by
            intro l; induction l with
            | nil =>
                intro a; simp only [List.map_nil, List.nil_append]
                rw [← evalListMeet_eq_meetAll, ← evalListMeet_eq_meetAll]
                simp only [evalListMeet, bF, gammaStarF, evalTerm, (balBlockConj_spec g a).1 x, hbQ_eq a x]
            | cons u us ih =>
                intro a; simp only [List.map_cons, List.cons_append, meetAll, evalTerm, ih u]
                simp only [bF, gammaStarF, evalTerm, (balBlockConj_spec g a).1 x, hbQ_eq a x]
          cases hfr : List.finRange g.blocks with
          | nil => exfalso; have := congrArg List.length hfr; simp at this; omega
          | cons i0 ir =>
              dsimp only [bfs] at hbfs; rw [hfr, List.map_cons] at hbfs
              injection hbfs with e1 e2; subst e1; subst e2
              have hgs : gammaStar g = meetAll (gammaStarF g i0) (ir.map (gammaStarF g) ++ dxs) := by
                unfold gammaStar; simp [hfr, dxs]
              rw [hgs]; exact hstep ir i0
        · have hl_lb : 4 * (g.blocks * (g.blocks - 1)) + 8 * g.mLen + 32 * g.hLen ≤ 16 * leafCount t' := by
            have hmul : g.blocks * (g.blocks - 1) ≤ g.blocks * g.blocks :=
              Nat.mul_le_mul_left g.blocks (Nat.sub_le _ _)
            have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
            have hbl : g.blocks ≤ g.blocks * g.blocks := Nat.le_mul_of_pos_right g.blocks hbpos
            have h3b : 4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks ≤ leafCount t' := by
              by_cases hh0 : g.hLen = 0
              · have := (theorem_T2_h0 g hb hh0).1 t' ht'; omega
              · by_cases hb2e : g.blocks = 2
                · have h := theorem_T3_lower_b2 g hb2e (by omega) t' ht'
                  rw [hb2e] at hbm ⊢
                  by_cases h5 : g.hLen ≤ 5
                  · have := h.1 h5; omega
                  · have := h.2 (by omega); omega
                · by_cases hb3 : g.blocks = 3
                  · have h := theorem_T3_lower_b3 g hb3 (by omega) t' ht'
                    rw [hb3] at hbm ⊢
                    by_cases h5 : g.hLen ≤ 5
                    · have := h.1 h5; omega
                    · have := h.2 (by omega); omega
                  · have h := theorem_T3_lower_b_ge4 g (by omega) (by omega) t' ht'; omega
            omega
          have hW_pow : W ≤ 2 ^ (ceilLog2 (leafCount t') + 4) := by
            have hp := le_two_pow_ceilLog2 (leafCount t')
            rw [Nat.pow_add]; omega
          exact Nat.le_trans hdt (ceilLog2_min hW_pow)

/-! ### 2. DAG (Circuit) Binary-Gate Size (Theorem T6(2)) -/

/-- Reference inside a straight-line DAG of length `len` over `n` variables, with optional `P`-flip. -/
inductive DagRef (n len : Nat) where
  | inp  : Fin n → Bool → DagRef n len
  | gate : Fin len → Bool → DagRef n len
  deriving DecidableEq

def DagRef.lift {n l1 l2 : Nat} (h : l1 ≤ l2) : DagRef n l1 → DagRef n l2
  | .inp v f => .inp v f
  | .gate i f => .gate ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ f

/-- Straight-line binary-gate DAG over `n` inputs with free unary `P` (optionally restricted to inputs). -/
structure Dag (n : Nat) where
  size   : Nat
  isJoin : Fin size → Bool
  lhs    : (i : Fin size) → DagRef n i.val
  rhs    : (i : Fin size) → DagRef n i.val
  out    : DagRef n size

def DagRef.isLeafP {n len : Nat} : DagRef n len → Prop
  | .inp _ _ => True
  | .gate _ f => f = false

/-- A DAG is `leaf-P` when internal unary `P`-flips on gate wires are disallowed. -/
def Dag.IsLeafP {n : Nat} (d : Dag n) : Prop :=
  (∀ i : Fin d.size, (d.lhs i).isLeafP ∧ (d.rhs i).isLeafP) ∧ d.out.isLeafP

def evalDagGate {k n : Nat} (x : Fin n → Mk k) (d : Dag n) : (i : Nat) → i < d.size → Mk k
  | i, hi =>
      let evalR {m : Nat} (hm : m ≤ i) : DagRef n m → Mk k
        | .inp v f => Mk.invPBool f (x v)
        | .gate j f => Mk.invPBool f (evalDagGate x d j.val (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.isLt hm) (Nat.le_of_lt hi)))
      let u := evalR (Nat.le_refl i) (d.lhs ⟨i, hi⟩)
      let v := evalR (Nat.le_refl i) (d.rhs ⟨i, hi⟩)
      if d.isJoin ⟨i, hi⟩ then Mk.join u v else Mk.meet u v
termination_by i => i

def evalDagRef {k n : Nat} (x : Fin n → Mk k) (d : Dag n) {m : Nat} (hm : m ≤ d.size) : DagRef n m → Mk k
  | .inp v f => Mk.invPBool f (x v)
  | .gate j f => Mk.invPBool f (evalDagGate x d j.val (Nat.lt_of_lt_of_le j.isLt hm))

def evalDag {k n : Nat} (x : Fin n → Mk k) (d : Dag n) : Mk k :=
  evalDagRef x d (Nat.le_refl d.size) d.out

theorem evalDagGate_eq {k n : Nat} (x : Fin n → Mk k) (d : Dag n) (i : Fin d.size) :
    evalDagGate x d i.val i.isLt =
      if d.isJoin i then Mk.join (evalDagRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                                 (evalDagRef x d (Nat.le_of_lt i.isLt) (d.rhs i))
      else Mk.meet (evalDagRef x d (Nat.le_of_lt i.isLt) (d.lhs i))
                   (evalDagRef x d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
  conv => lhs; unfold evalDagGate
  cases d.lhs i <;> cases d.rhs i <;> rfl

def IsExactGuardDag {k n : Nat} (g : Cell k n) (d : Dag n) : Prop :=
  ∀ x : Word k n, evalDag (embed x) d =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

/-- **Theorem T6(2a)**: `n - 1 ≤ d.size` for every exact-guard DAG. -/
theorem dag_size_ge_n_sub_one {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) : n - 1 ≤ d.size := by
  let addRef {m : Nat} (hm : m ≤ d.size) (r : DagRef n m)
      (st : (Nat → Bool) × (Fin n → Bool)) : (Nat → Bool) × (Fin n → Bool) :=
    match r with
    | .inp v _ => (st.1, fun w => st.2 w || decide (w = v))
    | .gate j _ => (fun idx => st.1 idx || decide (idx = j.val), st.2)
  have hadd_card : ∀ (t : Nat) (ht : t ≤ d.size) (r : DagRef n t) (ag : Nat → Bool) (ui : Fin n → Bool),
      (List.range t).countP (addRef ht r (ag, ui)).1 + (List.finRange n).countP (addRef ht r (ag, ui)).2 ≤
      (List.range t).countP ag + (List.finRange n).countP ui + 1 := by
    intro t ht r ag ui
    cases r with
    | inp v _ =>
        dsimp only [addRef]
        have hor := countP_or_add_and ui (fun w => decide (w = v)) (List.finRange n)
        rw [countP_eq_beq v _ (List.nodup_finRange n), if_pos (List.mem_finRange v)] at hor; omega
    | gate j _ =>
        dsimp only [addRef]
        have hor := countP_or_add_and ag (fun idx => decide (idx = j.val)) (List.range t)
        rw [countP_eq_beq j.val _ (nodup_range_cf _), if_pos (List.mem_range.mpr j.isLt)] at hor; omega
  have hreach : ∀ (t : Nat) (ht : t ≤ d.size),
      ∃ (ag : Nat → Bool) (ui : Fin n → Bool),
        (List.range t).countP ag + (List.finRange n).countP ui ≤ 1 + (d.size - t) ∧
        ∀ (x y : Fin n → Mk k),
          (∀ v, ui v = true → x v = y v) →
          (∀ (j : Nat) (hj : j < t), ag j = true →
            evalDagGate x d j (Nat.lt_of_lt_of_le hj ht) = evalDagGate y d j (Nat.lt_of_lt_of_le hj ht)) →
          evalDag x d = evalDag y d := by
    intro t ht
    have hdown : ∀ (step : Nat) (hs : step ≤ d.size),
        let t' := d.size - step
        ∃ (ag : Nat → Bool) (ui : Fin n → Bool),
          (List.range t').countP ag + (List.finRange n).countP ui ≤ 1 + step ∧
          ∀ (x y : Fin n → Mk k),
            (∀ v, ui v = true → x v = y v) →
            (∀ (j : Nat) (hj : j < t'), ag j = true →
              evalDagGate x d j (by omega) = evalDagGate y d j (by omega)) →
            evalDag x d = evalDag y d := by
      intro step; induction step with
      | zero =>
          intro _
          let st0 := addRef (Nat.le_refl d.size) d.out (fun _ => false, fun _ => false)
          refine ⟨st0.1, st0.2, ?_, fun x y hxy hgj => ?_⟩
          · have hc := hadd_card d.size (Nat.le_refl d.size) d.out (fun _ => false) (fun _ => false)
            have hz1 : (List.range d.size).countP (fun _ => false) = 0 := by simp [countP_eq_sumNat, sumNat_const]
            have hz2 : (List.finRange n).countP (fun _ => false) = 0 := by simp [countP_eq_sumNat, sumNat_const]
            rw [hz1, hz2] at hc; omega
          · unfold evalDag; cases ho : d.out with
            | inp v f =>
                simp only [evalDagRef]; congr 1; apply hxy; simp [st0, addRef, ho]
            | gate j f =>
                simp only [evalDagRef]; congr 1; exact hgj j.val (by simp [j.isLt]) (by simp [st0, addRef, ho])
      | succ s ih =>
          intro hs
          obtain ⟨ag, ui, hcard, heq⟩ := ih (by omega)
          let m := d.size - (s + 1)
          have hm_lt : m < d.size := by omega
          have hm_eq : d.size - s = m + 1 := by omega
          have hrange_split : (List.range (d.size - s)).countP ag =
              (List.range m).countP ag + (if ag m then 1 else 0) := by
            rw [hm_eq, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]; omega
          cases ham : ag m with
          | false =>
              refine ⟨ag, ui, ?_, fun x y hxy hgj => ?_⟩
              · rw [hrange_split, ham] at hcard; simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hcard
                change (List.range m).countP ag + (List.finRange n).countP ui ≤ 1 + (s + 1); omega
              · apply heq x y hxy; intro j hj hag
                by_cases hjm : j = m
                · subst hjm; rw [ham] at hag; cases hag
                · exact hgj j (by omega) hag
          | true =>
              let st1 := addRef (Nat.le_of_lt hm_lt) (d.lhs ⟨m, hm_lt⟩) (ag, ui)
              let st2 := addRef (Nat.le_of_lt hm_lt) (d.rhs ⟨m, hm_lt⟩) st1
              have hc1 := hadd_card m (Nat.le_of_lt hm_lt) (d.lhs ⟨m, hm_lt⟩) ag ui
              have hc2 := hadd_card m (Nat.le_of_lt hm_lt) (d.rhs ⟨m, hm_lt⟩) st1.1 st1.2
              rw [hrange_split, ham] at hcard
              refine ⟨st2.1, st2.2, ?_, fun x y hxy hgj => ?_⟩
              · simp only [ite_true] at hcard
                have hc2' : (List.range m).countP st2.1 + (List.finRange n).countP st2.2 ≤
                    (List.range m).countP st1.1 + (List.finRange n).countP st1.2 + 1 := hc2
                have hc1' : (List.range m).countP st1.1 + (List.finRange n).countP st1.2 ≤
                    (List.range m).countP ag + (List.finRange n).countP ui + 1 := hc1
                change (List.range m).countP st2.1 + (List.finRange n).countP st2.2 ≤ 1 + (s + 1); omega
              · have href_eq : ∀ (r : DagRef n m) (a0 : Nat → Bool) (u0 : Fin n → Bool),
                    (∀ v, (addRef (Nat.le_of_lt hm_lt) r (a0, u0)).2 v = true → x v = y v) →
                    (∀ (j : Nat) (hj : j < m), (addRef (Nat.le_of_lt hm_lt) r (a0, u0)).1 j = true →
                      evalDagGate x d j (by omega) = evalDagGate y d j (by omega)) →
                    evalDagRef x d (Nat.le_of_lt hm_lt) r = evalDagRef y d (Nat.le_of_lt hm_lt) r := by
                  intro r a0 u0 hu ha; cases r with
                  | inp v f => simp only [evalDagRef]; congr 1; exact hu v (by simp [addRef])
                  | gate j f => simp only [evalDagRef]; congr 1; exact ha j.val j.isLt (by simp [addRef])
                have hmono : ∀ (r : DagRef n m) (st : (Nat → Bool) × (Fin n → Bool)),
                    (∀ v, st.2 v = true → (addRef (Nat.le_of_lt hm_lt) r st).2 v = true) ∧
                    (∀ j, st.1 j = true → (addRef (Nat.le_of_lt hm_lt) r st).1 j = true) := by
                  intro r st; cases r with
                  | inp _ _ => exact ⟨fun v hv => by simp [addRef, hv], fun j hj => hj⟩
                  | gate _ _ => exact ⟨fun v hv => hv, fun j hj => by simp [addRef, hj]⟩
                have hmono1 := hmono (d.lhs ⟨m, hm_lt⟩) (ag, ui)
                have hmono2 := hmono (d.rhs ⟨m, hm_lt⟩) st1
                have hlhs := href_eq (d.lhs ⟨m, hm_lt⟩) ag ui (fun v hv => hxy v (hmono2.1 v hv))
                  (fun j hj ha => hgj j hj (hmono2.2 j ha))
                have hrhs := href_eq (d.rhs ⟨m, hm_lt⟩) st1.1 st1.2 hxy hgj
                apply heq x y (fun v hv => hxy v (hmono2.1 v (hmono1.1 v hv)))
                intro j hj hag
                by_cases hjm : j = m
                · subst hjm; rw [evalDagGate_eq x d ⟨m, hm_lt⟩, evalDagGate_eq y d ⟨m, hm_lt⟩, hlhs, hrhs]
                · exact hgj j (by omega) (hmono2.2 j (hmono1.2 j hag))
    obtain ⟨ag, ui, hcard, heq⟩ := hdown (d.size - t) (by omega)
    have hteq : d.size - (d.size - t) = t := by omega
    refine ⟨ag, ui, by rwa [hteq] at hcard, fun x y hxy hgj => heq x y hxy (fun j hj hag => hgj j (by omega) hag)⟩
  obtain ⟨ag, ui, hcard, heq⟩ := hreach 0 (Nat.zero_le _)
  simp only [List.range_zero, List.countP_nil, Nat.zero_add, Nat.sub_zero] at hcard
  have hk_pos : 0 < k := by have := g.hblocks_pos; have := nonfixed_block_count_le g; omega
  have htop : evalDag (embed g.rep) d = .top := by rw [hd g.rep, cellOfRepresentative g]; simp
  have hall : ∀ v ∈ List.finRange n, ui v = true := by
    intro v _
    cases huv : ui v with
    | true => rfl
    | false =>
        exfalso
        let x' : Word k n := fun w => if w = v then match g.rep v with | none => some (⟨0, hk_pos⟩, false) | some _ => none else g.rep w
        have he := heq (embed g.rep) (embed x') (fun w hw => by
          have hwv : w ≠ v := fun e => by subst e; rw [huv] at hw; cases hw
          simp [embed, x', hwv]) (fun _ hj => absurd hj (Nat.not_lt_zero _))
        have hnm : cellOfWord x' ≠ some g := by
          cases hrv : g.rep v with
          | none => exact not_match_of_support_diff g (i := v) (Or.inr ⟨by simp [x', hrv], hrv⟩)
          | some _ => exact not_match_of_support_diff g (i := v) (Or.inl ⟨by simp [x', hrv], by rw [hrv]; intro h; cases h⟩)
        have hnt : evalDag (embed x') d ≠ .top := by
          rw [hd x', if_neg hnm]; split <;> intro h <;> cases h
        exact hnt (he.symm.trans htop)
  rw [List.countP_eq_length.mpr hall, List.length_finRange] at hcard
  omega

/-- Collapse orbit `oi` to `e` and keep all other elements fixed. -/
private def eraseMkMap {k : Nat} (oi : Fin k) : Mk k → Mk k
  | .bot => .bot
  | .top => .top
  | .neut => .neut
  | .atom o s => if o = oi then .neut else .atom o s

private def eraseAtomMap {k : Nat} (oi : Fin k) : RAtom k → RAtom k
  | none => none
  | some (o, s) => if o = oi then none else some (o, s)

/-- Classify a DAG gate's pair `(lhs(x), rhs(x))` into one of `b^2` buckets `Fin b × Fin b`. -/
private def dagGateBucket {k n : Nat} (g : Cell k n) (d : Dag n) (i : Fin d.size) :
    Option (Fin g.blocks × Fin g.blocks) :=
  let u := evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i)
  let v := evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i)
  match u, v with
  | .neut, .atom o _ => if h : o.val < g.blocks then some (⟨o.val, h⟩, ⟨o.val, h⟩) else none
  | .atom o _, .neut => if h : o.val < g.blocks then some (⟨o.val, h⟩, ⟨o.val, h⟩) else none
  | .atom o1 s1, .atom o2 s2 =>
      if h1 : o1.val < g.blocks then if h2 : o2.val < g.blocks then
        if o1.val = o2.val then
          if s1 = s2 then none else some (⟨o1.val, h1⟩, ⟨o1.val, h1⟩)
        else
          let a := min o1.val o2.val; let b := max o1.val o2.val
          if xor s1 s2 then some (⟨b, by omega⟩, ⟨a, by omega⟩)
          else some (⟨a, by omega⟩, ⟨b, by omega⟩)
      else none else none
  | _, _ => none

private theorem dag_hom_preserve {k n : Nat} (d : Dag n) (φ : Mk k → Mk k)
    (hP : ∀ f u, φ (Mk.invPBool f u) = Mk.invPBool f (φ u))
    (x y : Fin n → Mk k) (hxy : ∀ v, φ (x v) = y v)
    (hg : ∀ i : Fin d.size,
      let u := evalDagRef x d (Nat.le_of_lt i.isLt) (d.lhs i)
      let v := evalDagRef x d (Nat.le_of_lt i.isLt) (d.rhs i)
      (if d.isJoin i then φ (Mk.join u v) = Mk.join (φ u) (φ v)
       else φ (Mk.meet u v) = Mk.meet (φ u) (φ v))) :
    φ (evalDag x d) = evalDag y d := by
  have hind : ∀ (m : Nat) (hm : m < d.size), φ (evalDagGate x d m hm) = evalDagGate y d m hm := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef n m), φ (evalDagRef x d (Nat.le_of_lt hm) r) = evalDagRef y d (Nat.le_of_lt hm) r := by
          intro r; cases r with
          | inp v f => simp [evalDagRef, hP, hxy]
          | gate j f => simp [evalDagRef, hP, ih j.val j.isLt (Nat.lt_trans j.isLt hm)]
        rw [evalDagGate_eq x d ⟨m, hm⟩, evalDagGate_eq y d ⟨m, hm⟩]
        have hgm := hg ⟨m, hm⟩; dsimp only at hgm
        cases hj : d.isJoin ⟨m, hm⟩ <;> simp only [hj, Bool.false_eq_true, ite_true, ite_false] at hgm ⊢ <;>
          rw [hgm, href, href]
  unfold evalDag; cases d.out with
  | inp v f => simp [evalDagRef, hP, hxy]
  | gate j f => simp [evalDagRef, hP, hind j.val j.isLt]

private theorem dag_inRgExt {k n : Nat} (g : Cell k n) (d : Dag n) :
    ∀ {m : Nat} (hm : m ≤ d.size) (r : DagRef n m),
      InRgExt g (evalDagRef (embed g.rep) d hm r) := by
  have hinvP : ∀ (f : Bool) (u : Mk k), InRgExt g u → InRgExt g (Mk.invPBool f u) := by
    intro f u hu; cases u with
    | bot | top | neut => cases f <;> trivial
    | atom _ _ => simpa [Mk.invPBool_atom, InRgExt] using hu
  have hgate : ∀ (m : Nat) (hm : m < d.size), InRgExt g (evalDagGate (embed g.rep) d m hm) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
        intro hm
        have href : ∀ (r : DagRef n m), InRgExt g (evalDagRef (embed g.rep) d (Nat.le_of_lt hm) r) := by
          intro r; cases r with
          | inp v f =>
              apply hinvP; simp only [embed]; cases hrv : g.rep v with
              | none => trivial
              | some ob => exact g.orbit_lt_blocks v ob.1 ob.2 hrv
          | gate j f => exact hinvP f _ (ih j.val j.isLt (Nat.lt_trans j.isLt hm))
        have hu := href (d.lhs ⟨m, hm⟩); have hv := href (d.rhs ⟨m, hm⟩)
        rw [evalDagGate_eq (embed g.rep) d ⟨m, hm⟩]
        cases d.isJoin ⟨m, hm⟩
        · simp only [Bool.false_eq_true, ite_false]
          cases h : Mk.meet _ _ with
          | bot | top | neut => trivial
          | atom _ _ =>
              rcases Mk.meet_atom_cases _ _ (by rw [h]; trivial) with h1 | h2
              · rw [← h1, h] at hu; exact hu
              · rw [← h2, h] at hv; exact hv
        · simp only [ite_true]
          cases h : Mk.join _ _ with
          | bot | top | neut => trivial
          | atom _ _ =>
              rcases Mk.join_atom_cases _ _ (by rw [h]; trivial) with h1 | h2
              · rw [← h1, h] at hu; exact hu
              · rw [← h2, h] at hv; exact hv
  intro m hm r; cases r with
  | inp v f =>
      apply hinvP; simp only [embed]; cases hrv : g.rep v with
      | none => trivial
      | some ob => exact g.orbit_lt_blocks v ob.1 ob.2 hrv
  | gate j f => exact hinvP f _ (hgate j.val (Nat.lt_of_lt_of_le j.isLt hm))

/-- **Theorem T6(2b)**: `b^2 ≤ d.size` for every exact-guard DAG (`b ≥ 1`). -/
theorem dag_size_ge_b_sq {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) : g.blocks * g.blocks ≤ d.size := by
  have htop : evalDag (embed g.rep) d = .top := by rw [hd g.rep, cellOfRepresentative g]; simp
  by_cases hb1 : g.blocks = 1
  · rw [hb1, Nat.one_mul]
    cases hs : d.size with
    | zero =>
        exfalso; cases ho : d.out with
        | gate j _ => exact absurd j.isLt (by omega)
        | inp v f =>
            have : evalDag (embed g.rep) d = Mk.invPBool f (embed g.rep v) := by
              unfold evalDag; rw [ho]; rfl
            have ha : Mk.isCarrierAtom (evalDag (embed g.rep) d) := by
              rw [this, embed, ← embedAtom_invPBool]; exact embedAtom_isCarrierAtom _
            rw [htop] at ha; cases ha
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  · have hb2 : 2 ≤ g.blocks := by have := g.hblocks_pos; omega
    have hhit : ∀ p : Fin g.blocks × Fin g.blocks, ∃ i : Fin d.size, dagGateBucket g d i = some p := by
      intro ⟨a, b⟩
      by_cases hab : (List.finRange d.size).any (fun i => decide (dagGateBucket g d i = some (a, b))) = true
      · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hab; exact ⟨i, decide_eq_true_iff.mp hi⟩
      · exfalso
        have hnone : ∀ i : Fin d.size, dagGateBucket g d i ≠ some (a, b) := fun i he =>
          hab (List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true_iff.mpr he⟩)
        by_cases heq : a.val = b.val
        · have hab' : a = b := Fin.ext heq; subst hab'
          let oi := g.blockOrbit a
          let x' : Word k n := fun v => eraseAtomMap oi (g.rep v)
          have hP : ∀ f u, eraseMkMap oi (Mk.invPBool f u) = Mk.invPBool f (eraseMkMap oi u) := by
            intro f u; cases u with
            | bot | top | neut => cases f <;> rfl
            | atom o s => simp only [Mk.invPBool_atom, eraseMkMap]; by_cases h : o = oi <;> simp [h, Mk.invPBool_neut, Mk.invPBool_atom]
          have hpres := dag_hom_preserve d (eraseMkMap oi) hP (embed g.rep) (embed x')
            (fun v => by simp only [embed, x']; cases g.rep v with | none => rfl | some ob => simp only [embedAtom, eraseMkMap, eraseAtomMap]; split <;> rfl)
            (fun i => by
              have hni := hnone i; unfold dagGateBucket at hni
              generalize evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i) = u at hni ⊢
              generalize evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i) = v at hni ⊢
              have her : ∀ o1 s1 o2 s2,
                  (o1 = oi → o2 = oi → s1 = s2) →
                  ((if o1 = oi then Mk.neut else .atom o1 s1) = (if o2 = oi then Mk.neut else .atom o2 s2) ↔
                   Mk.atom o1 s1 = .atom o2 s2) := by
                intro o1 s1 o2 s2 hsame; by_cases h1 : o1 = oi <;> by_cases h2 : o2 = oi
                · subst h1; subst h2; simp [hsame rfl rfl]
                · subst h1; simp [h2, Ne.symm h2]
                · subst h2; simp [h1]
                · simp [h1, h2]
              have hsame_of_ni : ∀ o1 s1 o2 s2,
                  (match Mk.atom o1 s1, Mk.atom o2 s2 with
                   | .atom o1 s1, .atom o2 s2 =>
                       if h1 : o1.val < g.blocks then if h2 : o2.val < g.blocks then
                         if o1.val = o2.val then
                           if s1 = s2 then none else some (⟨o1.val, h1⟩, ⟨o1.val, h1⟩)
                         else
                           let a := min o1.val o2.val; let b := max o1.val o2.val
                           if xor s1 s2 then some (⟨b, by omega⟩, ⟨a, by omega⟩)
                           else some (⟨a, by omega⟩, ⟨b, by omega⟩)
                       else none else none
                   | _, _ => none) ≠ some (a, a) →
                  o1 = oi → o2 = oi → s1 = s2 := by
                intro o1 s1 o2 s2 h e1 e2; subst e1; subst e2
                by_cases hs : s1 = s2
                · exact hs
                · exfalso; apply h; simp [oi, Cell.blockOrbit, a.isLt, hs]
              cases d.isJoin i <;> simp only [Bool.false_eq_true, ite_true, ite_false]
              · cases u with
                | bot => simp [eraseMkMap, Mk.meet_bot_left]
                | top => simp [eraseMkMap, Mk.meet_top_left]
                | neut => cases v with
                  | bot => simp [eraseMkMap, Mk.meet_bot_right]
                  | top => simp [eraseMkMap, Mk.meet_top_right]
                  | neut => simp [eraseMkMap, Mk.meet_self]
                  | atom o2 s2 =>
                      have hne2 : o2 ≠ oi := fun h => by
                        subst h; simp [oi, Cell.blockOrbit, a.isLt] at hni
                      simp [eraseMkMap, hne2, Mk.meet_ne_atoms .neut (.atom o2 s2) trivial trivial (fun h => by cases h)]
                | atom o1 s1 => cases v with
                  | bot => simp [eraseMkMap, Mk.meet_bot_right]
                  | top => simp [eraseMkMap, Mk.meet_top_right]
                  | neut =>
                      have hne1 : o1 ≠ oi := fun h => by
                        subst h; simp [oi, Cell.blockOrbit, a.isLt] at hni
                      simp [eraseMkMap, hne1, Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
                  | atom o2 s2 =>
                      by_cases he : Mk.atom o1 s1 = .atom o2 s2
                      · rw [he, Mk.meet_self, Mk.meet_self]
                      · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]
                        simp only [eraseMkMap]
                        have hne_er : (if o1 = oi then Mk.neut else .atom o1 s1) ≠ (if o2 = oi then Mk.neut else .atom o2 s2) :=
                          mt (her o1 s1 o2 s2 (hsame_of_ni o1 s1 o2 s2 hni)).mp he
                        rw [Mk.meet_ne_atoms _ _ (by split <;> trivial) (by split <;> trivial) hne_er]
              · cases u with
                | bot => simp [eraseMkMap, Mk.join_bot_left]
                | top => simp [eraseMkMap, Mk.join_top_left]
                | neut => cases v with
                  | bot => simp [eraseMkMap, Mk.join_bot_right]
                  | top => simp [eraseMkMap, Mk.join_top_right]
                  | neut => simp [eraseMkMap, Mk.join_self]
                  | atom o2 s2 =>
                      have hne2 : o2 ≠ oi := fun h => by
                        subst h; simp [oi, Cell.blockOrbit, a.isLt] at hni
                      simp [eraseMkMap, hne2, Mk.join_ne_atoms .neut (.atom o2 s2) trivial trivial (fun h => by cases h)]
                | atom o1 s1 => cases v with
                  | bot => simp [eraseMkMap, Mk.join_bot_right]
                  | top => simp [eraseMkMap, Mk.join_top_right]
                  | neut =>
                      have hne1 : o1 ≠ oi := fun h => by
                        subst h; simp [oi, Cell.blockOrbit, a.isLt] at hni
                      simp [eraseMkMap, hne1, Mk.join_ne_atoms (.atom o1 s1) .neut trivial trivial (fun h => by cases h)]
                  | atom o2 s2 =>
                      by_cases he : Mk.atom o1 s1 = .atom o2 s2
                      · rw [he, Mk.join_self, Mk.join_self]
                      · rw [Mk.join_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he]
                        simp only [eraseMkMap]
                        have hne_er : (if o1 = oi then Mk.neut else .atom o1 s1) ≠ (if o2 = oi then Mk.neut else .atom o2 s2) :=
                          mt (her o1 s1 o2 s2 (hsame_of_ni o1 s1 o2 s2 hni)).mp he
                        rw [Mk.join_ne_atoms _ _ (by split <;> trivial) (by split <;> trivial) hne_er])
          let r : Fin g.blocks := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, g.hblocks_pos⟩
          have hra : r ≠ a := fun h => by have := congrArg Fin.val h; dsimp [r] at this; by_cases h0 : a.val = 0 <;> simp [h0] at this <;> omega
          have hnm := not_match_of_support_diff g (x := x') (i := g.repCoord a)
            (Or.inl ⟨by dsimp only [x']; rw [g.repCoord_val a]; simp [eraseAtomMap, oi, Cell.blockOrbit], by rw [g.repCoord_val a]; intro h; cases h⟩)
          have hnd := not_disjoint_of_supp_some g (x := x') (g.repCoord_inB_false r)
            (by dsimp only [x']; rw [g.repCoord_val r]; simp only [eraseAtomMap, oi]
                have hne_ra : (⟨r.val, Nat.lt_of_lt_of_le r.isLt (nonfixed_block_count_le g)⟩ : Fin k) ≠ g.blockOrbit a :=
                  fun h => hra (Fin.ext (congrArg (fun z : Fin k => z.val) h))
                simp only [hne_ra, ite_false]; intro h; cases h)
          have hbot : evalDag (embed x') d = .bot := by rw [hd x', if_neg hnm, if_neg hnd]
          rw [htop, hbot] at hpres; cases hpres
        · let oi := g.blockOrbit (if a.val < b.val then a else b)
          let oj := g.blockOrbit (if a.val < b.val then b else a)
          let flip : Bool := decide (b.val < a.val)
          have hne_o : oi ≠ oj := fun h => by
            have := congrArg Fin.val h; dsimp [oi, oj, Cell.blockOrbit] at this
            by_cases hlt : a.val < b.val <;> simp [hlt] at this <;> omega
          let x' : Word k n := fun v => mergeAtomMap oi oj flip (g.rep v)
          have hpres := dag_hom_preserve d (mergeMkMap oi oj flip)
            (fun f u => mergeMkMap_invPBool oi oj flip f u) (embed g.rep) (embed x')
            (fun v => by simp [embed, x', mergeMkMap_embedAtom])
            (fun i => by
              have hni := hnone i
              have hu_rg : InRgExt g (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i)) := by
                exact dag_inRgExt g d (Nat.le_of_lt i.isLt) (d.lhs i)
              have hv_rg : InRgExt g (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i)) := by
                exact dag_inRgExt g d (Nat.le_of_lt i.isLt) (d.rhs i)
              have hnot_cross : isDCrossPair oi.val oj.val flip
                  (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i))
                  (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i)) = false := by
                unfold dagGateBucket at hni
                generalize evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i) = u at hni hu_rg ⊢
                generalize evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i) = v at hni hv_rg ⊢
                cases u <;> cases v <;> try rfl
                rename_i o1 s1 o2 s2
                dsimp only [InRgExt] at hu_rg hv_rg
                simp only [hu_rg, hv_rg, dite_true] at hni
                simp only [isDCrossPair, decide_eq_false_iff_not]
                intro ⟨hor, hxf⟩
                have hno : o1.val ≠ o2.val := by
                  have : oi.val ≠ oj.val := fun h => hne_o (Fin.ext h)
                  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                simp only [hno, ite_false] at hni
                by_cases hlt : a.val < b.val
                · have hf : flip = false := by simp [flip]; omega
                  rw [hf] at hxf; simp only [hxf, Bool.false_eq_true, ite_false] at hni
                  have hmin : min o1.val o2.val = a.val ∧ max o1.val o2.val = b.val := by
                    dsimp only [oi, oj, Cell.blockOrbit] at hor; simp only [hlt, ite_true] at hor
                    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
                  apply hni; congr 1; exact Prod.ext (Fin.ext hmin.1) (Fin.ext hmin.2)
                · have hgt : b.val < a.val := by omega
                  have hf : flip = true := by simp [flip, hgt]
                  rw [hf] at hxf; simp only [hxf, ite_true] at hni
                  have hmin : min o1.val o2.val = b.val ∧ max o1.val o2.val = a.val := by
                    dsimp only [oi, oj, Cell.blockOrbit] at hor; simp only [hlt, ite_false] at hor
                    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
                  apply hni; congr 1; exact Prod.ext (Fin.ext hmin.2) (Fin.ext hmin.1)
              cases d.isJoin i
              · simp only [Bool.false_eq_true, ite_false]
                exact hasseDist_eq_zero_iff.mp (Nat.le_zero.mp (by
                  have := mergeMkMap_defect_meet hne_o flip
                    (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i))
                    (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i))
                  rw [hnot_cross] at this; exact this))
              · simp only [ite_true]
                exact hasseDist_eq_zero_iff.mp (Nat.le_zero.mp (by
                  have := mergeMkMap_defect_join hne_o flip
                    (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.lhs i))
                    (evalDagRef (embed g.rep) d (Nat.le_of_lt i.isLt) (d.rhs i))
                  rw [hnot_cross] at this; exact this)))
          let bi : Fin g.blocks := if a.val < b.val then a else b
          let bj : Fin g.blocks := if a.val < b.val then b else a
          have hne_b : bi ≠ bj := fun h => hne_o (by simp [oi, oj, bi, bj, h])
          have hxi : x' (g.repCoord bi) = some (oj, xor false flip) := by
            simp [x', g.repCoord_val bi, mergeAtomMap, oi, bi, Cell.blockOrbit]
          have hxj : x' (g.repCoord bj) = some (oj, false) := by
            dsimp only [x']; rw [g.repCoord_val bj]; simp only [mergeAtomMap]
            change (if oj = oi then some (oj, false ^^ flip) else some (oj, false)) = some (oj, false)
            simp [hne_o.symm]
          have hnm := not_match_of_orbit_merge g hne_b (g.repCoord_inBlock bi) (g.repCoord_inBlock bj) hxi hxj
          have hnd := not_disjoint_of_supp_some g (x := x') (g.repCoord_inB_false bj) (by rw [hxj]; intro h; cases h)
          have hbot : evalDag (embed x') d = .bot := by rw [hd x', if_neg hnm, if_neg hnd]
          rw [htop, hbot] at hpres; cases hpres
    -- Pigeonhole: `b^2` distinct pairs hit by `d.size` gates.
    let pairs := (List.finRange g.blocks).flatMap (fun a => (List.finRange g.blocks).map (fun b => (a, b)))
    have hnd : pairs.Nodup := by
      have hgen : ∀ l : List (Fin g.blocks), l.Nodup →
          (l.flatMap (fun a => (List.finRange g.blocks).map (fun b => (a, b)))).Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.Pairwise.nil
        | cons a as ih =>
            intro hl; rcases List.pairwise_cons.mp hl with ⟨hna, hnas⟩
            simp only [List.flatMap_cons]
            refine List.pairwise_append.mpr ⟨nodup_map_of_inj _ (fun _ _ h => by injection h) _ (List.nodup_finRange _), ih hnas, ?_⟩
            intro p hp q hq he; subst he
            rcases List.mem_map.mp hp with ⟨_, _, e1⟩
            rcases List.mem_flatMap.mp hq with ⟨a', ha', hq'⟩
            rcases List.mem_map.mp hq' with ⟨_, _, e2⟩
            rw [← e1] at e2; exact hna a' ha' (congrArg Prod.fst e2).symm
      exact hgen _ (List.nodup_finRange _)
    have hlen : pairs.length = g.blocks * g.blocks := by
      have hgen : ∀ l : List (Fin g.blocks), (l.flatMap (fun a => (List.finRange g.blocks).map (fun b => (a, b)))).length = l.length * g.blocks := by
        intro l; induction l with
        | nil => simp
        | cons _ as ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
      rw [hgen, List.length_finRange]
    have hle : pairs.length ≤ d.size := by
      have hcnt : ∀ l : List (Fin g.blocks × Fin g.blocks), l.Nodup →
          (∀ p ∈ l, ∃ i : Fin d.size, dagGateBucket g d i = some p) →
          l.length ≤ (List.finRange d.size).countP (fun i => match dagGateBucket g d i with | some p => memDecList p l | none => false) := by
        intro l; induction l with
        | nil => intro _ _; exact Nat.zero_le _
        | cons p ps ih =>
            intro hl hh
            rcases List.pairwise_cons.mp hl with ⟨hnp, hnps⟩
            have ihm := ih hnps (fun q hq => hh q (List.Mem.tail _ hq))
            obtain ⟨ip, hip⟩ := hh p (List.Mem.head _)
            have hadd := sumNat_le
              (fun i : Fin d.size =>
                (if (match dagGateBucket g d i with | some q => memDecList q ps | none => false) then 1 else 0) +
                (if i = ip then 1 else 0))
              (fun i : Fin d.size =>
                if (match dagGateBucket g d i with | some q => memDecList q (p :: ps) | none => false) then 1 else 0)
              (List.finRange d.size)
              (fun i _ => by
                by_cases hi : i = ip
                · subst hi; rw [hip]
                  have hnf : memDecList p ps = false := (memDecList_eq_false p ps).mpr (fun hm => hnp p hm rfl)
                  simp [hnf, memDecList]
                · simp only [hi, ite_false, Nat.add_zero]
                  cases dagGateBucket g d i with
                  | none => simp
                  | some q => cases hm : memDecList q ps <;> simp [memDecList, hm])
            rw [sumNat_add, ← countP_eq_sumNat, ← countP_eq_sumNat,
                sumNat_ite_eq ip 1 _ (List.nodup_finRange _), if_pos (List.mem_finRange ip)] at hadd
            simp only [List.length_cons]; omega
      exact Nat.le_trans (hcnt pairs hnd (fun p _ => hhit p)) (Nat.le_trans List.countP_le_length (by rw [List.length_finRange]; exact Nat.le_refl _))
    omega

/-- **Theorem T6(2)**: Combined DAG lower bound `max (n - 1) (b * b) ≤ d.size`. -/
theorem theorem_T6_dag_lower {k n : Nat} (g : Cell k n) (d : Dag n)
    (hd : IsExactGuardDag g d) : max (n - 1) (g.blocks * g.blocks) ≤ d.size :=
  Nat.max_le.mpr ⟨dag_size_ge_n_sub_one g d hd, dag_size_ge_b_sq g d hd⟩

/-- Simple unindexed wire reference for ergonomic straight-line DAG construction. -/
private abbrev WRef (n : Nat) := (Fin n ⊕ Nat) × Bool

private structure WGate (n : Nat) where
  isJoin : Bool
  l      : WRef n
  r      : WRef n

private def WRef.wf {n : Nat} (m : Nat) : WRef n → Prop
  | (.inl _, _) => True
  | (.inr j, _) => j < m

private def WRef.lp {n : Nat} : WRef n → Prop
  | (.inl _, _) => True
  | (.inr _, f) => f = false

private def WRef.toDagRef {n m : Nat} (r : WRef n) (h : r.wf m) : DagRef n m :=
  match r with
  | (.inl v, f) => .inp v f
  | (.inr j, f) => .gate ⟨j, h⟩ f

private def evalWList {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) : Nat → Mk k
  | i =>
      if h : i < gs.length then
        let gt := gs[i]'h
        let ev : WRef n → Mk k
          | (.inl v, f) => Mk.invPBool f (x v)
          | (.inr j, f) => if hj : j < i then Mk.invPBool f (evalWList x gs j) else .bot
        if gt.isJoin then Mk.join (ev gt.l) (ev gt.r) else Mk.meet (ev gt.l) (ev gt.r)
      else .bot
termination_by i => i

private def evalWRef {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) : WRef n → Mk k
  | (.inl v, f) => Mk.invPBool f (x v)
  | (.inr j, f) => Mk.invPBool f (evalWList x gs j)

private def wfWList {n : Nat} (gs : List (WGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).l.wf i ∧ (gs[i]'hi).r.wf i

private def lpWList {n : Nat} (gs : List (WGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).l.lp ∧ (gs[i]'hi).r.lp

private def compileDag {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (out : WRef n) (hout : out.wf gs.length) : Dag n where
  size := gs.length
  isJoin i := (gs[i.val]'i.isLt).isJoin
  lhs i := (gs[i.val]'i.isLt).l.toDagRef (hwf i.val i.isLt).1
  rhs i := (gs[i.val]'i.isLt).r.toDagRef (hwf i.val i.isLt).2
  out := out.toDagRef hout

private theorem eval_compileDag {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n))
    (hwf : wfWList gs) (out : WRef n) (hout : out.wf gs.length) :
    evalDag x (compileDag gs hwf out hout) = evalWRef x gs out := by
  have hind : ∀ (i : Nat) (hi : i < gs.length),
      evalDagGate x (compileDag gs hwf out hout) i hi = evalWList x gs i := by
    intro i; induction i using Nat.strongRecOn with
    | ind i ih =>
        intro hi
        rw [evalDagGate_eq x (compileDag gs hwf out hout) ⟨i, hi⟩]
        conv => rhs; unfold evalWList
        simp only [hi, dite_true]
        have href : ∀ (r : WRef n) (hr : r.wf i),
            evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) (r.toDagRef hr) = evalWRef x gs r := by
          intro r hr; rcases r with ⟨_ | j, f⟩
          · rfl
          · exact congrArg (Mk.invPBool f) (ih j hr (Nat.lt_trans hr hi))
        have hev_eq : ∀ (r : WRef n), r.wf i →
            (match r with
             | (.inl v, f) => Mk.invPBool f (x v)
             | (.inr j, f) => if hj : j < i then Mk.invPBool f (evalWList x gs j) else .bot) =
            evalWRef x gs r := by
          intro r hr; rcases r with ⟨_ | j, f⟩
          · rfl
          · have hj : j < i := hr; simp only [hj, dite_true, evalWRef]
        change (if (gs[i]'hi).isJoin then
                  Mk.join (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).l.toDagRef (hwf i hi).1))
                          (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).r.toDagRef (hwf i hi).2))
                else
                  Mk.meet (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).l.toDagRef (hwf i hi).1))
                          (evalDagRef x (compileDag gs hwf out hout) (Nat.le_of_lt hi) ((gs[i]'hi).r.toDagRef (hwf i hi).2))) = _
        rw [href _ (hwf i hi).1, href _ (hwf i hi).2, hev_eq _ (hwf i hi).1, hev_eq _ (hwf i hi).2]
  unfold evalDag; rcases out with ⟨v | j, f⟩
  · rfl
  · exact congrArg (Mk.invPBool f) (hind j hout)

private theorem compileDag_isLeafP {n : Nat} (gs : List (WGate n)) (hwf : wfWList gs)
    (hlp : lpWList gs) (out : WRef n) (hout : out.wf gs.length) (holp : out.lp) :
    (compileDag gs hwf out hout).IsLeafP := by
  have h1 : ∀ (m : Nat) (r : WRef n) (hr : r.wf m), r.lp → (r.toDagRef hr).isLeafP := by
    intro m r hr h; rcases r with ⟨_ | _, _⟩ <;> exact h
  exact ⟨fun i => ⟨h1 _ _ _ (hlp i.val i.isLt).1, h1 _ _ _ (hlp i.val i.isLt).2⟩, h1 _ _ _ holp⟩

/-- Functional semantics of a `WList` prefix, extended monotonically on append. -/
private theorem evalWList_append_left {k n : Nat} (x : Fin n → Mk k) (gs hs : List (WGate n))
    (i : Nat) (hi : i < gs.length) : evalWList x (gs ++ hs) i = evalWList x gs i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
      conv => lhs; unfold evalWList
      conv => rhs; unfold evalWList
      have hi' : i < (gs ++ hs).length := by simp; omega
      simp only [hi, hi', dite_true, List.getElem_append_left hi]
      have href : ∀ (r : WRef n),
          (match r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr j, f) => if hj : j < i then Mk.invPBool f (evalWList x (gs ++ hs) j) else .bot) =
          (match r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr j, f) => if hj : j < i then Mk.invPBool f (evalWList x gs j) else .bot) := by
        intro r; rcases r with ⟨_ | j, f⟩
        · rfl
        · by_cases hj : j < i
          · simp only [hj, dite_true, ih j hj (Nat.lt_trans hj hi)]
          · simp [hj]
      rw [href, href]

private theorem evalWList_snoc_last {k n : Nat} (x : Fin n → Mk k) (gs : List (WGate n)) (gt : WGate n)
    (hl : gt.l.wf gs.length) (hr : gt.r.wf gs.length) :
    evalWList x (gs ++ [gt]) gs.length =
      if gt.isJoin then Mk.join (evalWRef x gs gt.l) (evalWRef x gs gt.r)
      else Mk.meet (evalWRef x gs gt.l) (evalWRef x gs gt.r) := by
  conv => lhs; unfold evalWList
  have hlt : gs.length < (gs ++ [gt]).length := by simp
  simp only [hlt, dite_true, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  have href : ∀ (r : WRef n), r.wf gs.length →
      (match r with | (.inl v, f) => Mk.invPBool f (x v) | (.inr j, f) => if hj : j < gs.length then Mk.invPBool f (evalWList x (gs ++ [gt]) j) else .bot) =
      evalWRef x gs r := by
    intro r hw; rcases r with ⟨_ | j, f⟩
    · rfl
    · have hj : j < gs.length := hw
      simp only [hj, dite_true, evalWList_append_left x gs [gt] j hj, evalWRef]
  rw [href gt.l hl, href gt.r hr]

private theorem wfWList_snoc {n : Nat} {gs : List (WGate n)} {gt : WGate n}
    (hwf : wfWList gs) (hl : gt.l.wf gs.length) (hr : gt.r.wf gs.length) :
    wfWList (gs ++ [gt]) := by
  intro i hi
  by_cases hlt : i < gs.length
  · simp only [List.getElem_append_left hlt]; exact hwf i hlt
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

private theorem lpWList_snoc {n : Nat} {gs : List (WGate n)} {gt : WGate n}
    (hlp : lpWList gs) (hl : gt.l.lp) (hr : gt.r.lp) : lpWList (gs ++ [gt]) := by
  intro i hi
  by_cases hlt : i < gs.length
  · simp only [List.getElem_append_left hlt]; exact hlp i hlt
  · simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hr⟩

private theorem WRef.wf_mono {n m1 m2 : Nat} {r : WRef n} (h : m1 ≤ m2) (hr : r.wf m1) : r.wf m2 := by
  rcases r with ⟨_ | j, _⟩
  · trivial
  · exact Nat.lt_of_lt_of_le hr h

private theorem evalWRef_append_left {k n : Nat} (x : Fin n → Mk k) (gs hs : List (WGate n))
    {r : WRef n} (hr : r.wf gs.length) : evalWRef x (gs ++ hs) r = evalWRef x gs r := by
  rcases r with ⟨_ | j, f⟩
  · rfl
  · simp only [evalWRef, evalWList_append_left x gs hs j hr]

/-- Fold-meet of a nonempty list of `WRef n` using `tl.length` binary meet gates (all leaf-P). -/
private def pushMeetW {n : Nat} (gs : List (WGate n)) (hd : WRef n) :
    List (WRef n) → List (WGate n) × WRef n
  | [] => (gs, hd)
  | r :: rs =>
      let gs' := gs ++ [⟨false, hd, r⟩]
      pushMeetW gs' (.inr gs.length, false) rs

private theorem pushMeetW_spec {n : Nat} :
    (tl : List (WRef n)) → (gs : List (WGate n)) → (hd : WRef n) →
    wfWList gs → hd.wf gs.length → (∀ r ∈ tl, r.wf gs.length) →
    let res := pushMeetW gs hd tl
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = tl.length) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    (lpWList gs → hd.lp → (∀ r ∈ tl, r.lp) → lpWList res.1 ∧ res.2.lp) ∧
    ∀ (k : Nat) (x : Fin n → Mk k) (t0 : CloneTerm n) (ts : List (CloneTerm n)),
      evalWRef x gs hd = evalTerm x t0 →
      (tl.length = ts.length) →
      (∀ (i : Nat) (h1 : i < tl.length) (h2 : i < ts.length), evalWRef x gs (tl[i]'h1) = evalTerm x (ts[i]'h2)) →
      evalWRef x res.1 res.2 = evalTerm x (meetAll t0 ts)
  | [], gs, hd, hwf, hhd, _ =>
      ⟨⟨[], (List.append_nil gs).symm, rfl⟩, hwf, hhd, fun a b _ => ⟨a, b⟩, fun _ _ t0 ts he0 hlen _ => by
        cases ts with
        | nil => exact he0
        | cons _ _ => cases hlen⟩
  | r :: rs, gs, hd, hwf, hhd, htl => by
      have hr := htl r (List.Mem.head _)
      let gs' := gs ++ [⟨false, hd, r⟩]
      have hwf' : wfWList gs' := wfWList_snoc hwf hhd hr
      have hlen' : gs'.length = gs.length + 1 := List.length_append
      have hnew_wf : WRef.wf gs'.length ((.inr gs.length, false) : WRef n) := hlen'.symm ▸ Nat.lt_succ_self gs.length
      have hrs_wf : ∀ u ∈ rs, u.wf gs'.length := fun u hu => WRef.wf_mono (hlen'.symm ▸ Nat.le_succ gs.length) (htl u (List.Mem.tail _ hu))
      obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hlpr, hevr⟩ := pushMeetW_spec rs gs' (.inr gs.length, false) hwf' hnew_wf hrs_wf
      refine ⟨⟨⟨false, hd, r⟩ :: suf, by simp only [pushMeetW]; rw [hsuf, List.append_assoc]; rfl, by simp only [List.length_cons, hsufl]⟩,
              hwfr, houtw, ?_, ?_⟩
      · intro hlp hdlp htllp
        exact hlpr (lpWList_snoc hlp hdlp (htllp r (List.Mem.head _))) rfl (fun u hu => htllp u (List.Mem.tail _ hu))
      · intro k x t0 ts he0 hlen hget
        cases ts with
        | nil => cases hlen
        | cons t1 ts' =>
            have hnew_ev : evalWRef x gs' (.inr gs.length, false) = evalTerm x (.meet t0 t1) := by
              simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, evalTerm]
              rw [evalWList_snoc_last x gs ⟨false, hd, r⟩ hhd hr]; simp only [Bool.false_eq_true, ite_false]
              have h0 : evalWRef x gs r = evalTerm x t1 := hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              rw [he0, h0]
            have hget' : ∀ (i : Nat) (h1 : i < rs.length) (h2 : i < ts'.length),
                evalWRef x gs' (rs[i]'h1) = evalTerm x (ts'[i]'h2) := by
              intro i h1 h2
              rw [evalWRef_append_left x gs _ (htl _ (List.Mem.tail _ (List.getElem_mem h1)))]
              exact hget (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
            have hmain := hevr k x (.meet t0 t1) ts' hnew_ev (Nat.succ.inj hlen) hget'
            have hassoc : ∀ (a b : CloneTerm n) (l : List (CloneTerm n)),
                evalTerm x (meetAll (.meet a b) l) = evalTerm x (meetAll a (b :: l)) := by
              intro a b l; induction l generalizing a b with
              | nil => rfl
              | cons c cs _ =>
                  simp only [meetAll, evalTerm, Mk.meet_assoc]
            exact hmain.trans (hassoc t0 t1 ts')

/-- Append `b` consecutive gates mapping each `i : Fin m` to a `WRef`, using a list fold. -/
private def pushMapW {α : Type} {n : Nat} (gs : List (WGate n))
    (f : α → Nat → WGate n) : List α → List (WGate n) × List Nat
  | [] => (gs, [])
  | a :: as =>
      let idx := gs.length
      let res := pushMapW (gs ++ [f a idx]) f as
      (res.1, idx :: res.2)

/-- Helper: build `blockConj` (or its `P`-negation when `neg = true`) in `c_r - 1` meet gates. -/
private def blockLitRefs {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks) :
    WRef n × List (WRef n) :=
  match g.blockList r with
  | [] => ((.inl (g.repCoord r), xor neg (g.coordSign (g.repCoord r))), [])
  | j :: js => ((.inl j, xor neg (g.coordSign j)), js.map (fun v => (.inl v, xor neg (g.coordSign v))))

private theorem push_blockConj_spec {k n : Nat} (g : Cell k n) (neg : Bool) (r : Fin g.blocks)
    (gs : List (WGate n)) (hwf : wfWList gs) :
    let lr := blockLitRefs g neg r
    let res := pushMeetW gs lr.1 lr.2
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = g.blockSize r - 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    (lpWList gs → lpWList res.1 ∧ res.2.lp) ∧
    ∀ x : Word k n, evalWRef (embed x) res.1 res.2 =
      Mk.invPBool neg (evalTerm (embed x) (blockConj g r)) := by
  have hne := g.blockList_ne_nil r
  dsimp only [blockLitRefs]
  unfold blockConj Cell.blockSize
  cases hb : g.blockList r with
  | nil => exact absurd hb hne
  | cons j js =>
      obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hlpr, hevr⟩ :=
        pushMeetW_spec (js.map (fun v => (.inl v, xor neg (g.coordSign v)))) gs
          (.inl j, xor neg (g.coordSign j)) hwf trivial
          (fun r' hr' => by rcases List.mem_map.mp hr' with ⟨_, _, rfl⟩; trivial)
      refine ⟨⟨suf, hsuf, by simp [hsufl]⟩, hwfr, houtw,
        fun hlp => hlpr hlp trivial (fun r' hr' => by rcases List.mem_map.mp hr' with ⟨_, _, rfl⟩; trivial),
        fun x => ?_⟩
      let litN (v : Fin n) : CloneTerm n := litTerm v (xor neg (g.coordSign v))
      have he0 : evalWRef (embed x) gs (.inl j, xor neg (g.coordSign j)) = evalTerm (embed x) (litN j) := by
        simp [evalWRef, litN, evalTerm_litTerm]
      have hget : ∀ (i : Nat) (h1 : i < (js.map (fun v => (.inl v, xor neg (g.coordSign v)))).length)
          (h2 : i < (js.map litN).length),
          evalWRef (embed x) gs ((js.map _)[i]'h1) = evalTerm (embed x) ((js.map litN)[i]'h2) := by
        intro i h1 h2; simp [evalWRef, litN, evalTerm_litTerm]
      have hm := hevr k (embed x) (litN j) (js.map litN) he0 (by simp) hget
      have hinv_meet : ∀ (a : Fin n) (l : List (Fin n)),
          evalTerm (embed x) (meetAll (litN a) (l.map litN)) =
          Mk.invPBool neg (evalTerm (embed x) (meetAll (normLit g a) (l.map (normLit g)))) := by
        intro a l; induction l generalizing a with
        | nil => simp [meetAll, litN, normLit, evalTerm_litTerm, Mk.invPBool_invPBool]
        | cons u us ih =>
            simp only [List.map_cons, meetAll, evalTerm, ih u, Mk.invPBool_meet, litN, normLit, evalTerm_litTerm, Mk.invPBool_invPBool]
      exact hm.trans (hinv_meet j js)

/-- Helper: build `neutGuard v0 vs` in `vs.length + 1 = h` meet gates (all leaf-P). -/
private def pushNeutGuard {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n)) :
    List (WGate n) × WRef n :=
  pushMeetW gs (.inl v0, true) ((.inl v0, false) :: vs.map (fun v => (.inl v, false)))

private theorem pushNeutGuard_spec {n : Nat} (gs : List (WGate n)) (v0 : Fin n) (vs : List (Fin n))
    (hwf : wfWList gs) :
    let res := pushNeutGuard gs v0 vs
    (∃ suf, res.1 = gs ++ suf ∧ suf.length = vs.length + 1) ∧
    wfWList res.1 ∧ res.2.wf res.1.length ∧
    (lpWList gs → lpWList res.1 ∧ res.2.lp) ∧
    ∀ (k : Nat) (x : Word k n), evalWRef (embed x) res.1 res.2 = evalTerm (embed x) (neutGuard v0 vs) := by
  obtain ⟨⟨suf, hsuf, hsufl⟩, hwfr, houtw, hlpr, hevr⟩ :=
    pushMeetW_spec ((.inl v0, false) :: vs.map (fun v => (.inl v, false))) gs (.inl v0, true) hwf trivial
      (fun r hr => by cases hr with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial)
  refine ⟨⟨suf, hsuf, by simp [hsufl]⟩, hwfr, houtw,
    fun hlp => hlpr hlp trivial (fun r hr => by cases hr with | head => trivial | tail _ hm => rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial),
    fun k x => ?_⟩
  have hm := hevr k (embed x) (.invP (.var v0)) (.var v0 :: vs.map .var) rfl (by simp)
    (fun i h1 h2 => by
      cases i with
      | zero => rfl
      | succ i => simp [evalWRef, evalTerm, Mk.invPBool])
  simpa [pushNeutGuard, meetAll, neutGuard, evalTerm, Mk.meet_comm] using hm

/-- **Theorem T6(2c)**: Explicit DAG upper bounds for `b = 1` (general and `leaf-P`). -/
theorem theorem_T6_dag_upper_b1 {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (g.hLen = 0 →
      (∃ d : Dag n, IsExactGuardDag g d ∧ d.size = n) ∧
      (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = 2 * n - 1)) ∧
    (1 ≤ g.hLen → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 →
      (∃ d : Dag n, IsExactGuardDag g d ∧ d.size = n + 1) ∧
      (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = n + 2)) ∧
    (1 ≤ g.hLen →
      (∃ d : Dag n, IsExactGuardDag g d ∧ d.size = n + 3) ∧
      (∃ d : Dag n, IsExactGuardDag g d ∧ d.IsLeafP ∧ d.size = n + g.blockSize ⟨0, g.hblocks_pos⟩ + 3)) := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm := g.b1_mLen_eq_blockSize hb
  have hmn := g.hLen_add_mLen
  have hcp := g.blockSize_pos r0
  have hwf0 : wfWList ([] : List (WGate n)) := fun _ h => absurd h (Nat.not_lt_zero _)
  have hlp0 : lpWList ([] : List (WGate n)) := fun _ h => absurd h (Nat.not_lt_zero _)
  let flipRef : WRef n → WRef n := fun r => (r.1, !r.2)
  have hflip_wf : ∀ (m : Nat) (r : WRef n), r.wf m → (flipRef r).wf m := fun _ r hr => by rcases r with ⟨_ | _, _⟩ <;> exact hr
  have hflip_ev : ∀ (x : Fin n → Mk k) (gs : List (WGate n)) (r : WRef n),
      evalWRef x gs (flipRef r) = Mk.invP (evalWRef x gs r) := fun x gs r => by
    rcases r with ⟨_ | _, f⟩ <;> cases f <;> simp [flipRef, evalWRef, Mk.invPBool, Mk.invP_invP]
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hz1w, hlp1, hz1e⟩ := push_blockConj_spec g false r0 [] hwf0
    constructor
    · let gs := (pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).1
      let zr := (pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).2
      let gs' := gs ++ [⟨true, zr, flipRef zr⟩]
      have hwf' : wfWList gs' := wfWList_snoc hwf1 hz1w (hflip_wf _ _ hz1w)
      refine ⟨compileDag gs' hwf' (.inr gs.length, false) (by simp [WRef.wf, gs']), fun x => ?_,
        by simp only [compileDag, gs', gs, hs1, hs1l, List.length_append, List.length_cons, List.length_nil]; dsimp only [r0] at *; omega⟩
      refine (eval_compileDag (embed x) gs' hwf' (.inr gs.length, false) (by simp [WRef.wf, gs'])).trans ?_
      rw [← (t1GuardEven_spec g hb hh).1 x]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      have hz1' : evalWRef (embed x) gs zr = evalTerm (embed x) (blockConj g r0) := hz1e x
      rw [evalWList_snoc_last _ _ _ hz1w (hflip_wf _ _ hz1w)]; simp [hflip_ev, hz1', t1GuardEven, nuTerm, evalTerm, r0]
    · let gs1 := (pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).1
      let z1 := (pushMeetW [] (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).2
      obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hz2w, hlp2, hz2e⟩ := push_blockConj_spec g true r0 gs1 hwf1
      let gs2 := (pushMeetW gs1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2).1
      let z2 := (pushMeetW gs1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2).2
      have hz1w2 := WRef.wf_mono (by simp [gs2, hs2] : gs1.length ≤ gs2.length) hz1w
      let gs3 := gs2 ++ [⟨true, z1, z2⟩]
      have hwf3 : wfWList gs3 := wfWList_snoc hwf2 hz1w2 hz2w
      have ⟨hl1, hz1l⟩ := hlp1 hlp0; have ⟨hl2, hz2l⟩ := hlp2 hl1
      refine ⟨compileDag gs3 hwf3 (.inr gs2.length, false) (by simp [WRef.wf, gs3]), fun x => ?_,
        compileDag_isLeafP _ _ (lpWList_snoc hl2 hz1l hz2l) _ _ rfl, by
          have hl1' : gs1.length = g.blockSize r0 - 1 := by dsimp only [gs1]; rw [hs1]; simp [hs1l]
          have hl2' : gs2.length = gs1.length + (g.blockSize r0 - 1) := by dsimp only [gs2]; rw [hs2, List.length_append, hs2l]
          dsimp only [compileDag, gs3]; simp only [List.length_append, List.length_cons, List.length_nil]
          dsimp only [r0] at hl1' hl2' hcp; omega⟩
      refine (eval_compileDag (embed x) gs3 hwf3 (.inr gs2.length, false) (by simp [WRef.wf, gs3])).trans ?_
      rw [← (t1GuardEven_spec g hb hh).1 x]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [evalWList_snoc_last _ _ _ hz1w2 hz2w]; simp only [ite_true]
      have hez2 : evalWRef (embed x) gs2 z2 = Mk.invPBool true (evalTerm (embed x) (blockConj g r0)) := hz2e x
      have hez1 : evalWRef (embed x) gs2 z1 = Mk.invPBool false (evalTerm (embed x) (blockConj g r0)) := by
        rw [show gs2 = gs1 ++ s2 from hs2, evalWRef_append_left _ gs1 s2 hz1w]; exact hz1e x
      rw [hez1, hez2]; rfl
  · intro hh hc
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        obtain ⟨⟨se, hse, hsel⟩, hwfe, hew, hlpe, hee⟩ := pushNeutGuard_spec ([] : List (WGate n)) v0 vs hwf0
        let gse := (pushNeutGuard [] v0 vs).1; let er := (pushNeutGuard [] v0 vs).2
        let yr : WRef n := (.inl (g.repCoord r0), false)
        have hyr : yr.wf gse.length := trivial
        let gs1 := gse ++ [⟨true, er, yr⟩]
        have hwf1 : wfWList gs1 := wfWList_snoc hwfe hew hyr
        have hlen1 : gs1.length = gse.length + 1 := by simp [gs1]
        have hg1w : WRef.wf gs1.length ((.inr gse.length, false) : WRef n) := by simp [WRef.wf, hlen1]
        have hg1wt : WRef.wf gs1.length ((.inr gse.length, true) : WRef n) := by simp [WRef.wf, hlen1]
        have he_invP : ∀ x : Word k n, Mk.invP (evalTerm (embed x) (neutGuard v0 vs)) = evalTerm (embed x) (neutGuard v0 vs) := by
          intro x; rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with ha | ⟨v, hv, hxv⟩
          · rw [(eval_neutGuard x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (ha w hw))]; rfl
          · rw [(eval_neutGuard x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
        constructor
        · let gs2 := gs1 ++ [⟨false, (.inr gse.length, false), (.inr gse.length, true)⟩]
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 hg1w hg1wt
          refine ⟨compileDag gs2 hwf2 (.inr gs1.length, false) (by simp [WRef.wf, gs2]), fun x => ?_,
            by simp [compileDag, gs2, gs1, gse, hse, hsel]; omega⟩
          refine (eval_compileDag (embed x) gs2 hwf2 (.inr gs1.length, false) (by simp [WRef.wf, gs2])).trans ?_
          rw [← (t1GuardMixedSingle_spec g hb hh hc).1 x]
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last _ _ _ hg1w hg1wt]; simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true]
          have hee' : evalWRef (embed x) gse er = evalTerm (embed x) (neutGuard v0 vs) := hee k x
          rw [evalWList_snoc_last _ _ _ hew hyr]; simp only [ite_true, Mk.invP_join, hee', he_invP x]
          simp [t1GuardMixedSingle, hnl, yr, repLit, r0, evalWRef, evalTerm, Mk.invPBool]
        · have hew1 := WRef.wf_mono (by omega : gse.length ≤ gs1.length) hew
          let yrn : WRef n := (.inl (g.repCoord r0), true)
          let gs2 := gs1 ++ [⟨true, er, yrn⟩]
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 hew1 trivial
          have hlen2 : gs2.length = gs1.length + 1 := by simp [gs2]
          let gs3 := gs2 ++ [⟨false, (.inr gse.length, false), (.inr gs1.length, false)⟩]
          have hg1w2 : WRef.wf gs2.length ((.inr gse.length, false) : WRef n) := by simp [WRef.wf, hlen2, hlen1]; omega
          have hg2w2 : WRef.wf gs2.length ((.inr gs1.length, false) : WRef n) := by simp [WRef.wf, hlen2]
          have hwf3 : wfWList gs3 := wfWList_snoc hwf2 hg1w2 hg2w2
          have ⟨hle, herl⟩ := hlpe hlp0
          have hlp3 : lpWList gs3 := lpWList_snoc (lpWList_snoc (lpWList_snoc hle herl trivial) herl trivial) rfl rfl
          refine ⟨compileDag gs3 hwf3 (.inr gs2.length, false) (by simp [WRef.wf, gs3]), fun x => ?_,
            compileDag_isLeafP _ _ hlp3 _ _ rfl, by simp [compileDag, gs3, gs2, gs1, gse, hse, hsel]; omega⟩
          refine (eval_compileDag (embed x) gs3 hwf3 (.inr gs2.length, false) (by simp [WRef.wf, gs3])).trans ?_
          rw [← (t1GuardMixedSingle_spec g hb hh hc).1 x]
          have hee' : evalWRef (embed x) gse er = evalTerm (embed x) (neutGuard v0 vs) := hee k x
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last _ _ _ hg1w2 hg2w2]; simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
          rw [evalWList_append_left _ gs1 _ _ (by omega : gse.length < gs1.length),
              evalWList_snoc_last _ gse _ hew hyr, evalWList_snoc_last _ gs1 ⟨true, er, yrn⟩ hew1 trivial]
          simp only [ite_true]
          rw [evalWRef_append_left _ gse [⟨true, er, yr⟩] hew, hee']
          simp [t1GuardMixedSingle, hnl, yr, yrn, repLit, r0, evalWRef, evalTerm, Mk.invPBool]
  · intro hh
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        have he_invP : ∀ x : Word k n, Mk.invP (evalTerm (embed x) (neutGuard v0 vs)) = evalTerm (embed x) (neutGuard v0 vs) := by
          intro x; rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with ha | ⟨v, hv, hxv⟩
          · rw [(eval_neutGuard x v0 vs).1 (fun w hw => Option.isNone_iff_eq_none.mp (ha w hw))]; rfl
          · rw [(eval_neutGuard x v0 vs).2 ⟨v, hv, fun h => by simp [h] at hxv⟩]; rfl
        obtain ⟨⟨se, hse, hsel⟩, hwfe, hew, hlpe, hee⟩ := pushNeutGuard_spec ([] : List (WGate n)) v0 vs hwf0
        let gse := (pushNeutGuard [] v0 vs).1; let er := (pushNeutGuard [] v0 vs).2
        obtain ⟨⟨sz1, hsz1, hsz1l⟩, hwfz1, hz1w, hlpz1, hz1e⟩ := push_blockConj_spec g false r0 gse hwfe
        let gsz1 := (pushMeetW gse (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).1
        let z1 := (pushMeetW gse (blockLitRefs g false r0).1 (blockLitRefs g false r0).2).2
        have hewz1 := WRef.wf_mono (by simp [gsz1, hsz1] : gse.length ≤ gsz1.length) hew
        constructor
        · let gs1 := gsz1 ++ [⟨true, z1, flipRef z1⟩]
          let gs2 := gs1 ++ [⟨true, er, (.inl (g.repCoord r0), false)⟩]
          let gs3 := gs2 ++ [⟨false, (.inr gs1.length, false), (.inr gs1.length, true)⟩]
          let gs4 := gs3 ++ [⟨false, (.inr gsz1.length, false), (.inr gs2.length, false)⟩]
          have hwf1 : wfWList gs1 := wfWList_snoc hwfz1 hz1w (hflip_wf _ _ hz1w)
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 (WRef.wf_mono (by simp [gs1]) hewz1) trivial
          have hwf3 : wfWList gs3 := wfWList_snoc hwf2 (by simp [WRef.wf, gs2]) (by simp [WRef.wf, gs2])
          have hwf4 : wfWList gs4 := wfWList_snoc hwf3 (by simp [WRef.wf, gs3, gs2, gs1]) (by simp [WRef.wf, gs3])
          refine ⟨compileDag gs4 hwf4 (.inr gs3.length, false) (by simp [WRef.wf, gs4]), fun x => ?_, by
            have hle_gse : gse.length = vs.length + 1 := by dsimp only [gse]; rw [hse]; simp [hsel]
            have hle_gsz1 : gsz1.length = gse.length + (g.blockSize r0 - 1) := by dsimp only [gsz1]; rw [hsz1, List.length_append, hsz1l]
            dsimp only [compileDag, gs4, gs3, gs2, gs1]; simp only [List.length_append, List.length_cons, List.length_nil]
            dsimp only [r0] at hle_gsz1 hcp; omega⟩
          refine (eval_compileDag (embed x) gs4 hwf4 (.inr gs3.length, false) (by simp [WRef.wf, gs4])).trans ?_
          rw [← (t1GuardMixedMulti_spec g hb hh).1 x]
          have hz1' : evalWRef (embed x) gsz1 z1 = evalTerm (embed x) (blockConj g r0) := hz1e x
          have hee' : evalWRef (embed x) gse er = evalTerm (embed x) (neutGuard v0 vs) := hee k x
          have e1 : evalWList (embed x) gs1 gsz1.length = Mk.join (evalTerm (embed x) (blockConj g r0)) (Mk.invP (evalTerm (embed x) (blockConj g r0))) := by
            rw [evalWList_snoc_last _ gsz1 ⟨true, z1, flipRef z1⟩ hz1w (hflip_wf _ _ hz1w)]; simp [hflip_ev, hz1']
          have e2 : evalWList (embed x) gs2 gs1.length = Mk.join (evalTerm (embed x) (neutGuard v0 vs)) (embed x (g.repCoord r0)) := by
            rw [evalWList_snoc_last _ gs1 ⟨true, er, (.inl (g.repCoord r0), false)⟩ (WRef.wf_mono (by simp [gs1]) hewz1) trivial]
            simp only [ite_true]
            rw [show evalWRef (embed x) gs1 er = evalTerm (embed x) (neutGuard v0 vs) by
                  dsimp only [gs1]; rw [evalWRef_append_left _ gsz1 _ hewz1, show gsz1 = gse ++ sz1 from hsz1, evalWRef_append_left _ gse _ hew, hee']]
            rfl
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last _ gs3 _ (by simp [WRef.wf, gs3, gs2, gs1]) (by simp [WRef.wf, gs3])]
          simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
          rw [evalWList_append_left _ gs2 _ gsz1.length (by simp [gs2, gs1]),
              evalWList_append_left _ gs1 _ gsz1.length (by simp [gs1]), e1,
              evalWList_snoc_last _ gs2 _ (by simp [WRef.wf, gs2]) (by simp [WRef.wf, gs2])]
          simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true, e2, Mk.invP_join, he_invP x]
          simp [t1GuardMixedMulti, hnl, nuTerm, repLit, r0, evalTerm, he_invP x]
        · obtain ⟨⟨sz2, hsz2, hsz2l⟩, hwfz2, hz2w, hlpz2, hz2e⟩ := push_blockConj_spec g true r0 gsz1 hwfz1
          let gsz2 := (pushMeetW gsz1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2).1
          let z2 := (pushMeetW gsz1 (blockLitRefs g true r0).1 (blockLitRefs g true r0).2).2
          have hz1w2 := WRef.wf_mono (by simp [gsz2, hsz2] : gsz1.length ≤ gsz2.length) hz1w
          have hewz2 := WRef.wf_mono (by simp [gsz2, hsz2] : gsz1.length ≤ gsz2.length) hewz1
          let gs1 := gsz2 ++ [⟨true, z1, z2⟩]
          let gs2 := gs1 ++ [⟨true, er, (.inl (g.repCoord r0), false)⟩]
          let gs3 := gs2 ++ [⟨true, er, (.inl (g.repCoord r0), true)⟩]
          let gs4 := gs3 ++ [⟨false, (.inr gs1.length, false), (.inr gs2.length, false)⟩]
          let gs5 := gs4 ++ [⟨false, (.inr gsz2.length, false), (.inr gs3.length, false)⟩]
          have hwf1 : wfWList gs1 := wfWList_snoc hwfz2 hz1w2 hz2w
          have hwf2 : wfWList gs2 := wfWList_snoc hwf1 (WRef.wf_mono (by simp [gs1]) hewz2) trivial
          have hwf3 : wfWList gs3 := wfWList_snoc hwf2 (WRef.wf_mono (by simp [gs2, gs1]) hewz2) trivial
          have hwf4 : wfWList gs4 := wfWList_snoc hwf3 (by simp [WRef.wf, gs3, gs2]) (by simp [WRef.wf, gs3])
          have hwf5 : wfWList gs5 := wfWList_snoc hwf4 (by simp [WRef.wf, gs4, gs3, gs2, gs1]) (by simp [WRef.wf, gs4])
          have ⟨hle, herl⟩ := hlpe hlp0
          have ⟨hlz1, hz1l⟩ := hlpz1 hle
          have ⟨hlz2, hz2l⟩ := hlpz2 hlz1
          have hlp5 : lpWList gs5 := lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc hlz2 hz1l hz2l) herl trivial) herl trivial) rfl rfl) rfl rfl
          refine ⟨compileDag gs5 hwf5 (.inr gs4.length, false) (by simp [WRef.wf, gs5]), fun x => ?_,
            compileDag_isLeafP _ _ hlp5 _ _ rfl, by
              have hle_gse : gse.length = vs.length + 1 := by dsimp only [gse]; rw [hse]; simp [hsel]
              have hle_gsz1 : gsz1.length = gse.length + (g.blockSize r0 - 1) := by dsimp only [gsz1]; rw [hsz1, List.length_append, hsz1l]
              have hle_gsz2 : gsz2.length = gsz1.length + (g.blockSize r0 - 1) := by dsimp only [gsz2]; rw [hsz2, List.length_append, hsz2l]
              dsimp only [compileDag, gs5, gs4, gs3, gs2, gs1]; simp only [List.length_append, List.length_cons, List.length_nil]
              dsimp only [r0] at hle_gsz1 hle_gsz2 hcp; omega⟩
          refine (eval_compileDag (embed x) gs5 hwf5 (.inr gs4.length, false) (by simp [WRef.wf, gs5])).trans ?_
          rw [← (t1GuardMixedMulti_spec g hb hh).1 x]
          have hz1' : evalWRef (embed x) gsz1 z1 = evalTerm (embed x) (blockConj g r0) := hz1e x
          have hz2' : evalWRef (embed x) gsz2 z2 = Mk.invP (evalTerm (embed x) (blockConj g r0)) := hz2e x
          have hee' : evalWRef (embed x) gse er = evalTerm (embed x) (neutGuard v0 vs) := hee k x
          have e_er : evalWRef (embed x) gsz2 er = evalTerm (embed x) (neutGuard v0 vs) := by
            rw [show gsz2 = gsz1 ++ sz2 from hsz2, evalWRef_append_left _ gsz1 _ hewz1,
                show gsz1 = gse ++ sz1 from hsz1, evalWRef_append_left _ gse _ hew, hee']
          have e1 : evalWList (embed x) gs1 gsz2.length = Mk.join (evalTerm (embed x) (blockConj g r0)) (Mk.invP (evalTerm (embed x) (blockConj g r0))) := by
            rw [evalWList_snoc_last _ gsz2 ⟨true, z1, z2⟩ hz1w2 hz2w]
            simp only [ite_true, hz2']
            rw [show gsz2 = gsz1 ++ sz2 from hsz2, evalWRef_append_left _ gsz1 _ hz1w, hz1']
          have e2 : evalWList (embed x) gs2 gs1.length = Mk.join (evalTerm (embed x) (neutGuard v0 vs)) (embed x (g.repCoord r0)) := by
            rw [evalWList_snoc_last _ gs1 ⟨true, er, (.inl (g.repCoord r0), false)⟩ (WRef.wf_mono (by simp [gs1]) hewz2) trivial]
            simp only [ite_true]; dsimp only [gs1]; rw [evalWRef_append_left _ gsz2 _ hewz2, e_er]; rfl
          have e3 : evalWList (embed x) gs3 gs2.length = Mk.join (evalTerm (embed x) (neutGuard v0 vs)) (Mk.invP (embed x (g.repCoord r0))) := by
            rw [evalWList_snoc_last _ gs2 ⟨true, er, (.inl (g.repCoord r0), true)⟩ (WRef.wf_mono (by simp [gs2, gs1]) hewz2) trivial]
            simp only [ite_true]
            rw [show evalWRef (embed x) gs2 er = evalTerm (embed x) (neutGuard v0 vs) by
                  dsimp only [gs2]; rw [evalWRef_append_left _ gs1 _ (WRef.wf_mono (by simp [gs1]) hewz2)]
                  dsimp only [gs1]; rw [evalWRef_append_left _ gsz2 _ hewz2, e_er]]
            rfl
          simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
          rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs4, gs3, gs2, gs1]) (by simp [WRef.wf, gs4])]
          simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
          rw [evalWList_append_left _ gs3 _ gsz2.length (by simp [gs3, gs2, gs1]),
              evalWList_append_left _ gs2 _ gsz2.length (by simp [gs2, gs1]),
              evalWList_append_left _ gs1 _ gsz2.length (by simp [gs1]), e1,
              evalWList_snoc_last _ gs3 _ (by simp [WRef.wf, gs3, gs2]) (by simp [WRef.wf, gs3])]
          simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
          rw [evalWList_append_left _ gs2 _ gs1.length (by simp [gs2]), e2, e3]
          simp [t1GuardMixedMulti, hnl, nuTerm, repLit, r0, evalTerm]

/-- Generic fold-append helper for DAG construction: maps a list of items to `WRef`s, tracking total added gates and semantics. -/
private def pushEach {α : Type} {n : Nat}
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (gs : List (WGate n)) : List α → List (WGate n) × List (WRef n)
  | [] => (gs, [])
  | a :: as =>
      let r1 := step gs a
      let r2 := pushEach step r1.1 as
      (r2.1, r1.2 :: r2.2)

private theorem pushEach_spec {α : Type} {n : Nat}
    (step : List (WGate n) → α → List (WGate n) × WRef n)
    (cost : α → Nat)
    (hstep : ∀ gs a, wfWList gs →
      (∃ suf, (step gs a).1 = gs ++ suf ∧ suf.length = cost a) ∧
      wfWList (step gs a).1 ∧ (step gs a).2.wf (step gs a).1.length) :
    (l : List α) → (gs : List (WGate n)) → wfWList gs →
    (∃ suf, (pushEach step gs l).1 = gs ++ suf ∧ suf.length = sumNat cost l) ∧
    wfWList (pushEach step gs l).1 ∧
    (pushEach step gs l).2.length = l.length ∧
    (∀ r ∈ (pushEach step gs l).2, r.wf (pushEach step gs l).1.length) ∧
    (∀ (k : Nat) (x : Fin n → Mk k) (sem : α → Mk k),
      (∀ gs' a, wfWList gs' → evalWRef x (step gs' a).1 (step gs' a).2 = sem a) →
      ∀ (i : Nat) (h1 : i < (pushEach step gs l).2.length) (h2 : i < l.length),
        evalWRef x (pushEach step gs l).1 ((pushEach step gs l).2[i]'h1) = sem (l[i]'h2))
  | [], gs, hwf => ⟨⟨[], by simp [pushEach, sumNat]⟩, hwf, rfl, (fun _ h => by cases h), fun _ _ _ _ _ h1 _ => absurd h1 (Nat.not_lt_zero _)⟩
  | a :: as, gs, hwf => by
      obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hr1w⟩ := hstep gs a hwf
      obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hlen2, hr2w, hev2⟩ := pushEach_spec step cost hstep as (step gs a).1 hwf1
      refine ⟨⟨s1 ++ s2, by simp only [pushEach]; rw [hs2, hs1, List.append_assoc], by simp [sumNat, hs1l, hs2l]⟩,
              hwf2, by simp [pushEach, hlen2], ?_, ?_⟩
      · intro r hr; simp only [pushEach, List.mem_cons] at hr
        rcases hr with rfl | hm
        · exact WRef.wf_mono (by simp only [pushEach]; rw [hs2, List.length_append]; omega) hr1w
        · exact hr2w r hm
      · intro k x sem hsem i h1 h2
        cases i with
        | zero =>
            simp only [pushEach, List.getElem_cons_zero]
            rw [hs2, evalWRef_append_left x _ s2 hr1w, hsem gs a hwf]
        | succ i =>
            exact hev2 k x sem hsem i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- **Theorem T6(2d)**: Explicit DAG upper bounds for `b ≥ 2` (sharing `Z_i`, `E`, and `D_X` halves):
    `3b^2 + n - 1` (general `P`) and `4b^2 + n + m - 2b - 1` (`leaf-P`). -/
theorem theorem_T6_dag_upper_b_ge2 {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks)
    (leafPMode : Bool) :
    ∃ d : Dag n, IsExactGuardDag g d ∧
      (leafPMode = true → d.IsLeafP) ∧
      d.size = if leafPMode then 4 * g.blocks * g.blocks + n + g.mLen - 2 * g.blocks - 1
               else 3 * g.blocks * g.blocks + n - 1 := by
  have hwf0 : wfWList ([] : List (WGate n)) := fun _ h => absurd h (Nat.not_lt_zero _)
  -- Step 1: build `E` (if `h ≥ 1`) in `h` gates (0 gates if `h = 0`).
  -- Step 2: for each `i : Fin b`, emit `F_i` directly in `c_i - 1 + 1 + 2` gates (general) or `2(c_i - 1) + 1 + 2` (`leaf-P`).
  -- Step 3: for each `p = (i, j)` in `allPairs`, emit 2 joins + 3 meets (general, `5` gates total for `D_X`?)
  --   Wait: `u_i ∨ u_j` (1), `u_i ∨ Pu_j` (1), meet of `g1, Pg1` (1), meet of `g2, Pg2` (1), meet of both (1) = 5 gates!
  --   And outer meet of `b` `F_i`s and `C(b, 2)` `D_X`s takes `b + C(b, 2) - 1` gates!
  --   Check total general: `h + (m - b) + 3b + 5*C(b, 2) + (b + C(b, 2) - 1) = n + 3b + 6*C(b, 2) - 1 = 3b^2 + n - 1`!
  --   Check total leaf-P: add `(m - b)` for `PZ_i` and `2*C(b, 2)` for `Pu_i ∨ Pu_j, Pu_i ∨ u_j` = `4b^2 + n + m - 2b - 1`!
  --   (Even cleaner: `pushEach` builds each `F_i` and each `D_X(i, j)` into a single `WRef`!)
  let gsePair : List (WGate n) × Option (WRef n) :=
    match g.neutralList with
    | [] => ([], none)
    | v0 :: vs => let r := pushNeutGuard [] v0 vs; (r.1, some r.2)
  have hgse : wfWList gsePair.1 ∧ lpWList gsePair.1 ∧ gsePair.1.length = g.hLen ∧
      (∀ er, gsePair.2 = some er → er.wf gsePair.1.length ∧ er.lp) ∧
      (∀ (x : Word k n) (v0 : Fin n) (vs : List (Fin n)), g.neutralList = v0 :: vs →
        ∃ er, gsePair.2 = some er ∧ evalWRef (embed x) gsePair.1 er = evalTerm (embed x) (neutGuard v0 vs)) ∧
      (g.neutralList = [] → gsePair.2 = none) := by
    dsimp only [gsePair]
    cases hnl : g.neutralList with
    | nil => exact ⟨hwf0, fun _ h => absurd h (Nat.not_lt_zero _), by unfold Cell.hLen; rw [hnl]; rfl,
        (fun _ h => by cases h), (fun _ _ _ h => by cases h), fun _ => rfl⟩
    | cons v0 vs =>
        obtain ⟨⟨s, hs, hsl⟩, hwf, hew, hlp, hev⟩ := pushNeutGuard_spec ([] : List (WGate n)) v0 vs hwf0
        have ⟨hl1, hl2⟩ := hlp (fun _ h => absurd h (Nat.not_lt_zero _))
        exact ⟨hwf, hl1, by unfold Cell.hLen; rw [hnl, hs]; simp [hsl],
          fun er h => by injection h with h'; subst h'; exact ⟨hew, hl2⟩,
          fun x v0' vs' h => by injection h with e1 e2; subst e1; subst e2; exact ⟨_, rfl, hev k x⟩,
          fun h => by cases h⟩
  let erOpt := gsePair.2
  let stepF (gs : List (WGate n)) (i : Fin g.blocks) : List (WGate n) × WRef n :=
    let r1 := pushMeetW gs (blockLitRefs g false i).1 (blockLitRefs g false i).2
    let gs1 := r1.1; let z1 := r1.2
    let r2 : List (WGate n) × WRef n :=
      if leafPMode then pushMeetW gs1 (blockLitRefs g true i).1 (blockLitRefs g true i).2
      else (gs1, (z1.1, !z1.2))
    let gs2 := r2.1; let z2 := r2.2
    let nxt := g.repCoord (cycShift g.hblocks_pos i 1)
    let qGate : WGate n :=
      match erOpt with
      | some er => if i.val < 2 then ⟨true, er, (.inl nxt, false)⟩ else ⟨true, (.inl nxt, false), (.inl nxt, true)⟩
      | none => ⟨true, (.inl nxt, false), (.inl nxt, true)⟩
    let gs3 := gs2 ++ [qGate]
    let gs4 := gs3 ++ [⟨false, z2, (.inr gs2.length, false)⟩]
    let gs5 := gs4 ++ [⟨true, z1, (.inr gs3.length, false)⟩]
    (gs5, (.inr gs4.length, false))
  let stepDX (gs : List (WGate n)) (p : Fin g.blocks × Fin g.blocks) : List (WGate n) × WRef n :=
    let u1 : WRef n := (.inl (g.repCoord p.1), false)
    let u2 : WRef n := (.inl (g.repCoord p.2), false)
    let u1n : WRef n := (.inl (g.repCoord p.1), true)
    let u2n : WRef n := (.inl (g.repCoord p.2), true)
    if leafPMode then
      let gs1 := gs ++ [⟨true, u1, u2⟩]
      let gs2 := gs1 ++ [⟨true, u1, u2n⟩]
      let gs3 := gs2 ++ [⟨true, u1n, u2⟩]
      let gs4 := gs3 ++ [⟨true, u1n, u2n⟩]
      let gs5 := gs4 ++ [⟨false, (.inr gs.length, false), (.inr gs1.length, false)⟩]
      let gs6 := gs5 ++ [⟨false, (.inr gs2.length, false), (.inr gs3.length, false)⟩]
      let gs7 := gs6 ++ [⟨false, (.inr gs4.length, false), (.inr gs5.length, false)⟩]
      (gs7, (.inr gs6.length, false))
    else
      let gs1 := gs ++ [⟨true, u1, u2⟩]
      let gs2 := gs1 ++ [⟨true, u1, u2n⟩]
      let gs3 := gs2 ++ [⟨false, (.inr gs.length, false), (.inr gs1.length, false)⟩]
      let gs4 := gs3 ++ [⟨false, (.inr gs1.length, true), (.inr gs.length, true)⟩]
      let gs5 := gs4 ++ [⟨false, (.inr gs2.length, false), (.inr gs3.length, false)⟩]
      (gs5, (.inr gs4.length, false))
  have hinv_wf : ∀ (m : Nat) (r : WRef n), r.wf m → WRef.wf m (r.1, !r.2) := fun _ r hr => by rcases r with ⟨_ | _, _⟩ <;> exact hr
  have hinv_ev : ∀ (x : Fin n → Mk k) (gs : List (WGate n)) (r : WRef n),
      evalWRef x gs (r.1, !r.2) = Mk.invP (evalWRef x gs r) := fun x gs r => by
    rcases r with ⟨_ | _, f⟩ <;> cases f <;> simp [evalWRef, Mk.invPBool, Mk.invP_invP]
  have hpushF : ∀ (l : List (Fin g.blocks)) (gs : List (WGate n)),
      wfWList gs → gsePair.1.length ≤ gs.length →
      (∀ i < gsePair.1.length, ∀ x : Fin n → Mk k, evalWList x gs i = evalWList x gsePair.1 i) →
      let res := pushEach stepF gs l
      (∃ suf, res.1 = gs ++ suf ∧ suf.length = sumNat (fun i => (if leafPMode then 2 else 1) * (g.blockSize i - 1) + 3) l) ∧
      wfWList res.1 ∧ res.2.length = l.length ∧
      (∀ r ∈ res.2, r.wf res.1.length) ∧
      (leafPMode = true → lpWList gs → lpWList res.1 ∧ ∀ r ∈ res.2, r.lp) ∧
      ∀ (x : Word k n) (idx : Nat) (h1 : idx < res.2.length) (h2 : idx < l.length),
        evalWRef (embed x) res.1 (res.2[idx]'h1) = evalTerm (embed x) (gammaStarF g (l[idx]'h2)) := by
    intro l; induction l with
    | nil => intro gs hwf _ _; exact ⟨⟨[], by simp [pushEach, sumNat]⟩, hwf, rfl, (fun _ h => by cases h), fun _ h => ⟨h, (fun _ hm => by cases hm)⟩, fun _ _ h1 _ => absurd h1 (Nat.not_lt_zero _)⟩
    | cons i is ih =>
        intro gs hwf hge hpres
        obtain ⟨⟨s1, hs1, hs1l⟩, hwf1, hz1w, hlp1, hz1e⟩ := push_blockConj_spec g false i gs hwf
        let gs1 := (pushMeetW gs (blockLitRefs g false i).1 (blockLitRefs g false i).2).1
        let z1 := (pushMeetW gs (blockLitRefs g false i).1 (blockLitRefs g false i).2).2
        have hlen1 : gs1.length = gs.length + (g.blockSize i - 1) := by simp [gs1, hs1, hs1l]
        have hr2 : ∃ s2, (stepF gs i).1 = gs ++ s1 ++ s2 ∧ s2.length = (if leafPMode then g.blockSize i - 1 else 0) + 3 ∧
            wfWList (stepF gs i).1 ∧ (stepF gs i).2.wf (stepF gs i).1.length ∧
            (leafPMode = true → lpWList gs → lpWList (stepF gs i).1 ∧ (stepF gs i).2.lp) ∧
            ∀ x : Word k n, evalWRef (embed x) (stepF gs i).1 (stepF gs i).2 = evalTerm (embed x) (gammaStarF g i) := by
          obtain ⟨⟨s2, hs2, hs2l⟩, hwf2, hz2w, hlp2, hz2e⟩ := push_blockConj_spec g true i gs1 hwf1
          let gs2' := if leafPMode then (pushMeetW gs1 (blockLitRefs g true i).1 (blockLitRefs g true i).2).1 else gs1
          let z2' := if leafPMode then (pushMeetW gs1 (blockLitRefs g true i).1 (blockLitRefs g true i).2).2 else (z1.1, !z1.2)
          have hs2_all : (∃ sa, gs2' = gs1 ++ sa ∧ sa.length = if leafPMode then g.blockSize i - 1 else 0) ∧
              wfWList gs2' ∧ z2'.wf gs2'.length ∧ z1.wf gs2'.length ∧
              (leafPMode = true → lpWList gs1 → z1.lp → lpWList gs2' ∧ z2'.lp) ∧
              ∀ x : Word k n, evalWRef (embed x) gs2' z1 = evalTerm (embed x) (blockConj g i) ∧
                evalWRef (embed x) gs2' z2' = Mk.invP (evalTerm (embed x) (blockConj g i)) := by
            cases hm : leafPMode
            · refine ⟨⟨[], by simp [gs2', hm]⟩, by simpa [gs2', hm] using hwf1,
                by simpa [gs2', z2', hm] using hinv_wf _ _ hz1w, by simpa [gs2', hm] using hz1w,
                (fun hc => by cases hc), fun x => ?_⟩
              simp only [gs2', z2', hm, Bool.false_eq_true, ite_false]
              exact ⟨by simpa [Mk.invPBool] using hz1e x, by rw [hinv_ev]; simpa [Mk.invPBool] using congrArg Mk.invP (hz1e x)⟩
            · refine ⟨⟨s2, by simpa [gs2', hm] using hs2, by simpa [hm] using hs2l⟩,
                by simpa [gs2', hm] using hwf2, by simpa [gs2', z2', hm] using hz2w,
                WRef.wf_mono (by simp only [gs2', hm, ite_true]; rw [hs2, List.length_append]; exact Nat.le_add_right _ _) hz1w, fun _ hl1 _ => by simpa [gs2', z2', hm] using hlp2 hl1,
                fun x => ?_⟩
              simp only [gs2', z2', hm, ite_true]
              exact ⟨by rw [hs2, evalWRef_append_left _ gs1 s2 hz1w]; simpa [Mk.invPBool] using hz1e x,
                     by simpa [Mk.invPBool] using hz2e x⟩
          obtain ⟨⟨sa, hsa, hsal⟩, hwf2', hz2w', hz1w', hlp2', hz_ev⟩ := hs2_all
          let nxt := g.repCoord (cycShift g.hblocks_pos i 1)
          let qGate : WGate n := match erOpt with
            | some er => if i.val < 2 then ⟨true, er, (.inl nxt, false)⟩ else ⟨true, (.inl nxt, false), (.inl nxt, true)⟩
            | none => ⟨true, (.inl nxt, false), (.inl nxt, true)⟩
          have hqw : qGate.l.wf gs2'.length ∧ qGate.r.wf gs2'.length := by
            dsimp only [qGate, erOpt]; cases he : gsePair.2 with
            | none => exact ⟨trivial, trivial⟩
            | some er =>
                by_cases hlt : i.val < 2
                · simp only [hlt, ite_true]
                  have hle2 : gsePair.1.length ≤ gs2'.length := by
                    have h12 : gs1.length ≤ gs2'.length := by rw [hsa, List.length_append]; exact Nat.le_add_right _ _
                    omega
                  exact ⟨WRef.wf_mono hle2 (hgse.2.2.2.1 er he).1, trivial⟩
                · simp only [hlt, ite_false]; exact ⟨trivial, trivial⟩
          have hqlp : qGate.l.lp ∧ qGate.r.lp := by
            dsimp only [qGate, erOpt]; cases he : gsePair.2 with
            | none => exact ⟨trivial, trivial⟩
            | some er =>
                by_cases hlt : i.val < 2
                · simp only [hlt, ite_true]; exact ⟨(hgse.2.2.2.1 er he).2, trivial⟩
                · simp only [hlt, ite_false]; exact ⟨trivial, trivial⟩
          let gs3 := gs2' ++ [qGate]
          let gs4 := gs3 ++ [⟨false, z2', (.inr gs2'.length, false)⟩]
          let gs5 := gs4 ++ [⟨true, z1, (.inr gs3.length, false)⟩]
          have hwf3 : wfWList gs3 := wfWList_snoc hwf2' hqw.1 hqw.2
          have hwf4 : wfWList gs4 := wfWList_snoc hwf3 (WRef.wf_mono (by simp [gs3]) hz2w') (by simp [WRef.wf, gs3])
          have hwf5 : wfWList gs5 := wfWList_snoc hwf4 (WRef.wf_mono (by simp [gs4, gs3]) hz1w') (by simp [WRef.wf, gs4])
          have hstep_eq : stepF gs i = (gs5, (.inr gs4.length, false)) := by
            unfold stepF; cases leafPMode <;> rfl
          rw [hstep_eq]
          refine ⟨sa ++ [qGate, ⟨false, z2', (.inr gs2'.length, false)⟩, ⟨true, z1, (.inr gs3.length, false)⟩],
            by simp [gs5, gs4, gs3, hsa, gs1, hs1, List.append_assoc], by simp [hsal], hwf5, by simp [WRef.wf, gs5], ?_, ?_⟩
          · intro hlm hlp; obtain ⟨hl1, hz1l⟩ := hlp1 hlp; obtain ⟨hl2, hz2l⟩ := hlp2' hlm hl1 hz1l
            exact ⟨lpWList_snoc (lpWList_snoc (lpWList_snoc hl2 hqlp.1 hqlp.2) hz2l rfl) hz1l rfl, rfl⟩
          · intro x
            have hqe_aux : ∀ (eo : Option (WRef n)) (nl : List (Fin n)),
                (nl = [] → eo = none) →
                (∀ v0 vs, nl = v0 :: vs → ∃ er, eo = some er ∧ evalWRef (embed x) gs2' er = evalTerm (embed x) (neutGuard v0 vs)) →
                let qg : WGate n := match eo with
                  | some er => if i.val < 2 then ⟨true, er, (.inl nxt, false)⟩ else ⟨true, (.inl nxt, false), (.inl nxt, true)⟩
                  | none => ⟨true, (.inl nxt, false), (.inl nxt, true)⟩
                (if qg.isJoin then Mk.join (evalWRef (embed x) gs2' qg.l) (evalWRef (embed x) gs2' qg.r)
                 else Mk.meet (evalWRef (embed x) gs2' qg.l) (evalWRef (embed x) gs2' qg.r)) =
                evalTerm (embed x) (match nl with
                  | [] => nuTerm (repLit g (cycShift g.hblocks_pos i 1))
                  | v0 :: vs => if i.val < 2 then .join (neutGuard v0 vs) (repLit g (cycShift g.hblocks_pos i 1))
                                else nuTerm (repLit g (cycShift g.hblocks_pos i 1))) := by
              intro eo nl hnil hcons; cases nl with
              | nil => rw [hnil rfl]; rfl
              | cons v0 vs =>
                  obtain ⟨er, her, herev⟩ := hcons v0 vs rfl; rw [her]
                  by_cases hlt : i.val < 2
                  · simp only [hlt, ite_true]; rw [herev]; rfl
                  · simp only [hlt, ite_false]; rfl
            have hqe : evalWList (embed x) gs3 gs2'.length = evalTerm (embed x) (gammaStarQ g i) := by
              rw [evalWList_snoc_last _ _ _ hqw.1 hqw.2]
              refine hqe_aux gsePair.2 g.neutralList hgse.2.2.2.2.2 (fun v0 vs hnl => ?_)
              obtain ⟨er, her, herev⟩ := hgse.2.2.2.2.1 x v0 vs hnl
              refine ⟨er, her, ?_⟩
              have her_w := (hgse.2.2.2.1 er her).1
              have hle1 : gs.length ≤ gs1.length := by omega
              rw [hsa, evalWRef_append_left _ gs1 sa (WRef.wf_mono hle1 (WRef.wf_mono hge her_w)),
                  show gs1 = gs ++ s1 from hs1, evalWRef_append_left _ gs s1 (WRef.wf_mono hge her_w)]
              rcases er with ⟨_ | j, f⟩
              · exact herev
              · simp only [evalWRef] at herev ⊢; rw [hpres j her_w (embed x)]; exact herev
            simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last _ gs4 ⟨true, z1, (.inr gs3.length, false)⟩ (WRef.wf_mono (by simp [gs4, gs3]) hz1w') (by simp [WRef.wf, gs4])]
            simp only [ite_true]
            rw [show evalWRef (embed x) gs4 z1 = evalTerm (embed x) (blockConj g i) by
                  dsimp only [gs4]; rw [evalWRef_append_left _ gs3 _ (WRef.wf_mono (by simp [gs3]) hz1w')]
                  dsimp only [gs3]; rw [evalWRef_append_left _ gs2' _ hz1w', (hz_ev x).1]]
            simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
            rw [evalWList_snoc_last _ gs3 ⟨false, z2', (.inr gs2'.length, false)⟩ (WRef.wf_mono (by simp [gs3]) hz2w') (by simp [WRef.wf, gs3])]
            simp only [Bool.false_eq_true, ite_false]
            rw [show evalWRef (embed x) gs3 z2' = Mk.invP (evalTerm (embed x) (blockConj g i)) by
                  dsimp only [gs3]; rw [evalWRef_append_left _ gs2' _ hz2w', (hz_ev x).2]]
            simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false, hqe]; rfl
        obtain ⟨s2, hs2, hs2l, hwf2, hr1w, hlp1', hev1⟩ := hr2
        have hs12 : (stepF gs i).1 = gs ++ (s1 ++ s2) := by rw [hs2, List.append_assoc]
        obtain ⟨⟨s3, hs3, hs3l⟩, hwf3, hlen3, hr3w, hlp3, hev3⟩ := ih (stepF gs i).1 hwf2
          (by rw [hs12, List.length_append]; omega)
          (fun j hj x => by rw [hs12, evalWList_append_left x gs _ j (by omega), hpres j hj x])
        refine ⟨⟨s1 ++ s2 ++ s3, by simp only [pushEach]; rw [hs3, hs12, List.append_assoc, List.append_assoc],
                 by simp only [List.length_append, sumNat, hs1l, hs2l, hs3l]; cases leafPMode <;> simp <;> omega⟩,
                hwf3, by simp [pushEach, hlen3], ?_, ?_, ?_⟩
        · intro r hr; simp only [pushEach, List.mem_cons] at hr
          rcases hr with rfl | hm
          · have hle : (stepF gs i).1.length ≤ ((stepF gs i).1 ++ s3).length := by
              have h1 := @List.length_append _ (stepF gs i).1 s3
              exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h1.symm)
            exact WRef.wf_mono (hs3.symm ▸ hle) hr1w
          · exact hr3w r hm
        · intro hlm hlp; obtain ⟨hla, hlb⟩ := hlp1' hlm hlp; obtain ⟨hlc, hld⟩ := hlp3 hlm hla
          exact ⟨hlc, fun r hr => by simp only [pushEach, List.mem_cons] at hr; rcases hr with rfl | hm; exact hlb; exact hld r hm⟩
        · intro x idx h1 h2; cases idx with
          | zero => simp only [pushEach, List.getElem_cons_zero]; rw [hs3, evalWRef_append_left _ _ s3 hr1w, hev1 x]
          | succ idx => exact hev3 x idx (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
  have hstepDX : ∀ gs p, wfWList gs →
      (∃ suf, (stepDX gs p).1 = gs ++ suf ∧ suf.length = if leafPMode then 7 else 5) ∧
      wfWList (stepDX gs p).1 ∧ (stepDX gs p).2.wf (stepDX gs p).1.length ∧
      (leafPMode = true → lpWList gs → lpWList (stepDX gs p).1 ∧ (stepDX gs p).2.lp) ∧
      ∀ (x : Word k n), evalWRef (embed x) (stepDX gs p).1 (stepDX gs p).2 =
        evalTerm (embed x) (dxTerm (repLit g p.1) (repLit g p.2)) := by
    intro gs p hwf
    cases hlm : leafPMode
    · unfold stepDX; simp only [hlm, Bool.false_eq_true, ite_false]
      let u1 : WRef n := (.inl (g.repCoord p.1), false); let u2 : WRef n := (.inl (g.repCoord p.2), false)
      let u2n : WRef n := (.inl (g.repCoord p.2), true)
      let gs1 := gs ++ [⟨true, u1, u2⟩]
      let gs2 := gs1 ++ [⟨true, u1, u2n⟩]
      let gs3 := gs2 ++ [⟨false, (.inr gs.length, false), (.inr gs1.length, false)⟩]
      let gs4 := gs3 ++ [⟨false, (.inr gs1.length, true), (.inr gs.length, true)⟩]
      let gs5 := gs4 ++ [⟨false, (.inr gs2.length, false), (.inr gs3.length, false)⟩]
      have h1 : wfWList gs1 := wfWList_snoc hwf trivial trivial
      have h2 : wfWList gs2 := wfWList_snoc h1 trivial trivial
      have h3 : wfWList gs3 := wfWList_snoc h2 (by simp [WRef.wf, gs2, gs1]) (by simp [WRef.wf, gs2])
      have h4 : wfWList gs4 := wfWList_snoc h3 (by simp [WRef.wf, gs3, gs2]) (by simp [WRef.wf, gs3, gs2, gs1])
      have h5 : wfWList gs5 := wfWList_snoc h4 (by simp [WRef.wf, gs4, gs3]) (by simp [WRef.wf, gs4])
      refine ⟨⟨[⟨true, u1, u2⟩, ⟨true, u1, u2n⟩, ⟨false, (.inr gs.length, false), (.inr gs1.length, false)⟩, ⟨false, (.inr gs1.length, true), (.inr gs.length, true)⟩, ⟨false, (.inr gs2.length, false), (.inr gs3.length, false)⟩],
        by dsimp only [gs5, gs4, gs3, gs2, gs1]; simp [List.append_assoc, u1, u2, u2n], rfl⟩, h5, by simp [WRef.wf, gs5], (fun hc => by cases hc), fun x => ?_⟩
      have e1 : evalWList (embed x) gs1 gs.length = Mk.join (embed x (g.repCoord p.1)) (embed x (g.repCoord p.2)) := by
        rw [evalWList_snoc_last _ gs ⟨true, u1, u2⟩ trivial trivial]; rfl
      have e2 : evalWList (embed x) gs2 gs1.length = Mk.join (embed x (g.repCoord p.1)) (Mk.invP (embed x (g.repCoord p.2))) := by
        rw [evalWList_snoc_last _ gs1 ⟨true, u1, u2n⟩ trivial trivial]; rfl
      have e3 : evalWList (embed x) gs3 gs2.length = Mk.meet (evalWList (embed x) gs1 gs.length) (evalWList (embed x) gs2 gs1.length) := by
        rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs2, gs1]) (by simp [WRef.wf, gs2])]
        simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
        rw [evalWList_append_left _ gs1 _ gs.length (by simp [gs1])]
      have e4 : evalWList (embed x) gs4 gs3.length = Mk.meet (Mk.invP (evalWList (embed x) gs2 gs1.length)) (Mk.invP (evalWList (embed x) gs1 gs.length)) := by
        rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs3, gs2]) (by simp [WRef.wf, gs3, gs2, gs1])]
        simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool, ite_true]
        rw [evalWList_append_left _ gs2 _ gs1.length (by simp [gs2]),
            evalWList_append_left _ gs2 _ gs.length (by simp [gs2, gs1]),
            evalWList_append_left _ gs1 _ gs.length (by simp [gs1])]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs4, gs3]) (by simp [WRef.wf, gs4])]
      simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
      rw [evalWList_append_left _ gs3 _ gs2.length (by simp [gs3]), e3, e4, e1, e2,
          Mk.invP_join, Mk.invP_join, Mk.invP_invP]; rfl
    · unfold stepDX; simp only [hlm, ite_true]
      let u1 : WRef n := (.inl (g.repCoord p.1), false); let u2 : WRef n := (.inl (g.repCoord p.2), false)
      let u1n : WRef n := (.inl (g.repCoord p.1), true); let u2n : WRef n := (.inl (g.repCoord p.2), true)
      let gs1 := gs ++ [⟨true, u1, u2⟩]
      let gs2 := gs1 ++ [⟨true, u1, u2n⟩]
      let gs3 := gs2 ++ [⟨true, u1n, u2⟩]
      let gs4 := gs3 ++ [⟨true, u1n, u2n⟩]
      let gs5 := gs4 ++ [⟨false, (.inr gs.length, false), (.inr gs1.length, false)⟩]
      let gs6 := gs5 ++ [⟨false, (.inr gs2.length, false), (.inr gs3.length, false)⟩]
      let gs7 := gs6 ++ [⟨false, (.inr gs4.length, false), (.inr gs5.length, false)⟩]
      have h1 : wfWList gs1 := wfWList_snoc hwf trivial trivial
      have h2 : wfWList gs2 := wfWList_snoc h1 trivial trivial
      have h3 : wfWList gs3 := wfWList_snoc h2 trivial trivial
      have h4 : wfWList gs4 := wfWList_snoc h3 trivial trivial
      have h5 : wfWList gs5 := wfWList_snoc h4 (by simp [WRef.wf, gs4, gs3, gs2, gs1]) (by simp [WRef.wf, gs4, gs3, gs2])
      have h6 : wfWList gs6 := wfWList_snoc h5 (by simp [WRef.wf, gs5, gs4, gs3]) (by simp [WRef.wf, gs5, gs4])
      have h7 : wfWList gs7 := wfWList_snoc h6 (by simp [WRef.wf, gs6, gs5]) (by simp [WRef.wf, gs6])
      refine ⟨⟨[⟨true, u1, u2⟩, ⟨true, u1, u2n⟩, ⟨true, u1n, u2⟩, ⟨true, u1n, u2n⟩, ⟨false, (.inr gs.length, false), (.inr gs1.length, false)⟩, ⟨false, (.inr gs2.length, false), (.inr gs3.length, false)⟩, ⟨false, (.inr gs4.length, false), (.inr gs5.length, false)⟩],
        by dsimp only [gs7, gs6, gs5, gs4, gs3, gs2, gs1]; simp [List.append_assoc, u1, u2, u1n, u2n], rfl⟩, h7, by simp [WRef.wf, gs7],
        fun _ hlp => ⟨lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc (lpWList_snoc hlp trivial trivial) trivial trivial) trivial trivial) trivial trivial) rfl rfl) rfl rfl) rfl rfl, rfl⟩,
        fun x => ?_⟩
      have e1 : evalWList (embed x) gs1 gs.length = Mk.join (embed x (g.repCoord p.1)) (embed x (g.repCoord p.2)) := by rw [evalWList_snoc_last _ gs ⟨true, u1, u2⟩ trivial trivial]; rfl
      have e2 : evalWList (embed x) gs2 gs1.length = Mk.join (embed x (g.repCoord p.1)) (Mk.invP (embed x (g.repCoord p.2))) := by rw [evalWList_snoc_last _ gs1 ⟨true, u1, u2n⟩ trivial trivial]; rfl
      have e3 : evalWList (embed x) gs3 gs2.length = Mk.join (Mk.invP (embed x (g.repCoord p.1))) (embed x (g.repCoord p.2)) := by rw [evalWList_snoc_last _ gs2 ⟨true, u1n, u2⟩ trivial trivial]; rfl
      have e4 : evalWList (embed x) gs4 gs3.length = Mk.join (Mk.invP (embed x (g.repCoord p.1))) (Mk.invP (embed x (g.repCoord p.2))) := by rw [evalWList_snoc_last _ gs3 ⟨true, u1n, u2n⟩ trivial trivial]; rfl
      have e5 : evalWList (embed x) gs5 gs4.length = Mk.meet (evalWList (embed x) gs1 gs.length) (evalWList (embed x) gs2 gs1.length) := by
        rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs4, gs3, gs2, gs1]) (by simp [WRef.wf, gs4, gs3, gs2])]
        simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
        rw [evalWList_append_left _ gs3 _ gs.length (by simp [gs3, gs2, gs1]), evalWList_append_left _ gs2 _ gs.length (by simp [gs2, gs1]), evalWList_append_left _ gs1 _ gs.length (by simp [gs1]),
            evalWList_append_left _ gs3 _ gs1.length (by simp [gs3, gs2]), evalWList_append_left _ gs2 _ gs1.length (by simp [gs2])]
      have e6 : evalWList (embed x) gs6 gs5.length = Mk.meet (evalWList (embed x) gs3 gs2.length) (evalWList (embed x) gs4 gs3.length) := by
        rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs5, gs4, gs3]) (by simp [WRef.wf, gs5, gs4])]
        simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
        rw [evalWList_append_left _ gs4 _ gs2.length (by simp [gs4, gs3]), evalWList_append_left _ gs3 _ gs2.length (by simp [gs3]),
            evalWList_append_left _ gs4 _ gs3.length (by simp [gs4])]
      simp only [evalWRef, Mk.invPBool, Bool.false_eq_true, ite_false]
      rw [evalWList_snoc_last _ _ _ (by simp [WRef.wf, gs6, gs5]) (by simp [WRef.wf, gs6])]
      simp only [Bool.false_eq_true, ite_false, evalWRef, Mk.invPBool]
      rw [evalWList_append_left _ gs5 _ gs4.length (by simp [gs5]), e5, e6, e1, e2, e3, e4]; rfl
  obtain ⟨⟨sF, hsF, hsFl⟩, hwfF, hlenF, hwfFr, hlpF, hevF⟩ :=
    hpushF (List.finRange g.blocks) gsePair.1 hgse.1 (Nat.le_refl _) (fun _ _ _ => rfl)
  let resF := pushEach stepF gsePair.1 (List.finRange g.blocks)
  obtain ⟨⟨sD, hsD, hsDl⟩, hwfD, hlenD, hwfDr, hevD⟩ :=
    pushEach_spec stepDX (fun _ => if leafPMode then 7 else 5)
      (fun gs p hw => let h := hstepDX gs p hw; ⟨h.1, h.2.1, h.2.2.1⟩) (allPairs (List.finRange g.blocks)) resF.1 hwfF
  let resD := pushEach stepDX resF.1 (allPairs (List.finRange g.blocks))
  have hlpD : ∀ (l : List (Fin g.blocks × Fin g.blocks)) (gs : List (WGate n)),
      leafPMode = true → wfWList gs → lpWList gs →
      lpWList (pushEach stepDX gs l).1 ∧ ∀ r ∈ (pushEach stepDX gs l).2, r.lp := by
    intro l; induction l with
    | nil => intro gs _ _ hl; exact ⟨hl, fun _ h => by cases h⟩
    | cons p ps ih =>
        intro gs hlm hw hl
        have h1 := hstepDX gs p hw
        obtain ⟨hla, hlb⟩ := h1.2.2.2.1 hlm hl
        obtain ⟨hlc, hld⟩ := ih (stepDX gs p).1 hlm h1.2.1 hla
        exact ⟨hlc, fun r hr => by simp only [pushEach, List.mem_cons] at hr; rcases hr with rfl | hm; exact hlb; exact hld r hm⟩
  cases hrf : resF.2 with
  | nil => exfalso; rw [hrf, List.length_nil, List.length_finRange] at hlenF; omega
  | cons f0 fr =>
      have hres_le : resF.1.length ≤ resD.1.length := by dsimp only [resD]; rw [hsD, List.length_append]; dsimp only [resF]; omega
      have hf0w : f0.wf resD.1.length := WRef.wf_mono hres_le (hwfFr f0 (by dsimp only [resF] at hrf; rw [hrf]; exact List.Mem.head _))
      have htlw : ∀ r ∈ fr ++ resD.2, r.wf resD.1.length := fun r hr => by
        rcases List.mem_append.mp hr with h1 | h2
        · exact WRef.wf_mono hres_le (hwfFr r (by dsimp only [resF] at hrf; rw [hrf]; exact List.Mem.tail _ h1))
        · exact hwfDr r h2
      obtain ⟨⟨sM, hsM, hsMl⟩, hwfM, houtw, hlpM, hevM⟩ := pushMeetW_spec (fr ++ resD.2) resD.1 f0 hwfD hf0w htlw
      let resM := pushMeetW resD.1 f0 (fr ++ resD.2)
      refine ⟨compileDag resM.1 hwfM resM.2 houtw, fun x => ?_, fun hlm => ?_, ?_⟩
      · rw [eval_compileDag, ← gammaStar_exact g hb x]
        let fs := (List.finRange g.blocks).map (gammaStarF g)
        let dxs := (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))
        cases hfs : fs with
        | nil => exfalso; have := congrArg List.length hfs; simp [fs] at this; omega
        | cons t0 ts =>
            have hgs : gammaStar g = meetAll t0 (ts ++ dxs) := by unfold gammaStar; simp only [fs, dxs] at hfs ⊢; rw [hfs]
            rw [hgs]
            have hidx_f : ∀ (j : Nat) (h1 : j < resF.2.length) (h2 : j < fs.length),
                evalWRef (embed x) resD.1 (resF.2[j]'h1) = evalTerm (embed x) (fs[j]'h2) := by
              intro j h1 h2
              rw [show resD.1 = resF.1 ++ sD from hsD, evalWRef_append_left _ resF.1 sD (hwfFr _ (List.getElem_mem h1)),
                  hevF x j h1 (by simpa [fs] using h2)]
              simp [fs]
            have hfl_eq : fr.length = ts.length := by
              have hl1 := congrArg List.length hfs; simp only [fs, List.length_map, List.length_finRange, List.length_cons] at hl1
              have hl2 := congrArg List.length hrf; dsimp only [resF] at hl2; simp only [List.length_cons] at hl2
              rw [List.length_finRange] at hlenF; omega
            refine hevM k (embed x) t0 (ts ++ dxs) ?_ ?_ ?_
            · have h0 := hidx_f 0 (by rw [hrf]; simp) (by rw [hfs]; simp)
              simpa [hrf, hfs] using h0
            · dsimp only [resD]; simp only [dxs, List.length_append, List.length_map, hlenD, hfl_eq]
            · intro j h1 h2
              by_cases hj : j < fr.length
              · have hjt : j < ts.length := by omega
                rw [List.getElem_append_left hj, List.getElem_append_left hjt]
                have hs := hidx_f (j + 1) (by rw [hrf]; simp [hj]) (by rw [hfs]; simp [hjt])
                simpa [hrf, hfs] using hs
              · have hjt : ts.length ≤ j := by omega
                rw [List.getElem_append_right (by omega : fr.length ≤ j), List.getElem_append_right hjt]
                dsimp only [resD] at h1 ⊢
                have hj1 : j - fr.length < (pushEach stepDX resF.1 (allPairs (List.finRange g.blocks))).2.length := by
                  simp only [List.length_append] at h1; omega
                have hj2 : j - fr.length < (allPairs (List.finRange g.blocks)).length := by rw [← hlenD]; exact hj1
                have hd := hevD k (embed x) (fun p => evalTerm (embed x) (dxTerm (repLit g p.1) (repLit g p.2)))
                  (fun gs' p hw' => (hstepDX gs' p hw').2.2.2.2 x) (j - fr.length) hj1 hj2
                simpa [dxs, hfl_eq] using hd
      · obtain ⟨hl1, hlr1⟩ := hlpF hlm hgse.2.1
        obtain ⟨hl2, hlr2⟩ := hlpD (allPairs (List.finRange g.blocks)) resF.1 hlm hwfF hl1
        obtain ⟨hl3, hlr3⟩ := hlpM hl2 (hlr1 f0 (by rw [hrf]; exact List.Mem.head _))
          (fun r hr => by rcases List.mem_append.mp hr with h1 | h2; exact hlr1 r (by rw [hrf]; exact List.Mem.tail _ h1); exact hlr2 r h2)
        exact compileDag_isLeafP _ _ hl3 _ _ hlr3
      · have hlen_fr : fr.length = g.blocks - 1 := by
          have := congrArg List.length hrf; dsimp only [resF] at this; simp only [List.length_cons] at this; rw [List.length_finRange] at hlenF; omega
        have hsum_c : sumNat (fun i : Fin g.blocks => g.blockSize i - 1) (List.finRange g.blocks) = g.mLen - g.blocks := by
          have ha := sumNat_add (fun i : Fin g.blocks => g.blockSize i - 1) (fun _ => 1) (List.finRange g.blocks)
          rw [sumNat_const, List.length_finRange, Nat.one_mul] at ha
          rw [sumNat_congr _ g.blockSize _ (fun i _ => Nat.sub_add_cancel (g.blockSize_pos i)), g.sum_blockSize] at ha
          omega
        have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
        have hch := choose_two_mul_two g.blocks
        have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
          calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
            _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
        have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
        have h3 : 3 * g.blocks * g.blocks = 3 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
        have hmn := g.hLen_add_mLen; have hbm := g.blocks_le_mLen
        have hlen_all : resM.1.length = g.hLen + sF.length + sD.length + sM.length := by
          dsimp only [resM, resD, resF]; rw [hsM, hsD, hsF]; simp only [List.length_append, hgse.2.2.1]
        have hsm' : sM.length = (g.blocks - 1) + choose g.blocks 2 := by
          rw [hsMl, List.length_append, hlen_fr, hlenD, allPairs_length, List.length_finRange]
        have hsd' : sD.length = (if leafPMode then 7 else 5) * choose g.blocks 2 := by
          rw [hsDl, sumNat_const, allPairs_length, List.length_finRange]
        have hsf' : sF.length = (if leafPMode then 2 else 1) * (g.mLen - g.blocks) + 3 * g.blocks := by
          rw [hsFl, sumNat_add, sumNat_mul_left, hsum_c, sumNat_const, List.length_finRange]
        change resM.1.length = _
        rw [hlen_all, hsm', hsd', hsf']
        cases leafPMode <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> try omega

/-! ### 3. Constant Extensions: `bot`/`top` Elimination and `e`-Augmented Guards (Theorem T6(3)) -/

/-- Extended term syntax adjoining lattice constants `bot` and `top`. -/
inductive ExtTerm (n : Nat) where
  | var  : Fin n → ExtTerm n
  | bot  : ExtTerm n
  | top  : ExtTerm n
  | invP : ExtTerm n → ExtTerm n
  | meet : ExtTerm n → ExtTerm n → ExtTerm n
  | join : ExtTerm n → ExtTerm n → ExtTerm n
  deriving DecidableEq

def evalExt {k n : Nat} (x : Fin n → Mk k) : ExtTerm n → Mk k
  | .var i    => x i
  | .bot      => .bot
  | .top      => .top
  | .invP t   => Mk.invP (evalExt x t)
  | .meet u v => Mk.meet (evalExt x u) (evalExt x v)
  | .join u v => Mk.join (evalExt x u) (evalExt x v)

def extVarLeafCount {n : Nat} : ExtTerm n → Nat
  | .var _    => 1
  | .bot      => 0
  | .top      => 0
  | .invP t   => extVarLeafCount t
  | .meet u v => extVarLeafCount u + extVarLeafCount v
  | .join u v => extVarLeafCount u + extVarLeafCount v

/-- Total leaf count of an `ExtTerm`, counting `.bot` and `.top` as `1` each. -/
def extTotalLeaves {n : Nat} : ExtTerm n → Nat
  | .var _    => 1
  | .bot      => 1
  | .top      => 1
  | .invP t   => extTotalLeaves t
  | .meet u v => extTotalLeaves u + extTotalLeaves v
  | .join u v => extTotalLeaves u + extTotalLeaves v

theorem extVarLeafCount_le_extTotalLeaves {n : Nat} :
    (e : ExtTerm n) → extVarLeafCount e ≤ extTotalLeaves e
  | .var _ => Nat.le_refl 1
  | .bot => Nat.zero_le 1
  | .top => Nat.zero_le 1
  | .invP t => extVarLeafCount_le_extTotalLeaves t
  | .meet u v => Nat.add_le_add (extVarLeafCount_le_extTotalLeaves u) (extVarLeafCount_le_extTotalLeaves v)
  | .join u v => Nat.add_le_add (extVarLeafCount_le_extTotalLeaves u) (extVarLeafCount_le_extTotalLeaves v)

/-- Embed a constant-free `CloneTerm` into `ExtTerm`. -/
def liftExt {n : Nat} : CloneTerm n → ExtTerm n
  | .var i    => .var i
  | .invP t   => .invP (liftExt t)
  | .meet u v => .meet (liftExt u) (liftExt v)
  | .join u v => .join (liftExt u) (liftExt v)

theorem liftExt_spec {n : Nat} : (t : CloneTerm n) →
    (∀ (k : Nat) (x : Fin n → Mk k), evalExt x (liftExt t) = evalTerm x t) ∧
    extVarLeafCount (liftExt t) = leafCount t ∧ extTotalLeaves (liftExt t) = leafCount t
  | .var _ => ⟨fun _ _ => rfl, rfl, rfl⟩
  | .invP t => let ⟨a, b, c⟩ := liftExt_spec t; ⟨fun k x => congrArg Mk.invP (a k x), b, c⟩
  | .meet u v => by
      obtain ⟨a1, b1, c1⟩ := liftExt_spec u; obtain ⟨a2, b2, c2⟩ := liftExt_spec v
      exact ⟨fun k x => by simp [liftExt, evalExt, evalTerm, a1, a2],
        by simp [liftExt, extVarLeafCount, leafCount, b1, b2],
        by simp [liftExt, extTotalLeaves, leafCount, c1, c2]⟩
  | .join u v => by
      obtain ⟨a1, b1, c1⟩ := liftExt_spec u; obtain ⟨a2, b2, c2⟩ := liftExt_spec v
      exact ⟨fun k x => by simp [liftExt, evalExt, evalTerm, a1, a2],
        by simp [liftExt, extVarLeafCount, leafCount, b1, b2],
        by simp [liftExt, extTotalLeaves, leafCount, c1, c2]⟩

/-- Exact-guard specification for an `ExtTerm` adjoining `bot, top`. -/
def ExactExt {k n : Nat} (g : Cell k n) (e : ExtTerm n) : Prop :=
  ∀ x : Word k n, evalExt (embed x) e =
    if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot

inductive ElimRes (n : Nat) where
  | cBot : ElimRes n
  | cTop : ElimRes n
  | term : CloneTerm n → ElimRes n

def evalElimRes {k n : Nat} (x : Fin n → Mk k) : ElimRes n → Mk k
  | .cBot => .bot
  | .cTop => .top
  | .term t => evalTerm x t

def elimConst {n : Nat} : ExtTerm n → ElimRes n
  | .var i => .term (.var i)
  | .bot => .cBot
  | .top => .cTop
  | .invP t =>
      match elimConst t with
      | .cBot => .cBot
      | .cTop => .cTop
      | .term t' => .term (.invP t')
  | .meet u v =>
      match elimConst u, elimConst v with
      | .cBot, _ | _, .cBot => .cBot
      | .cTop, r | r, .cTop => r
      | .term u', .term v' => .term (.meet u' v')
  | .join u v =>
      match elimConst u, elimConst v with
      | .cTop, _ | _, .cTop => .cTop
      | .cBot, r | r, .cBot => r
      | .term u', .term v' => .term (.join u' v')

private theorem elimConst_spec {n : Nat} :
    (e : ExtTerm n) →
    (∀ (k : Nat) (x : Fin n → Mk k), evalElimRes x (elimConst e) = evalExt x e) ∧
    (∀ t, elimConst e = .term t → leafCount t ≤ extVarLeafCount e)
  | .var _ => ⟨fun _ _ => rfl, fun _ h => by injection h with h'; subst h'; exact Nat.le_refl 1⟩
  | .bot => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | .top => ⟨fun _ _ => rfl, fun _ h => by cases h⟩
  | .invP t => by
      obtain ⟨he, hl⟩ := elimConst_spec t; unfold elimConst
      cases ht : elimConst t
      · exact ⟨fun k x => by simp [evalElimRes, evalExt, ← he k x, ht, Mk.invP], fun _ h => by cases h⟩
      · exact ⟨fun k x => by simp [evalElimRes, evalExt, ← he k x, ht, Mk.invP], fun _ h => by cases h⟩
      · exact ⟨fun k x => by simp [evalElimRes, evalExt, evalTerm, ← he k x, ht], fun t' h => by
          injection h with h'; subst h'; simp only [extVarLeafCount, leafCount]; exact hl _ ht⟩
  | .meet u v => by
      obtain ⟨hu, hlu⟩ := elimConst_spec u; obtain ⟨hv, hlv⟩ := elimConst_spec v; unfold elimConst
      refine ⟨fun k x => ?_, fun t' h => ?_⟩
      · cases eu : elimConst u <;> cases ev : elimConst v <;>
          simp [evalElimRes, evalExt, evalTerm, ← hu k x, ← hv k x, eu, ev, Mk.meet_bot_left, Mk.meet_bot_right, Mk.meet_top_left, Mk.meet_top_right]
      · cases eu : elimConst u with
        | cBot => rw [eu] at h; cases h
        | cTop => cases ev : elimConst v with
          | cBot => rw [eu, ev] at h; cases h
          | cTop => rw [eu, ev] at h; cases h
          | term v' => rw [eu, ev] at h; injection h with h'; subst h'; have := hlv _ ev; simp only [extVarLeafCount]; omega
        | term u' => cases ev : elimConst v with
          | cBot => rw [eu, ev] at h; cases h
          | cTop => rw [eu, ev] at h; injection h with h'; subst h'; have := hlu _ eu; simp only [extVarLeafCount]; omega
          | term v' => rw [eu, ev] at h; injection h with h'; subst h'; have := hlu _ eu; have := hlv _ ev; simp only [extVarLeafCount, leafCount]; omega
  | .join u v => by
      obtain ⟨hu, hlu⟩ := elimConst_spec u; obtain ⟨hv, hlv⟩ := elimConst_spec v; unfold elimConst
      refine ⟨fun k x => ?_, fun t' h => ?_⟩
      · cases eu : elimConst u <;> cases ev : elimConst v <;>
          simp [evalElimRes, evalExt, evalTerm, ← hu k x, ← hv k x, eu, ev, Mk.join_bot_left, Mk.join_bot_right, Mk.join_top_left, Mk.join_top_right]
      · cases eu : elimConst u with
        | cTop => rw [eu] at h; cases h
        | cBot => cases ev : elimConst v with
          | cTop => rw [eu, ev] at h; cases h
          | cBot => rw [eu, ev] at h; cases h
          | term v' => rw [eu, ev] at h; injection h with h'; subst h'; have := hlv _ ev; simp only [extVarLeafCount]; omega
        | term u' => cases ev : elimConst v with
          | cTop => rw [eu, ev] at h; cases h
          | cBot => rw [eu, ev] at h; injection h with h'; subst h'; have := hlu _ eu; simp only [extVarLeafCount]; omega
          | term v' => rw [eu, ev] at h; injection h with h'; subst h'; have := hlu _ eu; have := hlv _ ev; simp only [extVarLeafCount, leafCount]; omega

/-- **Theorem T6(3a)**: Adjoining `bot, top` gives zero reduction in variable-leaf complexity. -/
theorem theorem_T6_const_bot_top_elim {k n : Nat} (g : Cell k n) (e : ExtTerm n)
    (he : ∀ x : Word k n, evalExt (embed x) e =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) :
    ∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t ≤ extVarLeafCount e := by
  obtain ⟨hev, hl⟩ := elimConst_spec e
  cases hr : elimConst e with
  | cBot =>
      exfalso; have h := hev k (embed g.rep); rw [hr, he g.rep, cellOfRepresentative g] at h; simp [evalElimRes] at h
  | cTop =>
      exfalso; let z : Word k n := fun _ => none
      have h := hev k (embed z); rw [hr, he z] at h
      have hnm := not_match_of_support_diff g (x := z) (i := g.j0) (Or.inl ⟨rfl, by rw [Cell.j0, g.repCoord_val]; intro hc; cases hc⟩)
      have hd : g.disjointSupport z := fun _ _ => rfl
      rw [if_neg hnm, if_pos hd] at h; simp [evalElimRes] at h
  | term t =>
      exact ⟨t, fun x => by rw [← he x, ← hev k (embed x), hr]; rfl, hl t hr⟩

/-- **Theorem T6(3a) — Threshold equivalences** for adjoining `bot, top` under both total-leaf
    and variable-leaf counts. -/
theorem theorem_T6_const_bot_top_threshold_iff {k n : Nat} (g : Cell k n) (L : Nat) :
    ((∃ e : ExtTerm n, ExactExt g e ∧ extTotalLeaves e ≤ L) ↔
      (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t ≤ L)) ∧
    ((∃ e : ExtTerm n, ExactExt g e ∧ extVarLeafCount e ≤ L) ↔
      (∃ t : CloneTerm n, IsExactGuardFor g t ∧ leafCount t ≤ L)) := by
  refine ⟨⟨fun ⟨e, he, hl⟩ => ?_, fun ⟨t, ht, hl⟩ => ?_⟩,
          ⟨fun ⟨e, he, hl⟩ => ?_, fun ⟨t, ht, hl⟩ => ?_⟩⟩
  · obtain ⟨t, ht, hle⟩ := theorem_T6_const_bot_top_elim g e he
    exact ⟨t, ht, Nat.le_trans hle (Nat.le_trans (extVarLeafCount_le_extTotalLeaves e) hl)⟩
  · obtain ⟨hev, _, htot⟩ := liftExt_spec t
    exact ⟨liftExt t, fun x => (hev k (embed x)).trans (ht x), htot ▸ hl⟩
  · obtain ⟨t, ht, hle⟩ := theorem_T6_const_bot_top_elim g e he
    exact ⟨t, ht, Nat.le_trans hle hl⟩
  · obtain ⟨hev, hvar, _⟩ := liftExt_spec t
    exact ⟨liftExt t, fun x => (hev k (embed x)).trans (ht x), hvar ▸ hl⟩

/-- Term syntax adjoining the fixed neutral constant `e`. -/
inductive ETerm (n : Nat) where
  | var  : Fin n → ETerm n
  | neut : ETerm n
  | invP : ETerm n → ETerm n
  | meet : ETerm n → ETerm n → ETerm n
  | join : ETerm n → ETerm n → ETerm n
  deriving DecidableEq

def evalETerm {k n : Nat} (x : Fin n → Mk k) : ETerm n → Mk k
  | .var i    => x i
  | .neut     => .neut
  | .invP t   => Mk.invP (evalETerm x t)
  | .meet u v => Mk.meet (evalETerm x u) (evalETerm x v)
  | .join u v => Mk.join (evalETerm x u) (evalETerm x v)

def eVarLeaves {n : Nat} : ETerm n → Nat
  | .var _ => 1 | .neut => 0 | .invP t => eVarLeaves t
  | .meet u v | .join u v => eVarLeaves u + eVarLeaves v

def eTotalLeaves {n : Nat} : ETerm n → Nat
  | .var _ => 1 | .neut => 1 | .invP t => eTotalLeaves t
  | .meet u v | .join u v => eTotalLeaves u + eTotalLeaves v

def liftClone {n : Nat} : CloneTerm n → ETerm n
  | .var i => .var i | .invP t => .invP (liftClone t)
  | .meet u v => .meet (liftClone u) (liftClone v)
  | .join u v => .join (liftClone u) (liftClone v)

theorem liftClone_spec {n : Nat} : (t : CloneTerm n) →
    (∀ (k : Nat) (x : Fin n → Mk k), evalETerm x (liftClone t) = evalTerm x t) ∧
    eVarLeaves (liftClone t) = leafCount t ∧ eTotalLeaves (liftClone t) = leafCount t
  | .var _ => ⟨fun _ _ => rfl, rfl, rfl⟩
  | .invP t => liftClone_spec t |> fun ⟨a, b, c⟩ => ⟨fun k x => congrArg Mk.invP (a k x), b, c⟩
  | .meet u v => by
      obtain ⟨a1, b1, c1⟩ := liftClone_spec u; obtain ⟨a2, b2, c2⟩ := liftClone_spec v
      exact ⟨fun k x => by simp [liftClone, evalETerm, evalTerm, a1, a2], by simp [liftClone, eVarLeaves, leafCount, b1, b2], by simp [liftClone, eTotalLeaves, leafCount, c1, c2]⟩
  | .join u v => by
      obtain ⟨a1, b1, c1⟩ := liftClone_spec u; obtain ⟨a2, b2, c2⟩ := liftClone_spec v
      exact ⟨fun k x => by simp [liftClone, evalETerm, evalTerm, a1, a2], by simp [liftClone, eVarLeaves, leafCount, b1, b2], by simp [liftClone, eTotalLeaves, leafCount, c1, c2]⟩

def meetAllE {n : Nat} : ETerm n → List (ETerm n) → ETerm n
  | hd, [] => hd
  | hd, t :: ts => .meet hd (meetAllE t ts)

/-- Replace `E = (⋀ x_v) ∧ Px_{v_0}` by `E_e = (⋀ x_v) ∧ e`, and `u ∨ Pu` by `u ∨ e`. -/
def eNeutGuard {n : Nat} (v0 : Fin n) (vs : List (Fin n)) : ETerm n :=
  .meet (liftClone (meetAll (.var v0) (vs.map .var))) .neut

private theorem eNeutGuard_eq {k n : Nat} (x : Word k n) (v0 : Fin n) (vs : List (Fin n)) :
    evalETerm (embed x) (eNeutGuard v0 vs) = evalTerm (embed x) (neutGuard v0 vs) := by
  rcases all_true_or_false (fun v => (x v).isNone) (v0 :: vs) with ha' | ⟨v, hv, hxv'⟩
  · have ha : ∀ w ∈ v0 :: vs, x w = none := fun w hw => Option.isNone_iff_eq_none.mp (ha' w hw)
    rw [(eval_neutGuard x v0 vs).1 ha]
    simp only [eNeutGuard, evalETerm, (liftClone_spec _).1]
    rw [evalTerm_meetAll_eq_const (embed x) .neut (.var v0) (vs.map .var)
          (by simp [evalTerm, embed, ha v0 (List.Mem.head _), embedAtom])
          (fun t ht => by rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩; simp [evalTerm, embed, ha v (List.Mem.tail _ hv), embedAtom]),
        Mk.meet_self]
  · have hxv : x v ≠ none := fun h => by simp [h] at hxv'
    have hex : ∃ w ∈ v0 :: vs, x w ≠ none := ⟨v, hv, hxv⟩
    rw [(eval_neutGuard x v0 vs).2 hex]
    simp only [eNeutGuard, evalETerm, (liftClone_spec _).1]
    have hm := evalTerm_meetAll_le (embed x) (embed x v) (Or.inl (embedAtom_isCarrierAtom _))
      (.var v0) (vs.map .var)
      (by cases hv with | head => exact Or.inl rfl | tail _ h => exact Or.inr ⟨.var v, List.mem_map.mpr ⟨v, h, rfl⟩, rfl⟩)
    rcases hm with he | hb
    · rw [he]; exact Mk.meet_ne_atoms _ .neut (embedAtom_isCarrierAtom _) trivial
        (fun hc => hxv (embedAtom_inj hc))
    · rw [hb, Mk.meet_bot_left]

private theorem join_e_eq_nu {k n : Nat} (x : Word k n) (i : Fin n) :
    Mk.join (embed x i) .neut = evalTerm (embed x) (nuTerm (.var i)) := by
  cases h : x i with
  | none => simp [nuTerm, evalTerm, embed, h, embedAtom, Mk.invP, Mk.join_self]
  | some ob =>
      simp only [nuTerm, evalTerm, embed, h, embedAtom, Mk.invP]
      rw [Mk.join_ne_atoms (.atom ob.1 ob.2) .neut trivial trivial (fun hc => by cases hc),
          Mk.join_ne_atoms (.atom ob.1 ob.2) (.atom ob.1 (!ob.2)) trivial trivial (fun hc => by injection hc with _ hs; cases ob.2 <;> simp at hs)]

/-- **Theorem T6(3b)**: `e`-augmented guard for `b ≥ 2` achieves `4b^2 + 2n - 3b` var leaves,
    `4b^2 + 2(n - b)` total leaves, exactness on `R_k^n`, and `T_0`-safety (`bot^n ↦ bot`). -/
theorem theorem_T6_e_guard_b_ge2 {k n : Nat} (g : Cell k n) (hb : 2 ≤ g.blocks) :
    ∃ t : ETerm n,
      (∀ x : Word k n, evalETerm (embed x) t =
        if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) ∧
      evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot ∧
      eVarLeaves t = 4 * g.blocks * g.blocks + 2 * n - 3 * g.blocks ∧
      eTotalLeaves t = 4 * g.blocks * g.blocks + 2 * (n - g.blocks) := by
  let eQ (i : Fin g.blocks) : ETerm n :=
    let nxt := ETerm.var (g.repCoord (cycShift g.hblocks_pos i 1))
    match g.neutralList with
    | [] => .join nxt .neut
    | v0 :: vs => if i.val < 2 then .join (eNeutGuard v0 vs) nxt else .join nxt .neut
  let eF (i : Fin g.blocks) : ETerm n :=
    let z := liftClone (blockConj g i)
    .join z (.meet (.invP z) (eQ i))
  let efs := (List.finRange g.blocks).map eF
  let dxs := (allPairs (List.finRange g.blocks)).map (fun p => liftClone (dxTerm (repLit g p.1) (repLit g p.2)))
  cases hfs : efs with
  | nil => exfalso; have := congrArg List.length hfs; simp [efs] at this; omega
  | cons f0 fr =>
      refine ⟨meetAllE f0 (fr ++ dxs), ?_, ?_, ?_, ?_⟩
      · intro x
        rw [← gammaStar_exact g hb x]
        have heq_Q : ∀ i, evalETerm (embed x) (eQ i) = evalTerm (embed x) (gammaStarQ g i) := by
          intro i; dsimp only [eQ]; unfold gammaStarQ
          cases g.neutralList with
          | nil => exact join_e_eq_nu x _
          | cons v0 vs =>
              by_cases hlt : i.val < 2
              · simp [hlt, evalETerm, evalTerm, eNeutGuard_eq, repLit]
              · simp only [hlt, ite_false]; exact join_e_eq_nu x _
        have hstep : ∀ (l : List (Fin g.blocks)) (a : Fin g.blocks),
            evalETerm (embed x) (meetAllE (eF a) (l.map eF ++ dxs)) =
            evalTerm (embed x) (meetAll (gammaStarF g a) (l.map (gammaStarF g) ++
              (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2)))) := by
          intro l; induction l with
          | nil =>
              intro a; simp only [List.map_nil, List.nil_append]
              have hF : evalETerm (embed x) (eF a) = evalTerm (embed x) (gammaStarF g a) := by
                simp [eF, gammaStarF, evalETerm, evalTerm, (liftClone_spec _).1, heq_Q a]
              cases hp : allPairs (List.finRange g.blocks) with
              | nil => simp [dxs, hp, meetAllE, meetAll, hF]
              | cons p0 ps =>
                  simp only [dxs, hp, List.map_cons, meetAllE, meetAll, evalETerm, evalTerm, hF]; congr 1
                  clear hp
                  induction ps generalizing p0 with
                  | nil => exact (liftClone_spec _).1 k (embed x)
                  | cons p1 pr ih => simp only [List.map_cons, meetAllE, meetAll, evalETerm, evalTerm, (liftClone_spec _).1, ih p1]
          | cons u us ih =>
              intro a; simp only [List.map_cons, List.cons_append, meetAllE, meetAll, evalETerm, evalTerm, ih u]
              simp only [eF, gammaStarF, evalETerm, evalTerm, (liftClone_spec _).1, heq_Q a]
        cases hfr : List.finRange g.blocks with
        | nil => exfalso; have := congrArg List.length hfr; simp at this; have := g.hblocks_pos; omega
        | cons i0 ir =>
            simp only [efs, hfr, List.map_cons] at hfs; injection hfs with e1 e2; subst e1; subst e2
            have hgs : gammaStar g = meetAll (gammaStarF g i0) (ir.map (gammaStarF g) ++
                (allPairs (List.finRange g.blocks)).map (fun p => dxTerm (repLit g p.1) (repLit g p.2))) := by
              unfold gammaStar
              have hmap : (List.finRange g.blocks).map (gammaStarF g) = gammaStarF g i0 :: ir.map (gammaStarF g) := by
                rw [hfr, List.map_cons]
              rw [hmap]
            rw [hgs]; exact hstep ir i0
      · have hbot_F : ∀ i, evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) (eF i) = .bot := fun i => by
          simp [eF, evalETerm, (liftClone_spec _).1, t0_safety_all_terms, Mk.invP, Mk.meet_bot_left, Mk.join_self]
        cases hfr : List.finRange g.blocks with
        | nil => exfalso; have := congrArg List.length hfr; simp at this; have := g.hblocks_pos; omega
        | cons i0 ir =>
            simp only [efs, hfr, List.map_cons] at hfs; injection hfs with e1 _; subst e1
            cases fr ++ dxs with
            | nil => exact hbot_F i0
            | cons _ _ => simp [meetAllE, evalETerm, hbot_F i0, Mk.meet_bot_left]
      all_goals (
        have hlc_m : ∀ (fn : ETerm n → Nat), (∀ a b, fn (.meet a b) = fn a + fn b) →
            ∀ (a : ETerm n) (l : List (ETerm n)), fn (meetAllE a l) = fn a + sumNat fn l := by
          intro fn hm a l; induction l generalizing a with
          | nil => simp [meetAllE, sumNat]
          | cons u us ih => simp [meetAllE, hm, sumNat, ih u, Nat.add_assoc]
        have hmul : g.blocks * (g.blocks - 1) + g.blocks = g.blocks * g.blocks := by
          calc g.blocks * (g.blocks - 1) + g.blocks = g.blocks * (g.blocks - 1) + g.blocks * 1 := by simp
            _ = g.blocks * ((g.blocks - 1) + 1) := (Nat.mul_add _ _ _).symm
            _ = g.blocks * g.blocks := by rw [Nat.sub_add_cancel g.hblocks_pos]
        have h4 : 4 * g.blocks * g.blocks = 4 * (g.blocks * g.blocks) := Nat.mul_assoc _ _ _
        have hch := choose_two_mul_two g.blocks
        have hmn := g.hLen_add_mLen
        have hbn := g.blocks_le_n
        have hbm := g.blocks_le_mLen
        have heNg : ∀ (v0 : Fin n) (vs : List (Fin n)),
            eVarLeaves (eNeutGuard v0 vs) = vs.length + 1 ∧ eTotalLeaves (eNeutGuard v0 vs) = vs.length + 2 := by
          intro v0 vs; simp only [eNeutGuard, eVarLeaves, eTotalLeaves, (liftClone_spec _).2.1, (liftClone_spec _).2.2, leafCount_meetAll, sumNat_map]
          have hs : sumNat (fun i : Fin n => leafCount (CloneTerm.var i)) vs = vs.length := by
            rw [show (fun i : Fin n => leafCount (CloneTerm.var i)) = (fun _ => 1) from rfl, sumNat_const, Nat.one_mul]
          change (1 + sumNat (fun i : Fin n => leafCount (CloneTerm.var i)) vs) + 0 = _ ∧
                 (1 + sumNat (fun i : Fin n => leafCount (CloneTerm.var i)) vs) + 1 = _
          rw [hs]; exact ⟨by omega, by omega⟩
        first
          | rw [hlc_m eVarLeaves (fun _ _ => rfl), sumNat_append]
          | rw [hlc_m eTotalLeaves (fun _ _ => rfl), sumNat_append]
        have hsum_dx : sumNat eVarLeaves dxs = 4 * (g.blocks * (g.blocks - 1)) ∧
            sumNat eTotalLeaves dxs = 4 * (g.blocks * (g.blocks - 1)) := by
          simp only [dxs, sumNat_map, (liftClone_spec _).2.1, (liftClone_spec _).2.2, leafCount_dxTerm, repLit, leafCount, sumNat_const, allPairs_length, List.length_finRange]; exact ⟨by omega, by omega⟩
        have hsum_eQ : sumNat (fun i => eVarLeaves (eQ i)) (List.finRange g.blocks) = 2 * g.hLen + g.blocks ∧
            sumNat (fun i => eTotalLeaves (eQ i)) (List.finRange g.blocks) = 2 * g.hLen + 2 * g.blocks := by
          cases hnl : g.neutralList with
          | nil =>
              have hh : g.hLen = 0 := by unfold Cell.hLen; rw [hnl]; rfl
              simp [eQ, hnl, eVarLeaves, eTotalLeaves, sumNat_const, hh]
          | cons v0 vs =>
              have hh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
              obtain ⟨hv_, ht_⟩ := heNg v0 vs
              let i0 : Fin g.blocks := ⟨0, by omega⟩; let i1 : Fin g.blocks := ⟨1, by omega⟩
              constructor
              · rw [sumNat_congr _ (fun i => 1 + (if i = i0 then g.hLen else 0) + (if i = i1 then g.hLen else 0)) _ (fun i _ => by
                  simp only [eQ, hnl]
                  by_cases h0 : i = i0
                  · subst h0; simp [i0, i1, eVarLeaves, hv_]; omega
                  · by_cases h1 : i = i1
                    · subst h1; simp [i0, i1, eVarLeaves, hv_]; omega
                    · have : ¬ i.val < 2 := fun h => by
                        have : i.val = 0 ∨ i.val = 1 := by omega
                        rcases this with e | e
                        · exact h0 (Fin.ext e)
                        · exact h1 (Fin.ext e)
                      simp [h0, h1, this, eVarLeaves])]
                rw [sumNat_add, sumNat_add, sumNat_const, List.length_finRange,
                    sumNat_ite_eq i0 g.hLen _ (List.nodup_finRange _),
                    sumNat_ite_eq i1 g.hLen _ (List.nodup_finRange _),
                    if_pos (List.mem_finRange i0), if_pos (List.mem_finRange i1)]; omega
              · rw [sumNat_congr _ (fun i => 2 + (if i = i0 then g.hLen else 0) + (if i = i1 then g.hLen else 0)) _ (fun i _ => by
                  simp only [eQ, hnl]
                  by_cases h0 : i = i0
                  · subst h0; simp [i0, i1, eTotalLeaves, ht_]; omega
                  · by_cases h1 : i = i1
                    · subst h1; simp [i0, i1, eTotalLeaves, ht_]; omega
                    · have : ¬ i.val < 2 := fun h => by
                        have : i.val = 0 ∨ i.val = 1 := by omega
                        rcases this with e | e
                        · exact h0 (Fin.ext e)
                        · exact h1 (Fin.ext e)
                      simp [h0, h1, this, eTotalLeaves])]
                rw [sumNat_add, sumNat_add, sumNat_const, List.length_finRange,
                    sumNat_ite_eq i0 g.hLen _ (List.nodup_finRange _),
                    sumNat_ite_eq i1 g.hLen _ (List.nodup_finRange _),
                    if_pos (List.mem_finRange i0), if_pos (List.mem_finRange i1)]; omega
        have hsum_eF : eVarLeaves f0 + sumNat eVarLeaves fr = 2 * n + g.blocks ∧
            eTotalLeaves f0 + sumNat eTotalLeaves fr = 2 * n + 2 * g.blocks := by
          constructor
          · rw [← sumNat_cons, ← hfs]; simp only [efs, sumNat_map]
            rw [sumNat_congr _ (fun i => 2 * g.blockSize i + eVarLeaves (eQ i)) _ (fun i _ => by simp [eF, eVarLeaves, (liftClone_spec _).2.1, leafCount_blockConj]; omega)]
            rw [sumNat_add, sumNat_mul_left, g.sum_blockSize]; omega
          · rw [← sumNat_cons, ← hfs]; simp only [efs, sumNat_map]
            rw [sumNat_congr _ (fun i => 2 * g.blockSize i + eTotalLeaves (eQ i)) _ (fun i _ => by simp [eF, eTotalLeaves, (liftClone_spec _).2.2, leafCount_blockConj]; omega)]
            rw [sumNat_add, sumNat_mul_left, g.sum_blockSize]; omega
        omega)

/-- At `b = 1, h = 0, c_1 = 1`, `y ∨ e` is exact on `R_k^1` with 1 var / 2 total leaves,
    and evaluates to `.neut` (not `.bot`) on `bot^1`. -/
theorem theorem_T6_e_guard_b1_single_even {k n : Nat} (g : Cell k n)
    (hb : g.blocks = 1) (hh : g.hLen = 0) (hc : g.blockSize ⟨0, g.hblocks_pos⟩ = 1) :
    let t : ETerm n := .join (liftClone (repLit g ⟨0, g.hblocks_pos⟩)) .neut
    (∀ x : Word k n, evalETerm (embed x) t =
      if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) ∧
    evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .neut ∧
    eVarLeaves t = 1 ∧ eTotalLeaves t = 2 := by
  intro t
  refine ⟨fun x => ?_, by simp [t, repLit, liftClone, evalETerm, Mk.join_bot_left], rfl, rfl⟩
  rw [← (t1GuardEven_spec g hb hh).1 x]
  have hr_eq : ∀ j ∈ g.blockList ⟨0, g.hblocks_pos⟩, j = g.repCoord ⟨0, g.hblocks_pos⟩ := by
    intro j hj
    have hr : g.repCoord ⟨0, g.hblocks_pos⟩ ∈ g.blockList ⟨0, g.hblocks_pos⟩ :=
      List.mem_filter.mpr ⟨List.mem_finRange _, g.repCoord_inBlock ⟨0, g.hblocks_pos⟩⟩
    unfold Cell.blockSize at hc
    cases hbl : g.blockList ⟨0, g.hblocks_pos⟩ with
    | nil => rw [hbl] at hc; cases hc
    | cons a as => cases as with
      | cons _ _ => rw [hbl] at hc; cases hc
      | nil => rw [hbl] at hj hr; cases hj with | tail _ h => cases h | head => cases hr with | tail _ h => cases h | head => rfl
  have hz : evalTerm (embed x) (blockConj g ⟨0, g.hblocks_pos⟩) = evalTerm (embed x) (repLit g ⟨0, g.hblocks_pos⟩) :=
    eval_blockConj_spec g x ⟨0, g.hblocks_pos⟩ (fun j hj => by rw [hr_eq j hj, ← eval_repLit_eq_norm])
  simp only [t, evalETerm, (liftClone_spec _).1, repLit, t1GuardEven, nuTerm, evalTerm, hz]
  exact join_e_eq_nu x _

/-- Remaining `b = 1` `e`-augmented guard regimes (all `T_0`-safe on `bot^n`). -/
theorem theorem_T6_e_guard_b1_t0_safe {k n : Nat} (g : Cell k n) (hb : g.blocks = 1) :
    (g.hLen = 0 →
      ∃ t : ETerm n, (∀ x : Word k n, evalETerm (embed x) t =
        if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) ∧
        evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot ∧ eVarLeaves t = 2 * n ∧ eTotalLeaves t = 2 * n) ∧
    (1 ≤ g.hLen → g.blockSize ⟨0, g.hblocks_pos⟩ = 1 →
      ∃ t : ETerm n, (∀ x : Word k n, evalETerm (embed x) t =
        if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) ∧
        evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot ∧ eVarLeaves t = 2 * n ∧ eTotalLeaves t = 2 * n + 2) ∧
    (1 ≤ g.hLen →
      ∃ t : ETerm n, (∀ x : Word k n, evalETerm (embed x) t =
        if cellOfWord x = some g then .top else if g.disjointSupport x then .neut else .bot) ∧
        evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot ∧ eVarLeaves t = 2 * n + 2 ∧ eTotalLeaves t = 2 * n + 4) := by
  let r0 : Fin g.blocks := ⟨0, g.hblocks_pos⟩
  have hrm := g.b1_mLen_eq_blockSize hb; have hmn := g.hLen_add_mLen
  have heNg : ∀ (v0 : Fin n) (vs : List (Fin n)),
      eVarLeaves (eNeutGuard v0 vs) = vs.length + 1 ∧ eTotalLeaves (eNeutGuard v0 vs) = vs.length + 2 ∧
      evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) (eNeutGuard v0 vs) = .bot := by
    intro v0 vs; simp only [eNeutGuard, eVarLeaves, eTotalLeaves, evalETerm, (liftClone_spec _).1,
      (liftClone_spec _).2.1, (liftClone_spec _).2.2, leafCount_meetAll, sumNat_map, t0_safety_all_terms, Mk.meet_bot_left]
    have hs : sumNat (fun i : Fin n => leafCount (CloneTerm.var i)) vs = vs.length := by
      rw [show (fun i : Fin n => leafCount (CloneTerm.var i)) = (fun _ => 1) from rfl, sumNat_const, Nat.one_mul]
    change (1 + sumNat (fun i : Fin n => leafCount (CloneTerm.var i)) vs) + 0 = _ ∧
           (1 + sumNat (fun i : Fin n => leafCount (CloneTerm.var i)) vs) + 1 = _ ∧ True
    rw [hs]; exact ⟨by omega, by omega, trivial⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hh
    obtain ⟨he, hl⟩ := t1GuardEven_spec g hb hh
    exact ⟨liftClone (t1GuardEven g), fun x => by rw [(liftClone_spec _).1, he x],
      by rw [(liftClone_spec _).1, t0_safety_all_terms], by rw [(liftClone_spec _).2.1, hl], by rw [(liftClone_spec _).2.2, hl]⟩
  · intro hh hc
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        obtain ⟨hv_, ht_, hb_⟩ := heNg v0 vs
        let eT := eNeutGuard v0 vs; let y := liftClone (repLit g r0)
        refine ⟨.meet (.join eT y) (.join eT (.invP y)), fun x => ?_,
          by simp [evalETerm, eT, y, hb_, (liftClone_spec _).1, t0_safety_all_terms, Mk.invP, Mk.join_self, Mk.meet_self],
          by simp [eVarLeaves, eT, y, hv_, (liftClone_spec _).2.1, repLit, leafCount]; omega,
          by simp [eTotalLeaves, eT, y, ht_, (liftClone_spec _).2.2, repLit, leafCount]; omega⟩
        rw [← (t1GuardMixedSingle_spec g hb hh hc).1 x]
        simp [t1GuardMixedSingle, hnl, evalETerm, evalTerm, eT, y, r0, eNeutGuard_eq, (liftClone_spec _).1]
  · intro hh
    cases hnl : g.neutralList with
    | nil => unfold Cell.hLen at hh; rw [hnl] at hh; simp at hh
    | cons v0 vs =>
        have hhh : g.hLen = vs.length + 1 := by unfold Cell.hLen; rw [hnl]; rfl
        obtain ⟨hv_, ht_, hb_⟩ := heNg v0 vs
        let eT := eNeutGuard v0 vs; let y := liftClone (repLit g r0); let z := liftClone (blockConj g r0)
        refine ⟨.meet (.join z (.invP z)) (.meet (.join eT y) (.join eT (.invP y))), fun x => ?_,
          by simp [evalETerm, z, (liftClone_spec _).1, t0_safety_all_terms, Mk.invP, Mk.join_self, Mk.meet_bot_left],
          by simp [eVarLeaves, eT, y, z, hv_, (liftClone_spec _).2.1, leafCount_blockConj, repLit, leafCount]; dsimp only [r0]; omega,
          by simp [eTotalLeaves, eT, y, z, ht_, (liftClone_spec _).2.2, leafCount_blockConj, repLit, leafCount]; dsimp only [r0]; omega⟩
        rw [← (t1GuardMixedMulti_spec g hb hh).1 x]
        simp [t1GuardMixedMulti, hnl, nuTerm, evalETerm, evalTerm, eT, y, z, r0, eNeutGuard_eq, (liftClone_spec _).1]

/-- Any `T_0`-safe exact `e`-guard for `b = 1, h = 0, c_1 = 1` needs at least 2 variable leaves. -/
theorem theorem_T6_e_guard_b1_t0_safe_min {k n : Nat} (g : Cell k n) (t : ETerm n)
    (htop : evalETerm (embed g.rep) t = .top)
    (ht0 : evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot) :
    2 ≤ eVarLeaves t := by
  have h0 : ∀ s : ETerm n, eVarLeaves s = 0 → evalETerm (embed g.rep) s = .neut ∧ evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) s = .neut := by
    intro s; induction s with
    | var _ => intro h; cases h
    | neut => intro _; exact ⟨rfl, rfl⟩
    | invP u ih => intro h; obtain ⟨a, b⟩ := ih h; simp [evalETerm, a, b, Mk.invP]
    | meet u v i1 i2 => intro h; simp only [eVarLeaves] at h; obtain ⟨a1, b1⟩ := i1 (by omega); obtain ⟨a2, b2⟩ := i2 (by omega); simp [evalETerm, a1, a2, b1, b2, Mk.meet_self]
    | join u v i1 i2 => intro h; simp only [eVarLeaves] at h; obtain ⟨a1, b1⟩ := i1 (by omega); obtain ⟨a2, b2⟩ := i2 (by omega); simp [evalETerm, a1, a2, b1, b2, Mk.join_self]
  have h1 : ∀ s : ETerm n, eVarLeaves s = 1 →
      (evalETerm (embed g.rep) s = .top → evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) s = .neut) := by
    intro s; induction s with
    | var v =>
        intro _ ht; simp only [evalETerm, embed] at ht
        cases h : g.rep v <;> simp [h, embedAtom] at ht
    | neut => intro h; cases h
    | invP u ih =>
        intro h ht
        have hu : evalETerm (embed g.rep) u = .top := by cases he : evalETerm (embed g.rep) u <;> simp [evalETerm, he, Mk.invP] at ht ⊢
        simp [evalETerm, ih h hu, Mk.invP]
    | meet u v i1 i2 =>
        intro h ht; simp only [eVarLeaves] at h
        have htop_uv : evalETerm (embed g.rep) u = .top ∧ evalETerm (embed g.rep) v = .top := by
          have hmtop : ∀ a b : Mk k, Mk.meet a b = .top → a = .top ∧ b = .top := by
            intro a b hm; cases a with
            | bot => rw [Mk.meet_bot_left] at hm; cases hm
            | top => rw [Mk.meet_top_left] at hm; exact ⟨rfl, hm⟩
            | neut => cases b with
              | bot => rw [Mk.meet_bot_right] at hm; cases hm
              | top => rw [Mk.meet_top_right] at hm; cases hm
              | neut => rw [Mk.meet_self] at hm; cases hm
              | atom o s => rw [Mk.meet_ne_atoms .neut (.atom o s) trivial trivial (fun hc => by cases hc)] at hm; cases hm
            | atom o1 s1 => cases b with
              | bot => rw [Mk.meet_bot_right] at hm; cases hm
              | top => rw [Mk.meet_top_right] at hm; cases hm
              | neut => rw [Mk.meet_ne_atoms (.atom o1 s1) .neut trivial trivial (fun hc => by cases hc)] at hm; cases hm
              | atom o2 s2 =>
                  by_cases he : Mk.atom o1 s1 = .atom o2 s2
                  · rw [he, Mk.meet_self] at hm; cases hm
                  · rw [Mk.meet_ne_atoms (.atom o1 s1) (.atom o2 s2) trivial trivial he] at hm; cases hm
          exact hmtop _ _ ht
        by_cases hu0 : eVarLeaves u = 0
        · rw [(h0 u hu0).1] at htop_uv; cases htop_uv.1
        · rw [(h0 v (by omega)).1] at htop_uv; cases htop_uv.2
    | join u v i1 i2 =>
        intro h ht; simp only [eVarLeaves] at h
        by_cases hu0 : eVarLeaves u = 0
        · obtain ⟨au, bu⟩ := h0 u hu0
          -- `eval v bot` is either `bot` or `neut`!
          have hv_bot : ∀ w : ETerm n, eVarLeaves w = 1 →
              evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) w = .bot ∨
              evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) w = .neut := by
            intro w; induction w with
            | var _ => intro _; exact Or.inl rfl
            | neut => intro hw; cases hw
            | invP a iha => intro hw; rcases iha hw with h' | h' <;> simp [evalETerm, h', Mk.invP]
            | meet a b iha ihb =>
                intro hw; simp only [eVarLeaves] at hw
                by_cases ha0 : eVarLeaves a = 0
                · rcases ihb (by omega) with h' | h' <;> simp [evalETerm, (h0 a ha0).2, h', Mk.meet_bot_right, Mk.meet_self]
                · rcases iha (by omega) with h' | h' <;> simp [evalETerm, (h0 b (by omega)).2, h', Mk.meet_bot_left, Mk.meet_self]
            | join a b iha ihb =>
                intro hw; simp only [eVarLeaves] at hw
                by_cases ha0 : eVarLeaves a = 0
                · rcases ihb (by omega) with h' | h' <;> simp [evalETerm, (h0 a ha0).2, h', Mk.join_bot_right, Mk.join_self]
                · rcases iha (by omega) with h' | h' <;> simp [evalETerm, (h0 b (by omega)).2, h', Mk.join_bot_left, Mk.join_self]
          rcases hv_bot v (by omega) with h' | h' <;> simp [evalETerm, bu, h', Mk.join_bot_right, Mk.join_self]
        · obtain ⟨av, bv⟩ := h0 v (by omega)
          have hv_bot : ∀ w : ETerm n,
              evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) w = .bot ∨
              evalETerm (fun _ : Fin n => (Mk.bot : Mk k)) w = .neut := by
            intro w; induction w with
            | var _ => exact Or.inl rfl
            | neut => exact Or.inr rfl
            | invP a iha => rcases iha with h' | h' <;> simp [evalETerm, h', Mk.invP]
            | meet a b iha ihb => rcases iha with h1 | h1 <;> rcases ihb with h2 | h2 <;> simp [evalETerm, h1, h2, Mk.meet_bot_left, Mk.meet_bot_right, Mk.meet_self]
            | join a b iha ihb => rcases iha with h1 | h1 <;> rcases ihb with h2 | h2 <;> simp [evalETerm, h1, h2, Mk.join_bot_left, Mk.join_bot_right, Mk.join_self]
          rcases hv_bot u with h' | h' <;> simp [evalETerm, bv, h', Mk.join_bot_left, Mk.join_self]
  by_cases hle : eVarLeaves t = 0
  · rw [(h0 t hle).1] at htop; cases htop
  · by_cases h1e : eVarLeaves t = 1
    · rw [h1 t h1e htop] at ht0; cases ht0
    · omega

end OddFlatGuardComplexity
