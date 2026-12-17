/-
  OddFlatGuardComplexity.Detectors — Choice-free list combinators, `nuTerm`,
  `dxTerm`, `meetAll`, `joinAll`, `allPairs`, `leafCount`, and `List.countP` /
  `sumNat` arithmetic helpers.

  `nuTerm`, `dxTerm`, `meetAll`, `joinAll`, `allPairs`, `leafCount`, and
  `memDecList` match Release #24 v1.0.1 (DOI: 10.5281/zenodo.25265560).

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.Carrier

namespace OddFlatGuardComplexity

/-! ### 1. Choice-free list & arithmetic helpers -/

/-- Choice-free replacement for `Nat.div_lt_of_lt_mul`. -/
theorem nat_div_lt_of_lt_mul {a b c : Nat} (_hb : 0 < b) (h : a < b * c) : a / b < c := by
  by_cases hge : c ≤ a / b
  · exfalso
    have h1 : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have h2 : b * (a / b) + a % b = a := Nat.div_add_mod a b
    omega
  · omega

/-- Choice-free Boolean membership test on lists over any `DecidableEq` type. -/
def memDecList {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: as => decide (x = a) || memDecList x as

theorem memDecList_eq_true {α : Type} [DecidableEq α] (x : α) :
    (l : List α) → (memDecList x l = true ↔ x ∈ l)
  | [] => by simp [memDecList]
  | a :: as => by
      simp only [memDecList, Bool.or_eq_true, decide_eq_true_iff, List.mem_cons, memDecList_eq_true x as]

theorem memDecList_eq_false {α : Type} [DecidableEq α] (x : α) (l : List α) :
    memDecList x l = false ↔ x ∉ l := by
  cases h : memDecList x l with
  | false =>
      constructor
      · intro _ hm; have := (memDecList_eq_true x l).mpr hm; rw [h] at this; cases this
      · intro _; rfl
  | true =>
      constructor
      · intro hc; cases hc
      · intro hnot; exact absurd ((memDecList_eq_true x l).mp h) hnot

theorem mem_exists_fin_getElem {α : Type} {x : α} :
    (l : List α) → x ∈ l → ∃ i : Fin l.length, l[i.val] = x
  | [], h => by cases h
  | _ :: as, h => by
      cases h with
      | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      | tail _ hm =>
          obtain ⟨⟨i, hi⟩, heq⟩ := mem_exists_fin_getElem as hm
          exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, heq⟩

def sumNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => f a + sumNat f as

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat f [] = 0 := rfl

theorem sumNat_cons {α : Type} (f : α → Nat) (a : α) (as : List α) :
    sumNat f (a :: as) = f a + sumNat f as := rfl

theorem sumNat_append {α : Type} (f : α → Nat) :
    (l1 l2 : List α) → sumNat f (l1 ++ l2) = sumNat f l1 + sumNat f l2
  | [], _ => by simp [sumNat]
  | _ :: as, l2 => by simp only [List.cons_append, sumNat, sumNat_append f as l2]; omega

theorem sumNat_map {α β : Type} (g : α → β) (f : β → Nat) :
    (l : List α) → sumNat f (l.map g) = sumNat (fun a => f (g a)) l
  | [] => rfl
  | _ :: as => by simp only [List.map_cons, sumNat, sumNat_map g f as]

theorem sumNat_const {α : Type} (c : Nat) :
    (l : List α) → sumNat (fun _ => c) l = c * l.length
  | [] => rfl
  | _ :: as => by
      simp only [sumNat, List.length_cons, sumNat_const c as]
      rw [Nat.mul_succ]; omega

theorem sumNat_add {α : Type} (f g : α → Nat) :
    (l : List α) → sumNat (fun a => f a + g a) l = sumNat f l + sumNat g l
  | [] => rfl
  | _ :: as => by simp only [sumNat, sumNat_add f g as]; omega

theorem sumNat_mul_left {α : Type} (c : Nat) (f : α → Nat) :
    (l : List α) → sumNat (fun a => c * f a) l = c * sumNat f l
  | [] => by simp [sumNat]
  | a :: as => by simp only [sumNat, sumNat_mul_left c f as, Nat.mul_add]

theorem sumNat_le {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a ≤ g a) → sumNat f l ≤ sumNat g l
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      have h1 := h a (List.Mem.head _)
      have h2 := sumNat_le f g as (fun x hx => h x (List.Mem.tail _ hx))
      simp only [sumNat]; omega

theorem sumNat_congr {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a = g a) → sumNat f l = sumNat g l
  | [], _ => rfl
  | a :: as, h => by
      simp only [sumNat, h a (List.Mem.head _),
                 sumNat_congr f g as (fun x hx => h x (List.Mem.tail _ hx))]

theorem sumNat_swap {α β : Type} (f : α → β → Nat) :
    (la : List α) → (lb : List β) →
    sumNat (fun a => sumNat (f a) lb) la = sumNat (fun b => sumNat (fun a => f a b) la) lb
  | [], lb => by
      simp only [sumNat]
      induction lb with
      | nil => rfl
      | cons _ bs ih => rw [sumNat_cons, Nat.zero_add]; exact ih
  | a :: as, lb => by
      simp only [sumNat, sumNat_swap f as lb, sumNat_add]

theorem single_le_sumNat {α : Type} (f : α → Nat) {x : α} :
    (l : List α) → x ∈ l → f x ≤ sumNat f l
  | [], h => by cases h
  | _ :: as, h => by
      simp only [sumNat]
      cases h with
      | head => omega
      | tail _ hm => have := single_le_sumNat f as hm; omega

theorem sumNat_eq_zero_iff {α : Type} (f : α → Nat) :
    (l : List α) → (sumNat f l = 0 ↔ ∀ a ∈ l, f a = 0)
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | a :: as => by
      simp only [sumNat, Nat.add_eq_zero_iff, sumNat_eq_zero_iff f as]
      constructor
      · intro ⟨h1, h2⟩ x hx
        cases hx with | head => exact h1 | tail _ hm => exact h2 x hm
      · intro h; exact ⟨h a (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩

theorem sumNat_ite_eq {α : Type} [DecidableEq α] (c : α) (v : Nat) :
    (l : List α) → l.Nodup →
    sumNat (fun a => if a = c then v else 0) l = if c ∈ l then v else 0
  | [], _ => by simp [sumNat]
  | a :: as, hnd => by
      rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
      simp only [sumNat, sumNat_ite_eq c v as hnas, List.mem_cons]
      by_cases hac : a = c
      · subst hac
        have hnot : a ∉ as := fun hm => hna a hm rfl
        simp [hnot]
      · simp [hac, Ne.symm hac]

theorem sumNat_ite_pair_eq {α : Type} [DecidableEq α] (c : α) (f : α → Nat)
    (l : List α) (hnd : l.Nodup) (hc : c ∈ l) :
    sumNat (fun a => if a = c then f a else 0) l = f c := by
  have hc' : sumNat (fun a => if a = c then f a else 0) l =
             sumNat (fun a => if a = c then f c else 0) l :=
    sumNat_congr _ _ l (fun a _ => by by_cases h : a = c <;> simp [h])
  rw [hc', sumNat_ite_eq c (f c) l hnd, if_pos hc]

theorem countP_eq_sumNat {α : Type} (p : α → Bool) :
    (l : List α) → l.countP p = sumNat (fun a => if p a then 1 else 0) l
  | [] => rfl
  | a :: as => by
      cases hp : p a <;> simp [List.countP_cons, sumNat, hp, countP_eq_sumNat p as] <;> omega

theorem countP_le_of_imp {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ a ∈ l, p a = true → q a = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      have h1 := h a (List.Mem.head _)
      have h2 := countP_le_of_imp p q as (fun x hx => h x (List.Mem.tail _ hx))
      cases hp : p a <;> cases hq : q a <;> simp_all [List.countP_cons] <;> omega

theorem countP_or_add_and {α : Type} (p q : α → Bool) :
    (l : List α) →
    l.countP (fun a => p a || q a) + l.countP (fun a => p a && q a) =
    l.countP p + l.countP q
  | [] => rfl
  | a :: as => by
      have ih := countP_or_add_and p q as
      cases hp : p a <;> cases hq : q a <;> simp [List.countP_cons, hp, hq] <;> omega

theorem countP_add_not {α : Type} (p : α → Bool) :
    (l : List α) → l.countP p + l.countP (fun a => !p a) = l.length
  | [] => rfl
  | a :: as => by
      have ih := countP_add_not p as
      cases hp : p a <;> simp [List.countP_cons, hp] <;> omega

theorem countP_eq_beq {α : Type} [DecidableEq α] (c : α) (l : List α) (hnd : l.Nodup) :
    l.countP (fun a => decide (a = c)) = if c ∈ l then 1 else 0 := by
  rw [countP_eq_sumNat]
  simpa using sumNat_ite_eq c 1 l hnd

theorem countP_pos_iff_exists {α : Type} (p : α → Bool) (l : List α) :
    0 < l.countP p ↔ ∃ a ∈ l, p a = true := by
  exact List.countP_pos_iff

theorem length_filter_eq_countP {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = l.countP p := by
  induction l with
  | nil => rfl
  | cons a as ih => cases hp : p a <;> simp [List.filter_cons, List.countP_cons, hp, ih]

theorem filter_congr_mem {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.filter_cons, h x (List.Mem.head _),
                 filter_congr_mem p q xs (fun y hy => h y (List.Mem.tail _ hy))]

theorem countP_eq_zero_iff {α : Type} (p : α → Bool) :
    (l : List α) → (l.countP p = 0 ↔ ∀ a ∈ l, p a = false)
  | [] => ⟨(fun _ _ h => by cases h), fun _ => rfl⟩
  | a :: as => by
      have ih := countP_eq_zero_iff p as
      cases hp : p a
      · simp only [List.countP_cons, hp, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ⟨fun h x hx => by cases hx with | head => exact hp | tail _ hm => exact ih.mp h x hm,
               fun h => ih.mpr (fun x hx => h x (List.Mem.tail _ hx))⟩
      · simp only [List.countP_cons, hp, ite_true]
        exact ⟨fun h => absurd h (Nat.succ_ne_zero _),
               fun h => by have := h a (List.Mem.head _); rw [hp] at this; cases this⟩

theorem countP_false_eq_zero {α : Type} :
    (l : List α) → l.countP (fun _ => false) = 0
  | [] => rfl
  | _ :: as => by simp only [List.countP_cons, Bool.false_eq_true, ite_false, Nat.add_zero]; exact countP_false_eq_zero as

theorem nodup_range_cf : (m : Nat) → (List.range m).Nodup
  | 0 => List.Pairwise.nil
  | m + 1 => by
      rw [List.range_succ]
      refine List.pairwise_append.mpr ⟨nodup_range_cf m, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      cases hb with
      | head => have := List.mem_range.mp ha; omega
      | tail _ hm => cases hm

theorem all_true_or_false {α : Type} (p : α → Bool) :
    (l : List α) → (∀ a ∈ l, p a = true) ∨ ∃ a ∈ l, p a = false
  | [] => Or.inl (fun _ h => by cases h)
  | a :: as =>
      match hpa : p a with
      | false => Or.inr ⟨a, List.Mem.head _, hpa⟩
      | true =>
          match all_true_or_false p as with
          | Or.inl h => Or.inl (fun x hx => by cases hx with | head => exact hpa | tail _ hm => exact h x hm)
          | Or.inr ⟨x, hx, hpx⟩ => Or.inr ⟨x, List.Mem.tail _ hx, hpx⟩

theorem length_filter_memDecList {α : Type} [DecidableEq α] :
    (s : List α) → s.Nodup →
    (u : List α) → u.Nodup → (∀ x ∈ s, x ∈ u) →
    (u.filter (fun x => memDecList x s)).length = s.length := by
  intro s; induction s with
  | nil =>
      intro _ u _ _
      rw [length_filter_eq_countP, show (fun x : α => memDecList x []) = (fun _ => false) from rfl, countP_false_eq_zero]; rfl
  | cons a as ih =>
      intro hs u hu hsub
      rcases List.pairwise_cons.mp hs with ⟨hna, has⟩
      have hstep : ∀ l : List α, l.Nodup → a ∈ l →
          (l.filter (fun x => memDecList x (a :: as))).length =
          1 + (l.filter (fun x => memDecList x as)).length := by
        intro l hl ham; induction l with
        | nil => cases ham
        | cons y ys ihy =>
            rcases List.pairwise_cons.mp hl with ⟨hny, hys⟩
            cases ham with
            | head =>
                have hnot_in : a ∉ as := fun h => hna a h rfl
                have htail : ys.filter (fun x => memDecList x (a :: as)) =
                             ys.filter (fun x => memDecList x as) :=
                  filter_congr_mem _ _ ys (fun z hz => by
                    have hza : z ≠ a := fun h => hny z hz h.symm
                    simp [memDecList, hza])
                have h1 : memDecList a (a :: as) = true := (memDecList_eq_true a _).mpr (List.Mem.head _)
                have h2 : memDecList a as = false := (memDecList_eq_false a as).mpr hnot_in
                simp only [List.filter_cons, h1, h2, htail, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
                omega
            | tail _ ham' =>
                have hiff : memDecList y (a :: as) = memDecList y as := by
                  simp [memDecList, fun h => hny a ham' h]
                simp only [List.filter_cons, hiff]
                have ihval := ihy hys ham'
                cases memDecList y as <;> simp <;> omega
      rw [hstep u hu (hsub a (List.Mem.head _)), ih has u hu (fun x hx => hsub x (List.Mem.tail _ hx))]
      simp only [List.length_cons]; omega

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    (l : List α) → l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, hnd => by
      rcases List.pairwise_cons.mp hnd with ⟨hna, hnas⟩
      refine List.pairwise_cons.mpr ⟨?_, nodup_map_of_inj f hinj as hnas⟩
      intro y hy heq
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hna b hb (hinj a b heq)

theorem nodup_fin_length_le {k : Nat} (l : List (Fin k)) (hnd : l.Nodup) : l.length ≤ k := by
  have h1 := List.length_filter_le (fun x : Fin k => memDecList x l) (List.finRange k)
  rw [length_filter_memDecList l hnd (List.finRange k) (List.nodup_finRange k)
        (fun x _ => List.mem_finRange x), List.length_finRange] at h1
  exact h1

def allPairs {α : Type} : List α → List (α × α)
  | [] => []
  | i :: is => (is.map (fun j => (i, j))) ++ allPairs is

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_one : (m : Nat) → choose m 1 = m
  | 0 => rfl
  | m + 1 => by simp only [choose, choose_one m]; omega

theorem choose_two_mul_two : (m : Nat) → 2 * choose m 2 = m * (m - 1)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
      have ih := choose_two_mul_two (m + 1)
      have h1 : choose (m + 2) 2 = (m + 1) + choose (m + 1) 2 := by
        simp [choose, choose_one]; omega
      rw [h1]
      have : (m + 2) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by
        rw [Nat.add_mul, Nat.mul_comm m (m + 1), Nat.add_comm]
      have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1] at ih; rw [hsub2]
      omega

theorem allPairs_length {α : Type} :
    (l : List α) → (allPairs l).length = choose l.length 2
  | [] => rfl
  | _ :: ls => by
      simp only [allPairs, List.length_append, List.length_map, List.length_cons,
                 allPairs_length ls, choose, choose_one]

theorem finRange_pairwise (m : Nat) :
    (List.finRange m).Pairwise (fun u v : Fin m => u.val < v.val) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
      rw [List.finRange_succ]
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_,
        List.Pairwise.map _ (fun {u v} h => Nat.succ_lt_succ h) ih⟩
      rcases List.mem_map.mp hy with ⟨z, _, rfl⟩
      exact Nat.zero_lt_succ z.val

theorem allPairs_mem_both {α : Type} :
    (l : List α) → ∀ p ∈ allPairs l, p.1 ∈ l ∧ p.2 ∈ l
  | [], _, h => by cases h
  | _ :: us, p, h => by
      simp only [allPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, rfl⟩ | ht
      · exact ⟨List.Mem.head _, List.Mem.tail _ hv⟩
      · have ⟨h1, h2⟩ := allPairs_mem_both us p ht
        exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

theorem allPairs_lt_of_pairwise {m : Nat} {a b : Fin m} :
    (l : List (Fin m)) → l.Pairwise (fun u v => u.val < v.val) →
    (a, b) ∈ allPairs l → a.val < b.val
  | [], _, h => by cases h
  | _ :: us, hpw, h => by
      rcases List.pairwise_cons.mp hpw with ⟨hult, hus⟩
      simp only [allPairs, List.mem_append, List.mem_map] at h
      rcases h with ⟨v, hv, heq⟩ | ht
      · injection heq with h1 h2; rw [← h1, ← h2]; exact hult v hv
      · exact allPairs_lt_of_pairwise us hus ht

theorem mem_allPairs_of_lt {m : Nat} {a b : Fin m} :
    (l : List (Fin m)) → l.Pairwise (fun u v => u.val < v.val) →
    a ∈ l → b ∈ l → a.val < b.val → (a, b) ∈ allPairs l
  | [], _, ha, _, _ => by cases ha
  | _ :: us, hpw, ha, hb, hlt => by
      rcases List.pairwise_cons.mp hpw with ⟨hult, hus⟩
      simp only [allPairs, List.mem_append, List.mem_map]
      cases ha with
      | head =>
          cases hb with
          | head => exact absurd hlt (Nat.lt_irrefl _)
          | tail _ hbm => exact Or.inl ⟨b, hbm, rfl⟩
      | tail _ ham =>
          cases hb with
          | head => exact absurd hlt (Nat.lt_asymm (hult a ham))
          | tail _ hbm => exact Or.inr (mem_allPairs_of_lt us hus ham hbm hlt)

theorem allPairs_nodup_of_pairwise {m : Nat} :
    (l : List (Fin m)) → l.Pairwise (fun u v => u.val < v.val) → (allPairs l).Nodup
  | [], _ => List.Pairwise.nil
  | u :: us, hpw => by
      rcases List.pairwise_cons.mp hpw with ⟨hult, hus⟩
      refine List.pairwise_append.mpr ⟨?_, allPairs_nodup_of_pairwise us hus, ?_⟩
      · exact nodup_map_of_inj (fun v => (u, v)) (fun _ _ h => by injection h) us
          (hus.imp fun h heq => by subst heq; exact Nat.lt_irrefl _ h)
      · intro p hp q hq heq
        subst heq
        rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
        have h1 := (allPairs_mem_both us (u, v) hq).1
        exact Nat.lt_irrefl _ (hult u h1)

/-! ### 2. Clone-term constructors and leaf count -/

def litTerm {n : Nat} (i : Fin n) (flip : Bool) : CloneTerm n :=
  if flip then .invP (.var i) else .var i

def nuTerm {n : Nat} (z : CloneTerm n) : CloneTerm n :=
  .join z (.invP z)

def dxTerm {n : Nat} (u v : CloneTerm n) : CloneTerm n :=
  .meet (.meet (.join u v) (.join u (.invP v)))
        (.meet (.join (.invP u) v) (.join (.invP u) (.invP v)))

def meetAll {n : Nat} : CloneTerm n → List (CloneTerm n) → CloneTerm n
  | hd, [] => hd
  | hd, t :: ts => .meet hd (meetAll t ts)

def joinAll {n : Nat} : CloneTerm n → List (CloneTerm n) → CloneTerm n
  | hd, [] => hd
  | hd, t :: ts => .join hd (joinAll t ts)

/-- Raw variable-leaf count (unary `invP` contributes 0). -/
def leafCount {n : Nat} : CloneTerm n → Nat
  | .var _ => 1
  | .invP t => leafCount t
  | .meet t1 t2 => leafCount t1 + leafCount t2
  | .join t1 t2 => leafCount t1 + leafCount t2

theorem leafCount_litTerm {n : Nat} (i : Fin n) (f : Bool) : leafCount (litTerm i f) = 1 := by
  cases f <;> rfl

theorem evalTerm_litTerm {k n : Nat} (x : Fin n → Mk k) (i : Fin n) (f : Bool) :
    evalTerm x (litTerm i f) = Mk.invPBool f (x i) := by
  cases f <;> rfl

theorem leafCount_nuTerm {n : Nat} (z : CloneTerm n) : leafCount (nuTerm z) = 2 * leafCount z := by
  simp only [nuTerm, leafCount]; omega

theorem leafCount_dxTerm {n : Nat} (u v : CloneTerm n) :
    leafCount (dxTerm u v) = 4 * leafCount u + 4 * leafCount v := by
  simp only [dxTerm, leafCount]; omega

theorem leafCount_meetAll {n : Nat} :
    (hd : CloneTerm n) → (tl : List (CloneTerm n)) →
    leafCount (meetAll hd tl) = leafCount hd + sumNat leafCount tl
  | _, [] => by simp [meetAll, sumNat]
  | _, t :: ts => by simp only [meetAll, leafCount, sumNat, leafCount_meetAll t ts, Nat.add_assoc]

theorem leafCount_pos {n : Nat} : (t : CloneTerm n) → 1 ≤ leafCount t
  | .var _ => Nat.le_refl 1
  | .invP t => leafCount_pos t
  | .meet t _ => Nat.le_trans (leafCount_pos t) (Nat.le_add_right _ _)
  | .join t _ => Nat.le_trans (leafCount_pos t) (Nat.le_add_right _ _)

/-- Clean meet evaluation over a list of conjuncts, classifying all outputs in `M_k`. -/
theorem evalTerm_meetAll_top {k n : Nat} (x : Fin n → Mk k) :
    (hd : CloneTerm n) → (tl : List (CloneTerm n)) →
    (evalTerm x (meetAll hd tl) = .top ↔
      evalTerm x hd = .top ∧ ∀ t ∈ tl, evalTerm x t = .top)
  | _, [] => ⟨fun h => ⟨h, fun _ hm => by cases hm⟩, fun ⟨h, _⟩ => h⟩
  | hd, t :: ts => by
      change Mk.meet (evalTerm x hd) (evalTerm x (meetAll t ts)) = .top ↔ _
      rw [Mk.meet_eq_top_iff, evalTerm_meetAll_top x t ts]
      constructor
      · intro ⟨hh, ht, hts⟩
        refine ⟨hh, fun u hu => ?_⟩
        cases hu with | head => exact ht | tail _ hm => exact hts u hm
      · intro ⟨hh, hall⟩
        exact ⟨hh, hall t (List.Mem.head _), fun u hu => hall u (List.Mem.tail _ hu)⟩

theorem evalTerm_meetAll_eq_const {k n : Nat} (x : Fin n → Mk k) (c : Mk k) :
    (hd : CloneTerm n) → (tl : List (CloneTerm n)) →
    evalTerm x hd = c → (∀ t ∈ tl, evalTerm x t = c) →
    evalTerm x (meetAll hd tl) = c
  | _, [], h, _ => h
  | _, t :: ts, hh, ht => by
      change Mk.meet _ _ = c
      rw [hh, evalTerm_meetAll_eq_const x c t ts (ht t (List.Mem.head _))
            (fun u hu => ht u (List.Mem.tail _ hu)), Mk.meet_self]

theorem evalTerm_meetAll_le {k n : Nat} (x : Fin n → Mk k) (c : Mk k)
    (hc : Mk.isCarrierAtom c ∨ c = .bot) :
    (hd : CloneTerm n) → (tl : List (CloneTerm n)) →
    (evalTerm x hd = c ∨ ∃ t ∈ tl, evalTerm x t = c) →
    evalTerm x (meetAll hd tl) = c ∨ evalTerm x (meetAll hd tl) = .bot := by
  have step : ∀ a b : Mk k, (a = c ∨ a = .bot) → (Mk.meet a b = c ∨ Mk.meet a b = .bot) := by
    intro a b ha
    rcases ha with rfl | rfl
    · unfold Mk.meet
      by_cases hct : a = .top
      · rcases hc with hca | hcb <;> rw [hct] at * <;> cases ‹_›
      · by_cases hbt : b = .top
        · simp [hct, hbt]
        · by_cases hcb : a = b <;> simp [hct, hbt, hcb]
    · exact Or.inr (Mk.meet_bot_left b)
  intro hd tl hor
  induction tl generalizing hd with
  | nil =>
      rcases hor with h | ⟨_, hm, _⟩
      · exact Or.inl h
      · cases hm
  | cons t ts ih =>
      change Mk.meet _ _ = c ∨ Mk.meet _ _ = .bot
      rcases hor with hh | ⟨u, hu, huc⟩
      · exact step _ _ (Or.inl hh)
      · have hsub : evalTerm x t = c ∨ ∃ w ∈ ts, evalTerm x w = c := by
          cases hu with | head => exact Or.inl huc | tail _ hm => exact Or.inr ⟨u, hm, huc⟩
        rw [Mk.meet_comm]
        exact step _ _ (ih t hsub)

theorem evalTerm_meetAll_bot {k n : Nat} (x : Fin n → Mk k)
    (hd : CloneTerm n) (tl : List (CloneTerm n))
    (h : evalTerm x hd = .bot ∨ ∃ t ∈ tl, evalTerm x t = .bot) :
    evalTerm x (meetAll hd tl) = .bot := by
  rcases evalTerm_meetAll_le x .bot (Or.inr rfl) hd tl h with h1 | h1 <;> exact h1

theorem evalTerm_meetAll_bot_of_two_atoms {k n : Nat} (x : Fin n → Mk k)
    {c1 c2 : Mk k} (h1 : Mk.isCarrierAtom c1) (h2 : Mk.isCarrierAtom c2) (hne : c1 ≠ c2)
    (hd : CloneTerm n) (tl : List (CloneTerm n))
    (hm1 : evalTerm x hd = c1 ∨ ∃ t ∈ tl, evalTerm x t = c1)
    (hm2 : evalTerm x hd = c2 ∨ ∃ t ∈ tl, evalTerm x t = c2) :
    evalTerm x (meetAll hd tl) = .bot := by
  rcases evalTerm_meetAll_le x c1 (Or.inl h1) hd tl hm1 with e1 | hb
  · rcases evalTerm_meetAll_le x c2 (Or.inl h2) hd tl hm2 with e2 | hb
    · exact absurd (e1.symm.trans e2) hne
    · exact hb
  · exact hb

/-- Evaluate a `dxTerm` on carrier atoms. -/
theorem eval_dxTerm_atoms {k n : Nat} (x : Fin n → Mk k) (u v : CloneTerm n) :
    (evalTerm x u = .neut → evalTerm x v = .neut → evalTerm x (dxTerm u v) = .neut) ∧
    (∀ o1 s1 o2 s2, evalTerm x u = .atom o1 s1 → evalTerm x v = .atom o2 s2 →
      (o1 ≠ o2 → evalTerm x (dxTerm u v) = .top) ∧
      (o1 = o2 → evalTerm x (dxTerm u v) = .bot)) ∧
    (evalTerm x u = .neut → Mk.isNonFixed (evalTerm x v) → evalTerm x (dxTerm u v) = .top) ∧
    (Mk.isNonFixed (evalTerm x u) → evalTerm x v = .neut → evalTerm x (dxTerm u v) = .top) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hu hv; simp [dxTerm, evalTerm, hu, hv, Mk.invP, Mk.join_self, Mk.meet_self]
  · intro o1 s1 o2 s2 hu hv
    simp only [dxTerm, evalTerm, hu, hv, Mk.invP]
    constructor
    · intro hne
      have j : ∀ b1 b2 : Bool, Mk.join (Mk.atom o1 b1) (Mk.atom o2 b2) = .top := fun b1 b2 =>
        Mk.join_ne_atoms _ _ trivial trivial (fun h => hne (by injection h))
      rw [j, j, j, j, Mk.meet_self, Mk.meet_self]
    · intro heq; subst heq
      cases s1 <;> cases s2 <;>
        simp [Mk.join, Mk.meet]
  · intro hu hv
    cases hve : evalTerm x v with
    | bot | top | neut => rw [hve] at hv; cases hv
    | atom o s =>
        simp only [dxTerm, evalTerm, hu, hve, Mk.invP]
        have j : ∀ b : Bool, Mk.join (.neut : Mk k) (.atom o b) = .top := fun _ =>
          Mk.join_ne_atoms _ _ trivial trivial (fun h => by cases h)
        rw [j, j, Mk.meet_self, Mk.meet_self]
  · intro hu hv
    cases hue : evalTerm x u with
    | bot | top | neut => rw [hue] at hu; cases hu
    | atom o s =>
        simp only [dxTerm, evalTerm, hue, hv, Mk.invP]
        have j : ∀ b : Bool, Mk.join (.atom o b) (.neut : Mk k) = .top := fun _ =>
          Mk.join_ne_atoms _ _ trivial trivial (fun h => by cases h)
        rw [j, j, Mk.meet_self, Mk.meet_self]

/-- Evaluate a `dxTerm` when `u, v` are in `R_k`: output is `.top` iff distinct orbits or one `e` and one non-fixed. -/
theorem eval_litConj_atoms {k n : Nat} (x : Fin n → Mk k)
    (lits : List (CloneTerm n)) (ha : ∀ t ∈ lits, Mk.isCarrierAtom (evalTerm x t)) :
    ∀ hd tl, lits = hd :: tl →
    (∀ c, Mk.isCarrierAtom c → evalTerm x (meetAll hd tl) = c → ∀ t ∈ lits, evalTerm x t = c) := by
  intro hd tl heq c hc
  subst heq
  induction tl generalizing hd with
  | nil =>
      intro hval t ht; cases ht with | head => exact hval | tail _ hm => cases hm
  | cons u us ih =>
      intro hval
      change Mk.meet (evalTerm x hd) (evalTerm x (meetAll u us)) = c at hval
      have hhd_a := ha hd (List.Mem.head _)
      have hhd_nt : evalTerm x hd ≠ .top := by
        cases h : evalTerm x hd with | top => rw [h] at hhd_a; cases hhd_a | _ => intro hc'; cases hc'
      have hc_nb : c ≠ .bot := by
        cases c with | bot => cases hc | _ => intro hc'; cases hc'
      have htail_nt : ∀ (a : CloneTerm n) (l : List (CloneTerm n)),
          (∀ w ∈ a :: l, Mk.isCarrierAtom (evalTerm x w)) →
          Mk.isCarrierAtom (evalTerm x (meetAll a l)) ∨ evalTerm x (meetAll a l) = .bot := by
        intro a l; induction l generalizing a with
        | nil => intro h; exact Or.inl (h a (List.Mem.head _))
        | cons b bs ihb =>
            intro h
            have hb := ihb b (fun w hw => h w (List.Mem.tail _ hw))
            have ha' := h a (List.Mem.head _)
            change Mk.isCarrierAtom (Mk.meet _ _) ∨ Mk.meet _ _ = .bot
            rcases hb with hba | hbb
            · by_cases he : evalTerm x a = evalTerm x (meetAll b bs)
              · left; rw [he, Mk.meet_self]; exact hba
              · right; exact Mk.meet_ne_atoms _ _ ha' hba he
            · right; rw [hbb]; exact Mk.meet_bot_right _
      have hu_a := fun w hw => ha w (List.Mem.tail _ hw)
      rcases htail_nt u us hu_a with hta | htb
      · have he : evalTerm x hd = evalTerm x (meetAll u us) := by
          by_cases he' : evalTerm x hd = evalTerm x (meetAll u us)
          · exact he'
          · rw [Mk.meet_ne_atoms _ _ hhd_a hta he'] at hval; exact absurd hval.symm hc_nb
        rw [he, Mk.meet_self] at hval
        intro t ht
        cases ht with
        | head => exact he.trans hval
        | tail _ hm => exact ih u hu_a hval t hm
      · rw [htb, Mk.meet_bot_right] at hval; exact absurd hval.symm hc_nb

/-- Evaluate `meetAll` of carrier-atom terms: either all equal some atom `c` (returning `c`), or `.bot`. -/
theorem eval_meetAll_atoms_or_bot {k n : Nat} (x : Fin n → Mk k) :
    (hd : CloneTerm n) → (tl : List (CloneTerm n)) →
    Mk.isCarrierAtom (evalTerm x hd) →
    (∀ t ∈ tl, Mk.isCarrierAtom (evalTerm x t)) →
    Mk.isCarrierAtom (evalTerm x (meetAll hd tl)) ∨ evalTerm x (meetAll hd tl) = .bot
  | hd, [], hh, _ => Or.inl hh
  | hd, t :: ts, hh, ht => by
      change Mk.isCarrierAtom (Mk.meet _ _) ∨ Mk.meet _ _ = .bot
      rcases eval_meetAll_atoms_or_bot x t ts (ht t (List.Mem.head _))
              (fun u hu => ht u (List.Mem.tail _ hu)) with ha | hb
      · by_cases he : evalTerm x hd = evalTerm x (meetAll t ts)
        · left; rw [he, Mk.meet_self]; exact ha
        · right; exact Mk.meet_ne_atoms _ _ hh ha he
      · right; rw [hb]; exact Mk.meet_bot_right _

end OddFlatGuardComplexity