/-
  OddFlatGuardComplexity.Carrier — Odd flat carriers M_k, constant-free clone
  syntax `CloneTerm n`, atom words `Word k n`, standing clone identities, and
  the undirected Hasse-graph metric `hasseDist` with subadditivity.

  Core definitions (`Mk`, `CloneTerm`, `evalTerm`, `RAtom`, `embedAtom`,
  `invPRAtom`, `Word`, `embed`, `hasseDist`) match Release #24 v1.0.1
  (DOI: 10.5281/zenodo.25265560) verbatim.

  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

namespace OddFlatGuardComplexity

/-! ### 1. Odd flat carrier M_k and flat-lattice algebra -/

inductive Mk (k : Nat) where
  | bot  : Mk k
  | top  : Mk k
  | neut : Mk k
  | atom : Fin k → Bool → Mk k
  deriving DecidableEq

namespace Mk

def invP {k : Nat} : Mk k → Mk k
  | .bot      => .bot
  | .top      => .top
  | .neut     => .neut
  | .atom j b => .atom j (!b)

def invPBool {k : Nat} (flip : Bool) (u : Mk k) : Mk k :=
  if flip then invP u else u

def meet {k : Nat} (u v : Mk k) : Mk k :=
  if u = .top then v
  else if v = .top then u
  else if u = v then u
  else .bot

def join {k : Nat} (u v : Mk k) : Mk k :=
  if u = .bot then v
  else if v = .bot then u
  else if u = v then u
  else .top

def isNonFixed {k : Nat} : Mk k → Prop
  | .atom _ _ => True
  | _         => False

def isCarrierAtom {k : Nat} : Mk k → Prop
  | .neut     => True
  | .atom _ _ => True
  | _         => False

def isNonFixedBool {k : Nat} : Mk k → Bool
  | .atom _ _ => true
  | _         => false

def isCarrierAtomBool {k : Nat} : Mk k → Bool
  | .neut     => true
  | .atom _ _ => true
  | _         => false

/-- Even subcarrier `M_k \ {e}`: all elements except the fixed atom `e`. -/
def InEven {k : Nat} (u : Mk k) : Prop :=
  u ≠ .neut

/-- Upward-closed filter `↑c = {c, ⊤}` for a carrier element `c`. -/
def inUp {k : Nat} (c u : Mk k) : Bool :=
  decide (u = c) || decide (u = .top)

theorem isNonFixed_iff_bool {k : Nat} (u : Mk k) :
    isNonFixed u ↔ isNonFixedBool u = true := by
  cases u <;> simp [isNonFixed, isNonFixedBool]

theorem isCarrierAtom_iff_bool {k : Nat} (u : Mk k) :
    isCarrierAtom u ↔ isCarrierAtomBool u = true := by
  cases u <;> simp [isCarrierAtom, isCarrierAtomBool]

instance instDecIsNonFixed {k : Nat} (u : Mk k) : Decidable (isNonFixed u) :=
  match u with
  | .atom _ _ => isTrue trivial
  | .bot      => isFalse (fun h => h)
  | .top      => isFalse (fun h => h)
  | .neut     => isFalse (fun h => h)

instance instDecIsCarrierAtom {k : Nat} (u : Mk k) : Decidable (isCarrierAtom u) :=
  match u with
  | .neut     => isTrue trivial
  | .atom _ _ => isTrue trivial
  | .bot      => isFalse (fun h => h)
  | .top      => isFalse (fun h => h)

theorem invP_invP {k : Nat} (u : Mk k) : invP (invP u) = u := by
  cases u with
  | bot | top | neut => rfl
  | atom _ b => cases b <;> rfl

theorem invP_inj {k : Nat} {a b : Mk k} (h : invP a = invP b) : a = b := by
  have h2 := congrArg invP h
  rw [invP_invP, invP_invP] at h2
  exact h2

theorem invPBool_invPBool {k : Nat} (b1 b2 : Bool) (u : Mk k) :
    invPBool b1 (invPBool b2 u) = invPBool (xor b1 b2) u := by
  cases b1 <;> cases b2 <;> simp [invPBool, invP_invP]

theorem invPBool_atom {k : Nat} (f s : Bool) (j : Fin k) :
    invPBool f (.atom j s) = .atom j (xor f s) := by
  cases f <;> cases s <;> rfl

theorem invPBool_neut {k : Nat} (f : Bool) : invPBool f (.neut : Mk k) = .neut := by
  cases f <;> rfl

theorem invPBool_bot {k : Nat} (f : Bool) : invPBool f (.bot : Mk k) = .bot := by
  cases f <;> rfl

theorem invPBool_top {k : Nat} (f : Bool) : invPBool f (.top : Mk k) = .top := by
  cases f <;> rfl

theorem invP_ne_self_of_nonFixed {k : Nat} (u : Mk k) (hu : isNonFixed u) : invP u ≠ u := by
  cases u with
  | bot | top | neut => cases hu
  | atom _ b => intro h; cases b <;> simp [invP] at h

theorem isCarrierAtom_of_nonFixed {k : Nat} {u : Mk k} (hu : isNonFixed u) : isCarrierAtom u := by
  cases u with
  | atom _ _ => trivial
  | _ => cases hu

theorem isNonFixed_invP {k : Nat} {u : Mk k} (hu : isNonFixed u) : isNonFixed (invP u) := by
  cases u with
  | atom _ _ => trivial
  | _ => cases hu

theorem isCarrierAtom_invP_iff {k : Nat} (u : Mk k) :
    isCarrierAtom (invP u) ↔ isCarrierAtom u := by
  cases u <;> simp [invP, isCarrierAtom]

theorem meet_top_left {k : Nat} (v : Mk k) : meet .top v = v := by simp [meet]

theorem meet_top_right {k : Nat} (u : Mk k) : meet u .top = u := by
  unfold meet; by_cases h : u = .top <;> simp [h]

theorem meet_bot_left {k : Nat} (v : Mk k) : meet .bot v = .bot := by
  unfold meet
  by_cases hv : v = .top
  · subst hv; simp
  · by_cases hbot : (.bot : Mk k) = v
    · simp [← hbot]
    · simp [hv, hbot]

theorem meet_bot_right {k : Nat} (u : Mk k) : meet u .bot = .bot := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; simp
  · by_cases hbot : u = .bot
    · subst hbot; simp
    · simp [hu, hbot]

theorem meet_self {k : Nat} (u : Mk k) : meet u u = u := by
  unfold meet; by_cases h : u = .top <;> simp [h]

theorem meet_comm {k : Nat} (u v : Mk k) : meet u v = meet v u := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; by_cases hv : v = .top <;> simp [hv]
  · by_cases hv : v = .top
    · subst hv; simp [hu]
    · by_cases huv : u = v
      · subst huv; simp [hu]
      · simp [hu, hv, huv, Ne.symm huv]

theorem meet_assoc {k : Nat} (u v w : Mk k) : meet (meet u v) w = meet u (meet v w) := by
  unfold meet
  by_cases hu : u = .top
  · subst hu; simp
  · by_cases hv : v = .top
    · subst hv; simp [hu]
    · by_cases hw : w = .top
      · subst hw; by_cases huv : u = v <;> simp [hu, hv, huv]
      · by_cases huv : u = v
        · subst huv; by_cases huw : u = w
          · subst huw; simp [hu]
          · simp [hu, hw, huw, eq_comm]
        · by_cases hvw : v = w
          · subst hvw; simp [hu, hv, huv]
          · simp [hu, hv, hw, huv, hvw, eq_comm]

theorem join_bot_left {k : Nat} (v : Mk k) : join .bot v = v := by simp [join]

theorem join_bot_right {k : Nat} (u : Mk k) : join u .bot = u := by
  unfold join; by_cases h : u = .bot <;> simp [h]

theorem join_top_left {k : Nat} (v : Mk k) : join .top v = .top := by
  unfold join
  by_cases hv : v = .bot
  · subst hv; simp
  · by_cases htop : (.top : Mk k) = v
    · simp [← htop]
    · simp [hv, htop]

theorem join_top_right {k : Nat} (u : Mk k) : join u .top = .top := by
  unfold join
  by_cases hu : u = .bot
  · subst hu; simp
  · by_cases htop : u = .top
    · subst htop; simp
    · simp [hu, htop]

theorem join_self {k : Nat} (u : Mk k) : join u u = u := by
  unfold join; by_cases h : u = .bot <;> simp [h]

theorem join_comm {k : Nat} (u v : Mk k) : join u v = join v u := by
  unfold join
  by_cases hu : u = .bot
  · subst hu; by_cases hv : v = .bot <;> simp [hv]
  · by_cases hv : v = .bot
    · subst hv; simp [hu]
    · by_cases huv : u = v
      · subst huv; simp [hu]
      · simp [hu, hv, huv, Ne.symm huv]

theorem join_meet_absorb {k : Nat} (u v : Mk k) : join u (meet u v) = u := by
  unfold meet join
  by_cases hu : u = .top
  · subst hu; by_cases hv : v = .bot <;> simp [hv]
  · by_cases hv : v = .top
    · subst hv; by_cases hub : u = .bot <;> simp [hub]
    · by_cases huv : u = v
      · subst huv; by_cases hub : u = .bot <;> simp [hub]
      · by_cases hub : u = .bot <;> simp [hu, hv, huv, hub]

theorem meet_ne_atoms {k : Nat} (u v : Mk k)
    (hu : isCarrierAtom u) (hv : isCarrierAtom v) (hne : u ≠ v) :
    meet u v = .bot := by
  have hut : u ≠ .top := by cases u with | top => cases hu | _ => intro h; cases h
  have hvt : v ≠ .top := by cases v with | top => cases hv | _ => intro h; cases h
  simp [meet, hut, hvt, hne]

theorem join_ne_atoms {k : Nat} (u v : Mk k)
    (hu : isCarrierAtom u) (hv : isCarrierAtom v) (hne : u ≠ v) :
    join u v = .top := by
  have hub : u ≠ .bot := by cases u with | bot => cases hu | _ => intro h; cases h
  have hvb : v ≠ .bot := by cases v with | bot => cases hv | _ => intro h; cases h
  simp [join, hub, hvb, hne]

theorem invP_meet {k : Nat} (u v : Mk k) : invP (meet u v) = meet (invP u) (invP v) := by
  have htop : ∀ w : Mk k, invP w = .top ↔ w = .top := by intro w; cases w <;> simp [invP]
  unfold meet
  by_cases hu : u = .top
  · subst hu; simp [invP]
  · by_cases hv : v = .top
    · subst hv; simp [invP, hu]
    · by_cases huv : u = v
      · subst huv; simp [htop, hu]
      · have hne : invP u ≠ invP v := fun h => huv (invP_inj h)
        have hut : invP u ≠ .top := fun h => hu ((htop u).mp h)
        have hvt : invP v ≠ .top := fun h => hv ((htop v).mp h)
        simp only [hu, hv, huv, hut, hvt, hne, ite_false]; rfl

theorem invP_join {k : Nat} (u v : Mk k) : invP (join u v) = join (invP u) (invP v) := by
  have hbot : ∀ w : Mk k, invP w = .bot ↔ w = .bot := by intro w; cases w <;> simp [invP]
  unfold join
  by_cases hu : u = .bot
  · subst hu; simp [invP]
  · by_cases hv : v = .bot
    · subst hv; simp [invP, hu]
    · by_cases huv : u = v
      · subst huv; simp [hbot, hu]
      · have hne : invP u ≠ invP v := fun h => huv (invP_inj h)
        have hub : invP u ≠ .bot := fun h => hu ((hbot u).mp h)
        have hvb : invP v ≠ .bot := fun h => hv ((hbot v).mp h)
        simp only [hu, hv, huv, hub, hvb, hne, ite_false]; rfl

theorem invPBool_meet {k : Nat} (f : Bool) (u v : Mk k) :
    invPBool f (meet u v) = meet (invPBool f u) (invPBool f v) := by
  cases f <;> simp [invPBool, invP_meet]

theorem invPBool_join {k : Nat} (f : Bool) (u v : Mk k) :
    invPBool f (join u v) = join (invPBool f u) (invPBool f v) := by
  cases f <;> simp [invPBool, invP_join]

theorem meet_eq_top_iff {k : Nat} (u v : Mk k) :
    meet u v = .top ↔ u = .top ∧ v = .top := by
  constructor
  · intro h; unfold meet at h
    by_cases hu : u = .top
    · simp only [hu, ite_true] at h; exact ⟨hu, h⟩
    · by_cases hv : v = .top
      · simp only [hu, hv, ite_true, ite_false] at h
      · by_cases huv : u = v
        · simp only [hv, huv, ite_true, ite_false] at h
        · simp only [hu, hv, huv, ite_false] at h; cases h
  · intro ⟨hu, hv⟩; rw [hu, hv]; rfl

theorem join_eq_bot_iff {k : Nat} (u v : Mk k) :
    join u v = .bot ↔ u = .bot ∧ v = .bot := by
  constructor
  · intro h; unfold join at h
    by_cases hu : u = .bot
    · simp only [hu, ite_true] at h; exact ⟨hu, h⟩
    · by_cases hv : v = .bot
      · simp only [hu, hv, ite_true, ite_false] at h
      · by_cases huv : u = v
        · simp only [hv, huv, ite_true, ite_false] at h
        · simp only [hu, hv, huv, ite_false] at h; cases h
  · intro ⟨hu, hv⟩; rw [hu, hv]; rfl

theorem meet_atom_cases {k : Nat} (u v : Mk k) (h : isCarrierAtom (meet u v)) :
    meet u v = u ∨ meet u v = v := by
  unfold meet at h ⊢
  by_cases hu : u = .top
  · simp [hu]
  · by_cases hv : v = .top
    · simp [hu, hv]
    · by_cases huv : u = v
      · simp [hv, huv]
      · simp only [hu, hv, huv, ite_false] at h; cases h

theorem join_atom_cases {k : Nat} (u v : Mk k) (h : isCarrierAtom (join u v)) :
    join u v = u ∨ join u v = v := by
  unfold join at h ⊢
  by_cases hu : u = .bot
  · simp [hu]
  · by_cases hv : v = .bot
    · simp [hu, hv]
    · by_cases huv : u = v
      · simp [hv, huv]
      · simp only [hu, hv, huv, ite_false] at h; cases h

theorem inUp_meet {k : Nat} (c p q : Mk k) (hc : isCarrierAtom c) :
    inUp c (meet p q) = (inUp c p && inUp c q) := by
  have hcb : c ≠ .bot := by cases c with | bot => cases hc | _ => intro h; cases h
  have hct : c ≠ .top := by cases c with | top => cases hc | _ => intro h; cases h
  unfold inUp meet
  by_cases hp : p = .top
  · subst hp; simp
  · by_cases hq : q = .top
    · subst hq; simp [hp]
    · by_cases hpq : p = q
      · subst hpq; simp [hp]
      · simp only [hp, hq, hpq, ite_false]
        by_cases hpc : p = c
        · subst hpc; simp [Ne.symm hpq, hcb.symm]
        · simp [hpc, hcb.symm]

theorem inUp_join_of_left {k : Nat} (c p q : Mk k) (hc : isCarrierAtom c)
    (hp : inUp c p = true) : inUp c (join p q) = true := by
  have hcb : c ≠ .bot := by cases c with | bot => cases hc | _ => intro h; cases h
  unfold inUp at hp ⊢
  simp only [Bool.or_eq_true, decide_eq_true_iff] at hp ⊢
  rcases hp with rfl | rfl
  · unfold join; simp only [hcb, ite_false]
    by_cases hq : q = .bot
    · simp [hq]
    · by_cases hpq : p = q <;> simp [hq, hpq]
  · exact Or.inr (join_top_left q)

theorem inUp_join_of_right {k : Nat} (c p q : Mk k) (hc : isCarrierAtom c)
    (hq : inUp c q = true) : inUp c (join p q) = true := by
  rw [join_comm]; exact inUp_join_of_left c q p hc hq

theorem inUp_join_false {k : Nat} {c p q : Mk k} (hc : isCarrierAtom c)
    (h : inUp c (join p q) = false) : inUp c p = false ∧ inUp c q = false := by
  constructor
  · cases hp : inUp c p
    · rfl
    · rw [inUp_join_of_left c p q hc hp] at h; cases h
  · cases hq : inUp c q
    · rfl
    · rw [inUp_join_of_right c p q hc hq] at h; cases h

theorem even_subcarrier_closed {k : Nat} (u v : Mk k)
    (hu : InEven u) (hv : InEven v) :
    InEven (invP u) ∧ InEven (meet u v) ∧ InEven (join u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases u with
    | neut => exact hu rfl
    | bot | top | atom _ _ => simp [invP] at h
  · intro hm
    have hca : isCarrierAtom (meet u v) := by rw [hm]; trivial
    rcases meet_atom_cases u v hca with h1 | h2
    · exact hu (h1.symm.trans hm)
    · exact hv (h2.symm.trans hm)
  · intro hj
    have hca : isCarrierAtom (join u v) := by rw [hj]; trivial
    rcases join_atom_cases u v hca with h1 | h2
    · exact hu (h1.symm.trans hj)
    · exact hv (h2.symm.trans hj)

end Mk

/-! ### 2. Clone syntax and atom domain -/

inductive CloneTerm (n : Nat) where
  | var  : Fin n → CloneTerm n
  | invP : CloneTerm n → CloneTerm n
  | meet : CloneTerm n → CloneTerm n → CloneTerm n
  | join : CloneTerm n → CloneTerm n → CloneTerm n
  deriving DecidableEq

def evalTerm {k n : Nat} (x : Fin n → Mk k) : CloneTerm n → Mk k
  | .var i    => x i
  | .invP t   => Mk.invP (evalTerm x t)
  | .meet t u => Mk.meet (evalTerm x t) (evalTerm x u)
  | .join t u => Mk.join (evalTerm x t) (evalTerm x u)

/-- Atom type `R_k = A_{nf,k} ⊔ {e}`, with `none` representing the fixed atom `e`. -/
abbrev RAtom (k : Nat) := Option (Fin k × Bool)

def embedAtom {k : Nat} : RAtom k → Mk k
  | none        => .neut
  | some (j, b) => .atom j b

def invPRAtom {k : Nat} : RAtom k → RAtom k
  | none        => none
  | some (j, b) => some (j, !b)

def invPRAtomBool {k : Nat} (flip : Bool) (a : RAtom k) : RAtom k :=
  if flip then invPRAtom a else a

theorem embedAtom_inj {k : Nat} {a b : RAtom k} (h : embedAtom a = embedAtom b) : a = b := by
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some _ => cases h
  | some jb1 =>
      cases b with
      | none => cases h
      | some jb2 =>
          cases jb1; cases jb2
          injection h with h1 h2
          rw [h1, h2]

theorem embedAtom_isCarrierAtom {k : Nat} (a : RAtom k) : Mk.isCarrierAtom (embedAtom a) := by
  cases a with
  | none => trivial
  | some jb => cases jb; trivial

theorem embedAtom_invP {k : Nat} (a : RAtom k) :
    embedAtom (invPRAtom a) = Mk.invP (embedAtom a) := by
  cases a with
  | none => rfl
  | some jb => cases jb; rfl

theorem embedAtom_invPBool {k : Nat} (f : Bool) (a : RAtom k) :
    embedAtom (invPRAtomBool f a) = Mk.invPBool f (embedAtom a) := by
  cases f <;> simp [invPRAtomBool, Mk.invPBool, embedAtom_invP]

abbrev Word (k n : Nat) := Fin n → RAtom k

def embed {k n : Nat} (x : Word k n) : Fin n → Mk k :=
  fun i => embedAtom (x i)

/-! ### 3. Standing syntactic induction theorems -/

theorem t0_safety_all_terms {k n : Nat} (t : CloneTerm n) :
    evalTerm (fun _ : Fin n => (Mk.bot : Mk k)) t = .bot := by
  induction t with
  | var _ => rfl
  | invP _ ih => simp [evalTerm, ih, Mk.invP]
  | meet _ _ ih1 ih2 => simp [evalTerm, ih1, ih2, Mk.meet_bot_left]
  | join _ _ ih1 ih2 => simp [evalTerm, ih1, ih2, Mk.join_bot_left]

theorem eval_all_neut {k n : Nat} (t : CloneTerm n) :
    evalTerm (fun _ : Fin n => (Mk.neut : Mk k)) t = .neut := by
  induction t with
  | var _ => rfl
  | invP _ ih => simp [evalTerm, ih, Mk.invP]
  | meet _ _ ih1 ih2 => simp [evalTerm, ih1, ih2, Mk.meet_self]
  | join _ _ ih1 ih2 => simp [evalTerm, ih1, ih2, Mk.join_self]

theorem eval_all_top {k n : Nat} (t : CloneTerm n) :
    evalTerm (fun _ : Fin n => (Mk.top : Mk k)) t = .top := by
  induction t with
  | var _ => rfl
  | invP _ ih => simp [evalTerm, ih, Mk.invP]
  | meet _ _ ih1 ih2 => simp [evalTerm, ih1, ih2, Mk.meet_top_left]
  | join _ _ ih1 ih2 => simp [evalTerm, ih1, ih2, Mk.join_top_left]

theorem eval_even_subcarrier {k n : Nat} (x : Fin n → Mk k)
    (hx : ∀ i, Mk.InEven (x i)) (t : CloneTerm n) :
    Mk.InEven (evalTerm x t) := by
  induction t with
  | var i => exact hx i
  | invP _ ih => exact (Mk.even_subcarrier_closed _ _ ih ih).1
  | meet _ _ ih1 ih2 => exact (Mk.even_subcarrier_closed _ _ ih1 ih2).2.1
  | join _ _ ih1 ih2 => exact (Mk.even_subcarrier_closed _ _ ih1 ih2).2.2

theorem eval_atom_origin {k n : Nat} (x : Fin n → Mk k) (t : CloneTerm n)
    (ha : Mk.isCarrierAtom (evalTerm x t)) :
    ∃ i : Fin n, evalTerm x t = x i ∨ evalTerm x t = Mk.invP (x i) := by
  induction t with
  | var i => exact ⟨i, Or.inl rfl⟩
  | invP u ih =>
      simp only [evalTerm] at ha ⊢
      have hu : Mk.isCarrierAtom (evalTerm x u) := (Mk.isCarrierAtom_invP_iff _).mp ha
      obtain ⟨i, h | h⟩ := ih hu
      · exact ⟨i, Or.inr (congrArg Mk.invP h)⟩
      · exact ⟨i, Or.inl (by rw [h, Mk.invP_invP])⟩
  | meet u v ih1 ih2 =>
      simp only [evalTerm] at ha ⊢
      rcases Mk.meet_atom_cases _ _ ha with h1 | h2
      · rw [h1] at ha ⊢; exact ih1 ha
      · rw [h2] at ha ⊢; exact ih2 ha
  | join u v ih1 ih2 =>
      simp only [evalTerm] at ha ⊢
      rcases Mk.join_atom_cases _ _ ha with h1 | h2
      · rw [h1] at ha ⊢; exact ih1 ha
      · rw [h2] at ha ⊢; exact ih2 ha

/-! ### 4. Undirected Hasse-graph metric on M_k -/

/-- Undirected Hasse-graph distance on the height-two flat lattice `M_k`. -/
def hasseDist {k : Nat} (u v : Mk k) : Nat :=
  if u = v then 0
  else if u.isCarrierAtomBool != v.isCarrierAtomBool then 1
  else 2

theorem hasseDist_refl {k : Nat} (u : Mk k) : hasseDist u u = 0 := by
  simp [hasseDist]

theorem hasseDist_symm {k : Nat} (u v : Mk k) : hasseDist u v = hasseDist v u := by
  unfold hasseDist
  by_cases h : u = v
  · subst h; simp
  · simp only [h, Ne.symm h, ite_false]
    cases u.isCarrierAtomBool <;> cases v.isCarrierAtomBool <;> rfl

theorem hasseDist_le_two {k : Nat} (u v : Mk k) : hasseDist u v ≤ 2 := by
  unfold hasseDist; split
  · omega
  · split <;> omega

theorem hasseDist_pos_of_ne {k : Nat} {u v : Mk k} (h : u ≠ v) : 1 ≤ hasseDist u v := by
  unfold hasseDist; simp only [h, ite_false]; split <;> omega

theorem hasseDist_eq_zero_iff {k : Nat} {u v : Mk k} : hasseDist u v = 0 ↔ u = v := by
  constructor
  · intro h; by_cases heq : u = v
    · exact heq
    · have := hasseDist_pos_of_ne heq; omega
  · intro h; rw [h]; exact hasseDist_refl v

theorem hasseDist_top_bot {k : Nat} : hasseDist (.top : Mk k) .bot = 2 := rfl

theorem hasseDist_triangle {k : Nat} (u v w : Mk k) :
    hasseDist u w ≤ hasseDist u v + hasseDist v w := by
  by_cases h1 : u = v
  · subst h1; rw [hasseDist_refl, Nat.zero_add]; exact Nat.le_refl _
  · by_cases h2 : v = w
    · subst h2; rw [hasseDist_refl, Nat.add_zero]; exact Nat.le_refl _
    · have := hasseDist_le_two u w
      have := hasseDist_pos_of_ne h1
      have := hasseDist_pos_of_ne h2
      omega

theorem hasseDist_invP {k : Nat} (u v : Mk k) :
    hasseDist u.invP v.invP = hasseDist u v := by
  have hatom : ∀ z : Mk k, z.invP.isCarrierAtomBool = z.isCarrierAtomBool := fun z => by
    cases z <;> rfl
  unfold hasseDist
  rw [hatom u, hatom v]
  by_cases huv : u = v
  · simp [huv]
  · have hpi : u.invP ≠ v.invP := fun h => huv (Mk.invP_inj h)
    simp [huv, hpi]

private theorem hasseDist_meet_bound_atom {k : Nat} (u1 u2 v : Mk k)
    (h1 : u1.isCarrierAtomBool = false) (h2 : u2.isCarrierAtomBool = true) :
    hasseDist (Mk.meet u1 v) (Mk.meet u2 v) ≤ 1 := by
  have hu2_nt : u2 ≠ .top := by cases u2 <;> simp_all [Mk.isCarrierAtomBool]
  have hd_bot : hasseDist .bot u2 ≤ 1 := by
    cases u2 <;> simp [Mk.isCarrierAtomBool] at h2 <;> simp [hasseDist, Mk.isCarrierAtomBool]
  have hd_top : hasseDist u2 .top ≤ 1 := by
    cases u2 <;> simp [Mk.isCarrierAtomBool] at h2 <;> simp [hasseDist, Mk.isCarrierAtomBool]
  cases u1 with
  | neut | atom _ _ => cases h1
  | bot =>
      rw [Mk.meet_bot_left]; unfold Mk.meet; simp only [hu2_nt, ite_false]
      by_cases hvt : v = .top
      · simp [hvt, hd_bot]
      · by_cases huv : u2 = v
        · subst huv; simp [hvt, hd_bot]
        · simp [hvt, huv, hasseDist_refl]
  | top =>
      rw [Mk.meet_top_left]; unfold Mk.meet; simp only [hu2_nt, ite_false]
      by_cases hvt : v = .top
      · subst hvt; rw [hasseDist_symm]; simp [hd_top]
      · by_cases huv : u2 = v
        · simp [hvt, huv, hasseDist_refl]
        · simp only [hvt, huv, ite_false]
          cases v with
          | bot => simp [hasseDist_refl]
          | top => exact absurd rfl hvt
          | neut | atom _ _ => simp [hasseDist, Mk.isCarrierAtomBool]

theorem hasseDist_meet_left {k : Nat} (u1 u2 v : Mk k) :
    hasseDist (Mk.meet u1 v) (Mk.meet u2 v) ≤ hasseDist u1 u2 := by
  by_cases heq : u1 = u2
  · subst heq; rw [hasseDist_refl]; exact Nat.zero_le _
  · by_cases hdiff : (u1.isCarrierAtomBool != u2.isCarrierAtomBool) = true
    · rw [show hasseDist u1 u2 = 1 by simp [hasseDist, heq, hdiff]]
      cases h1 : u1.isCarrierAtomBool <;> cases h2 : u2.isCarrierAtomBool
      · simp [h1, h2] at hdiff
      · exact hasseDist_meet_bound_atom u1 u2 v h1 h2
      · rw [hasseDist_symm]; exact hasseDist_meet_bound_atom u2 u1 v h2 h1
      · simp [h1, h2] at hdiff
    · rw [show hasseDist u1 u2 = 2 by simp [hasseDist, heq, hdiff]]
      exact hasseDist_le_two _ _

theorem hasseDist_subadd_meet {k : Nat} (u1 u2 v1 v2 : Mk k) :
    hasseDist (Mk.meet u1 v1) (Mk.meet u2 v2) ≤ hasseDist u1 u2 + hasseDist v1 v2 := by
  have h0 := hasseDist_triangle (Mk.meet u1 v1) (Mk.meet u2 v1) (Mk.meet u2 v2)
  have h1 := hasseDist_meet_left u1 u2 v1
  have h2 : hasseDist (Mk.meet u2 v1) (Mk.meet u2 v2) ≤ hasseDist v1 v2 := by
    rw [Mk.meet_comm u2 v1, Mk.meet_comm u2 v2]
    exact hasseDist_meet_left v1 v2 u2
  omega

private theorem hasseDist_join_bound_atom {k : Nat} (u1 u2 v : Mk k)
    (h1 : u1.isCarrierAtomBool = false) (h2 : u2.isCarrierAtomBool = true) :
    hasseDist (Mk.join u1 v) (Mk.join u2 v) ≤ 1 := by
  have hu2_nb : u2 ≠ .bot := by cases u2 <;> simp_all [Mk.isCarrierAtomBool]
  have hd_bot : hasseDist u2 .bot ≤ 1 := by
    cases u2 <;> simp [Mk.isCarrierAtomBool] at h2 <;> simp [hasseDist, Mk.isCarrierAtomBool]
  have hd_top : hasseDist .top u2 ≤ 1 := by
    cases u2 <;> simp [Mk.isCarrierAtomBool] at h2 <;> simp [hasseDist, Mk.isCarrierAtomBool]
  cases u1 with
  | neut | atom _ _ => cases h1
  | top =>
      rw [Mk.join_top_left]; unfold Mk.join; simp only [hu2_nb, ite_false]
      by_cases hvb : v = .bot
      · simp [hvb, hd_top]
      · by_cases huv : u2 = v
        · subst huv; simp [hvb, hd_top]
        · simp [hvb, huv, hasseDist_refl]
  | bot =>
      rw [Mk.join_bot_left]; unfold Mk.join; simp only [hu2_nb, ite_false]
      by_cases hvb : v = .bot
      · subst hvb; rw [hasseDist_symm]; simp [hd_bot]
      · by_cases huv : u2 = v
        · simp [hvb, huv, hasseDist_refl]
        · simp only [hvb, huv, ite_false]
          cases v with
          | top => simp [hasseDist_refl]
          | bot => exact absurd rfl hvb
          | neut | atom _ _ => simp [hasseDist, Mk.isCarrierAtomBool]

theorem hasseDist_join_left {k : Nat} (u1 u2 v : Mk k) :
    hasseDist (Mk.join u1 v) (Mk.join u2 v) ≤ hasseDist u1 u2 := by
  by_cases heq : u1 = u2
  · subst heq; rw [hasseDist_refl]; exact Nat.zero_le _
  · by_cases hdiff : (u1.isCarrierAtomBool != u2.isCarrierAtomBool) = true
    · rw [show hasseDist u1 u2 = 1 by simp [hasseDist, heq, hdiff]]
      cases h1 : u1.isCarrierAtomBool <;> cases h2 : u2.isCarrierAtomBool
      · simp [h1, h2] at hdiff
      · exact hasseDist_join_bound_atom u1 u2 v h1 h2
      · rw [hasseDist_symm]; exact hasseDist_join_bound_atom u2 u1 v h2 h1
      · simp [h1, h2] at hdiff
    · rw [show hasseDist u1 u2 = 2 by simp [hasseDist, heq, hdiff]]
      exact hasseDist_le_two _ _

theorem hasseDist_subadd_join {k : Nat} (u1 u2 v1 v2 : Mk k) :
    hasseDist (Mk.join u1 v1) (Mk.join u2 v2) ≤ hasseDist u1 u2 + hasseDist v1 v2 := by
  have h0 := hasseDist_triangle (Mk.join u1 v1) (Mk.join u2 v1) (Mk.join u2 v2)
  have h1 := hasseDist_join_left u1 u2 v1
  have h2 : hasseDist (Mk.join u2 v1) (Mk.join u2 v2) ≤ hasseDist v1 v2 := by
    rw [Mk.join_comm u2 v1, Mk.join_comm u2 v2]
    exact hasseDist_join_left v1 v2 u2
  omega

theorem hasseDist_top_join_le_atoms {k : Nat} {p0 q0 p q : Mk k}
    (hp0 : Mk.isCarrierAtom p0) (hq0 : Mk.isCarrierAtom q0) (hne : p0 ≠ q0) :
    hasseDist .top (Mk.join p q) ≤ (if p = p0 then 0 else 1) + (if q = q0 then 0 else 1) := by
  have h1_of : ∀ a b : Mk k, Mk.isCarrierAtom a → hasseDist .top (Mk.join a b) ≤ 1 := by
    intro a b ha
    have hab : a ≠ .bot := by cases a with | bot => cases ha | _ => intro h; cases h
    have hat : Mk.top ≠ a := by cases a with | top => cases ha | _ => intro h; cases h
    have haa : a.isCarrierAtomBool = true := (Mk.isCarrierAtom_iff_bool a).mp ha
    unfold Mk.join; simp only [hab, ite_false]
    by_cases hbb : b = .bot
    · simp only [hbb, ite_true]; unfold hasseDist; rw [if_neg hat, haa]; exact Nat.le_refl 1
    · by_cases he : a = b
      · subst he; simp only [hbb, ite_false, ite_true]; unfold hasseDist; rw [if_neg hat, haa]; exact Nat.le_refl 1
      · simp [hbb, he, hasseDist_refl]
  by_cases hp : p = p0
  · subst hp
    by_cases hq : q = q0
    · subst hq; rw [Mk.join_ne_atoms _ _ hp0 hq0 hne, hasseDist_refl]; simp
    · simp only [ite_true, hq, ite_false, Nat.zero_add]; exact h1_of p q hp0
  · by_cases hq : q = q0
    · subst hq; simp only [hp, ite_false, ite_true, Nat.add_zero]
      rw [Mk.join_comm]; exact h1_of q p hq0
    · simp only [hp, hq, ite_false]; exact hasseDist_le_two _ _

/-- Swap the lattice bounds `bot` and `top`, fixing all carrier atoms of `M_k`. -/
def Mk.swapBounds {k : Nat} : Mk k → Mk k
  | .bot => .top
  | .top => .bot
  | .neut => .neut
  | .atom o s => .atom o s

/-- Invariance of the undirected Hasse distance under swapping `bot` and `top`.
    (General signed-permutation equivariance `eval_signed_permutation` over `W_k`
    is formalized in Release #24 v1.0.1 `Equivariance.lean`.) -/
theorem hasseDist_swap_bounds {k : Nat} (u v : Mk k) :
    hasseDist u.swapBounds v.swapBounds = hasseDist u v := by
  cases u <;> cases v <;> rfl

end OddFlatGuardComplexity
