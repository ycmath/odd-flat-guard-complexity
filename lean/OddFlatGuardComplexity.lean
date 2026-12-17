/-
  OddFlatGuardComplexity — Root library entry point for Companion Release 28:
  exact raw-leaf guard complexity on odd flat carrier algebras (M_k, ∧, ∨, P).

  Extends Release #24 v1.0.1 (DOI: 10.5281/zenodo.25265560).
  Pure core Lean 4 (v4.35.0): zero mathlib, zero sorry, zero native_decide,
  zero axiom declarations, zero Classical.choice.
-/

import OddFlatGuardComplexity.Carrier
import OddFlatGuardComplexity.Detectors
import OddFlatGuardComplexity.Cells
import OddFlatGuardComplexity.Guards
import OddFlatGuardComplexity.NNF
import OddFlatGuardComplexity.ClassBudget
import OddFlatGuardComplexity.NeutralBudget
import OddFlatGuardComplexity.UpperBounds
import OddFlatGuardComplexity.MainTheorems
import OddFlatGuardComplexity.Secondary
import OddFlatGuardComplexity.CompleteClassification
import OddFlatGuardComplexity.NeutralExact
