import LowerFifteen
import K3FinsetBridge

/-!
The lower bound in the vocabulary of Mathlib. The theorem statement
unfolds the Leaps in Bounds definitions of LowerBound and IsCovering.
-/

set_option autoImplicit false

theorem K3.lower15_mathlib :
    ∀ C : Finset (Fin 9 → Fin 3),
      (∀ x : Fin 9 → Fin 3, ∃ c ∈ C, hammingDist x c ≤ 4) → 15 ≤ C.card :=
  K3.FinsetBridge.transfer K3.lower15

#print axioms K3.lower15_mathlib
