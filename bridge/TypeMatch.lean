import LeapsInBounds.Statements.CoveringCode

/-!
No imports from the external proof are needed for this comparison.
The left side is the statement printed in Lower15Mathlib.lean.
-/

example :
    (∀ C : Finset (Fin 9 → Fin 3),
      (∀ x : Fin 9 → Fin 3, ∃ c ∈ C, hammingDist x c ≤ 4) → 15 ≤ C.card) ↔
    LeapsInBounds.CoveringCode.LowerBound 3 9 4 15 := Iff.rfl
