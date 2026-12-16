import ElevenBlocksB
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldEleven
set_option maxHeartbeats 20000000
theorem part53 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 1 1 1) * factor 0 1 1 1) = true := by decide +kernel
theorem part54 : go 3 4 ((pool 3).drop 4) ((1 * factor 0 1 1 1) * factor 0 1 1 2) = true := by decide +kernel
theorem part55 : go 3 4 ((pool 3).drop 5) ((1 * factor 0 1 1 1) * factor 0 0 1 0) = true := by decide +kernel
theorem part56 : go 3 5 ((pool 3).drop 6) (1 * factor 0 1 1 1) = true := by decide +kernel
theorem part57 : go 3 5 ((pool 3).drop 5) (1 * factor 0 1 1 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=(1 * factor 0 1 1 1)) part55 part56
theorem part58 : go 3 5 ((pool 3).drop 4) (1 * factor 0 1 1 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 2) (xs:=(pool 3).drop 5) (p:=(1 * factor 0 1 1 1)) part54 part57
theorem part59 : go 3 5 ((pool 3).drop 3) (1 * factor 0 1 1 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 1) (xs:=(pool 3).drop 4) (p:=(1 * factor 0 1 1 1)) part53 part58
theorem part60 : go 3 4 ((pool 3).drop 4) ((1 * factor 0 1 1 2) * factor 0 1 1 2) = true := by decide +kernel
theorem part61 : go 3 4 ((pool 3).drop 5) ((1 * factor 0 1 1 2) * factor 0 0 1 0) = true := by decide +kernel
theorem part62 : go 3 5 ((pool 3).drop 6) (1 * factor 0 1 1 2) = true := by decide +kernel
theorem part63 : go 3 5 ((pool 3).drop 5) (1 * factor 0 1 1 2) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=(1 * factor 0 1 1 2)) part61 part62
theorem part64 : go 3 5 ((pool 3).drop 4) (1 * factor 0 1 1 2) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 2) (xs:=(pool 3).drop 5) (p:=(1 * factor 0 1 1 2)) part60 part63
theorem part65 : go 3 4 ((pool 3).drop 5) ((1 * factor 0 0 1 0) * factor 0 0 1 0) = true := by decide +kernel
theorem part66 : go 3 5 ((pool 3).drop 6) (1 * factor 0 0 1 0) = true := by decide +kernel
theorem part67 : go 3 5 ((pool 3).drop 5) (1 * factor 0 0 1 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=(1 * factor 0 0 1 0)) part65 part66
theorem part68 : go 3 5 ((pool 3).drop 6) (1 * factor 0 0 1 1) = true := by decide +kernel
theorem part69 : go 3 6 ((pool 3).drop 7) 1 = true := by decide +kernel
theorem part70 : go 3 6 ((pool 3).drop 6) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 0 1 1) (xs:=(pool 3).drop 7) (p:=1) part68 part69
theorem part71 : go 3 6 ((pool 3).drop 5) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=1) part67 part70
theorem part72 : go 3 6 ((pool 3).drop 4) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 1 1 2) (xs:=(pool 3).drop 5) (p:=1) part64 part71
theorem part73 : go 3 6 ((pool 3).drop 3) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 1 1 1) (xs:=(pool 3).drop 4) (p:=1) part59 part72
theorem part74 : go 3 6 ((pool 3).drop 2) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=1) part52 part73
theorem part75 : go 3 6 ((pool 3).drop 1) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 0 0 1) (xs:=(pool 3).drop 2) (p:=1) part41 part74
theorem part76 : go 3 6 ((pool 3).drop 0) 1 = true :=
  peel (n:=5) (q:=3) (x:=factor 0 0 0 0) (xs:=(pool 3).drop 1) (p:=1) part24 part75
theorem testedAll (q : Nat) (hq : 1≤q) (qu : q≤3) : go q 6 (pool q) 1=true := by
  rcases (show q=1 ∨ q=2 ∨ q=3 by omega) with rfl|rfl|rfl
  · exact pre1
  · exact pre2
  · exact part76
#print axioms testedAll
end K3.OldEleven
