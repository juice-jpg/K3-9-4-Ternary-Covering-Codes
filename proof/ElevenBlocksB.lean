import ElevenBlocksA
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldEleven
set_option maxHeartbeats 20000000
theorem part25 : go 3 3 ((pool 3).drop 1) (((1 * factor 0 0 0 1) * factor 0 0 0 1) * factor 0 0 0 1) = true := by decide +kernel
theorem part26 : go 3 3 ((pool 3).drop 2) (((1 * factor 0 0 0 1) * factor 0 0 0 1) * factor 0 1 1 0) = true := by decide +kernel
theorem part27 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 1) * factor 0 0 0 1) = true := by decide +kernel
theorem part28 : go 3 4 ((pool 3).drop 2) ((1 * factor 0 0 0 1) * factor 0 0 0 1) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=((1 * factor 0 0 0 1) * factor 0 0 0 1)) part26 part27
theorem part29 : go 3 4 ((pool 3).drop 1) ((1 * factor 0 0 0 1) * factor 0 0 0 1) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 0 0 1) (xs:=(pool 3).drop 2) (p:=((1 * factor 0 0 0 1) * factor 0 0 0 1)) part25 part28
theorem part30 : go 3 3 ((pool 3).drop 2) (((1 * factor 0 0 0 1) * factor 0 1 1 0) * factor 0 1 1 0) = true := by decide +kernel
theorem part31 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 1) * factor 0 1 1 0) = true := by decide +kernel
theorem part32 : go 3 4 ((pool 3).drop 2) ((1 * factor 0 0 0 1) * factor 0 1 1 0) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=((1 * factor 0 0 0 1) * factor 0 1 1 0)) part30 part31
theorem part33 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 1) * factor 0 1 1 1) = true := by decide +kernel
theorem part34 : go 3 4 ((pool 3).drop 4) ((1 * factor 0 0 0 1) * factor 0 1 1 2) = true := by decide +kernel
theorem part35 : go 3 4 ((pool 3).drop 5) ((1 * factor 0 0 0 1) * factor 0 0 1 0) = true := by decide +kernel
theorem part36 : go 3 5 ((pool 3).drop 6) (1 * factor 0 0 0 1) = true := by decide +kernel
theorem part37 : go 3 5 ((pool 3).drop 5) (1 * factor 0 0 0 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=(1 * factor 0 0 0 1)) part35 part36
theorem part38 : go 3 5 ((pool 3).drop 4) (1 * factor 0 0 0 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 2) (xs:=(pool 3).drop 5) (p:=(1 * factor 0 0 0 1)) part34 part37
theorem part39 : go 3 5 ((pool 3).drop 3) (1 * factor 0 0 0 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 1) (xs:=(pool 3).drop 4) (p:=(1 * factor 0 0 0 1)) part33 part38
theorem part40 : go 3 5 ((pool 3).drop 2) (1 * factor 0 0 0 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=(1 * factor 0 0 0 1)) part32 part39
theorem part41 : go 3 5 ((pool 3).drop 1) (1 * factor 0 0 0 1) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 0 1) (xs:=(pool 3).drop 2) (p:=(1 * factor 0 0 0 1)) part29 part40
theorem part42 : go 3 3 ((pool 3).drop 2) (((1 * factor 0 1 1 0) * factor 0 1 1 0) * factor 0 1 1 0) = true := by decide +kernel
theorem part43 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 1 1 0) * factor 0 1 1 0) = true := by decide +kernel
theorem part44 : go 3 4 ((pool 3).drop 2) ((1 * factor 0 1 1 0) * factor 0 1 1 0) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=((1 * factor 0 1 1 0) * factor 0 1 1 0)) part42 part43
theorem part45 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 1 1 0) * factor 0 1 1 1) = true := by decide +kernel
theorem part46 : go 3 4 ((pool 3).drop 4) ((1 * factor 0 1 1 0) * factor 0 1 1 2) = true := by decide +kernel
theorem part47 : go 3 4 ((pool 3).drop 5) ((1 * factor 0 1 1 0) * factor 0 0 1 0) = true := by decide +kernel
theorem part48 : go 3 5 ((pool 3).drop 6) (1 * factor 0 1 1 0) = true := by decide +kernel
theorem part49 : go 3 5 ((pool 3).drop 5) (1 * factor 0 1 1 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=(1 * factor 0 1 1 0)) part47 part48
theorem part50 : go 3 5 ((pool 3).drop 4) (1 * factor 0 1 1 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 2) (xs:=(pool 3).drop 5) (p:=(1 * factor 0 1 1 0)) part46 part49
theorem part51 : go 3 5 ((pool 3).drop 3) (1 * factor 0 1 1 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 1) (xs:=(pool 3).drop 4) (p:=(1 * factor 0 1 1 0)) part45 part50
theorem part52 : go 3 5 ((pool 3).drop 2) (1 * factor 0 1 1 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=(1 * factor 0 1 1 0)) part44 part51
#print axioms part52
end K3.OldEleven
