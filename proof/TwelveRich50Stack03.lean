import TwelveRich50Stack02
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N5
set_option maxHeartbeats 52000000
theorem part40 : go applyRule 4 (opts.drop 2) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part32 part39
theorem part41 : go applyRule 3 (opts.drop 3) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part42 : go applyRule 3 (opts.drop 4) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part43 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 1 1 1).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 1).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part44 : go applyRule 4 (opts.drop 6) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part45 : go applyRule 4 (opts.drop 5) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part43 part44
theorem part46 : go applyRule 4 (opts.drop 4) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part42 part45
theorem part47 : go applyRule 4 (opts.drop 3) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part41 part46
theorem part48 : go applyRule 3 (opts.drop 4) ((1 * (atom 0 1 1 2).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 2).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part49 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 1 1 2).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 2).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part50 : go applyRule 4 (opts.drop 6) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part51 : go applyRule 4 (opts.drop 5) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part49 part50
theorem part52 : go applyRule 4 (opts.drop 4) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part48 part51

end K3.OldTwelve.Rich.N5
