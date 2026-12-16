import TwelveRich60
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N6
set_option maxHeartbeats 52000000
theorem part33 : go applyRule 5 (opts.drop 1) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part15 part32
theorem part34 : go applyRule 5 (opts.drop 0) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part8 part33
theorem part35 : go applyRule 3 (opts.drop 1) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part36 : go applyRule 3 (opts.drop 2) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part37 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part38 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part39 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part37 part38
theorem part40 : go applyRule 4 (opts.drop 2) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part36 part39
theorem part41 : go applyRule 4 (opts.drop 1) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part35 part40
theorem part42 : go applyRule 3 (opts.drop 2) (((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part43 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part44 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part45 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1)) part43 part44
theorem part46 : go applyRule 4 (opts.drop 2) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1)) part42 part45
theorem part47 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part48 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part49 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1)) part47 part48
theorem part50 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 2).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part51 : go applyRule 4 (opts.drop 5) ((1 * (atom 0 0 0 1).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part52 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 0 0 1).2) * (atom 0 0 1 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part53 : go applyRule 5 (opts.drop 7) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part54 : go applyRule 5 (opts.drop 6) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part52 part53
theorem part55 : go applyRule 5 (opts.drop 5) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part51 part54
theorem part56 : go applyRule 5 (opts.drop 4) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part50 part55
theorem part57 : go applyRule 5 (opts.drop 3) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part49 part56
theorem part58 : go applyRule 5 (opts.drop 2) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part46 part57
theorem part59 : go applyRule 5 (opts.drop 1) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part41 part58
theorem part60 : go applyRule 3 (opts.drop 2) (((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) (((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part61 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) (((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part62 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part63 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1)) part61 part62
end K3.OldTwelve.Rich.N6
