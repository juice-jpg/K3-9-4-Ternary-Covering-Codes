import TwelveRich50Stack00
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N5
set_option maxHeartbeats 52000000
theorem part12 : go applyRule 4 (opts.drop 6) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true := by decide +kernel
theorem part13 : go applyRule 4 (opts.drop 5) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part11 part12
theorem part14 : go applyRule 4 (opts.drop 4) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part10 part13
theorem part15 : go applyRule 4 (opts.drop 3) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part9 part14
theorem part16 : go applyRule 4 (opts.drop 2) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part8 part15
theorem part17 : go applyRule 4 (opts.drop 1) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part7 part16
theorem part18 : go applyRule 4 (opts.drop 0) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part4 part17
theorem part19 : go applyRule 2 (opts.drop 1) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part20 : go applyRule 3 (opts.drop 2) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part21 : go applyRule 3 (opts.drop 1) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=2) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part19 part20
theorem part22 : go applyRule 3 (opts.drop 2) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part23 : go applyRule 3 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part24 : go applyRule 3 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 2).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part25 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 0 0 1).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 1 0).1) = true := by decide +kernel

end K3.OldTwelve.Rich.N5
