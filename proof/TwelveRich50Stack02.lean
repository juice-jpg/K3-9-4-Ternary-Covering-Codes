import TwelveRich50Stack01
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N5
set_option maxHeartbeats 52000000
theorem part26 : go applyRule 4 (opts.drop 6) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part27 : go applyRule 4 (opts.drop 5) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part25 part26
theorem part28 : go applyRule 4 (opts.drop 4) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part24 part27
theorem part29 : go applyRule 4 (opts.drop 3) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part23 part28
theorem part30 : go applyRule 4 (opts.drop 2) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part22 part29
theorem part31 : go applyRule 4 (opts.drop 1) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part21 part30
theorem part32 : go applyRule 3 (opts.drop 2) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part33 : go applyRule 3 (opts.drop 3) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part34 : go applyRule 3 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part35 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 1 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part36 : go applyRule 4 (opts.drop 6) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part37 : go applyRule 4 (opts.drop 5) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part35 part36
theorem part38 : go applyRule 4 (opts.drop 4) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part34 part37
theorem part39 : go applyRule 4 (opts.drop 3) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part33 part38

end K3.OldTwelve.Rich.N5
