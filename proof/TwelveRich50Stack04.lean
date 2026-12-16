import TwelveRich50Stack03
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N5
set_option maxHeartbeats 52000000
theorem part53 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 0 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part54 : go applyRule 4 (opts.drop 6) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part55 : go applyRule 4 (opts.drop 5) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 1 0).2)) (t:=(0 + (atom 0 0 1 0).1)) part53 part54
theorem part56 : go applyRule 4 (opts.drop 6) (1 * (atom 0 0 1 1).2) (0 + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part57 : go applyRule 4 (opts.drop 7) (1 * (atom 0 0 1 2).2) (0 + (atom 0 0 1 2).1) = true := by decide +kernel

end K3.OldTwelve.Rich.N5
