import TwelveExtra4
import TwelveExtra5
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N5
set_option maxHeartbeats 52000000
def applyRule := combined map4 map5
theorem part0 : go applyRule 2 (opts.drop 0) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true := by decide +kernel
theorem part1 : go applyRule 2 (opts.drop 1) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part2 : go applyRule 3 (opts.drop 2) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true := by decide +kernel
theorem part3 : go applyRule 3 (opts.drop 1) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true :=
  peel (n:=2) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1)) part1 part2
theorem part4 : go applyRule 3 (opts.drop 0) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true :=
  peel (n:=2) (f:=applyRule) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1)) part0 part3
theorem part5 : go applyRule 2 (opts.drop 1) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part6 : go applyRule 3 (opts.drop 2) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part7 : go applyRule 3 (opts.drop 1) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=2) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1)) part5 part6
theorem part8 : go applyRule 3 (opts.drop 2) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part9 : go applyRule 3 (opts.drop 3) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part10 : go applyRule 3 (opts.drop 4) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 2).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part11 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 0 0 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel

end K3.OldTwelve.Rich.N5
