import TwelveExtra6
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N6
set_option maxHeartbeats 52000000
def applyRule := use6 map6
theorem part0 : go applyRule 3 (opts.drop 0) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true := by decide +kernel
theorem part1 : go applyRule 3 (opts.drop 1) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part2 : go applyRule 3 (opts.drop 2) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part3 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part4 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true := by decide +kernel
theorem part5 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1)) part3 part4
theorem part6 : go applyRule 4 (opts.drop 2) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1)) part2 part5
theorem part7 : go applyRule 4 (opts.drop 1) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1)) part1 part6
theorem part8 : go applyRule 4 (opts.drop 0) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 0).1)) part0 part7
theorem part9 : go applyRule 3 (opts.drop 1) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part10 : go applyRule 3 (opts.drop 2) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part11 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part12 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part13 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1)) part11 part12
theorem part14 : go applyRule 4 (opts.drop 2) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1)) part10 part13
theorem part15 : go applyRule 4 (opts.drop 1) ((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 0 0 1).1)) part9 part14
theorem part16 : go applyRule 3 (opts.drop 2) (((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part17 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part18 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part19 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1)) part17 part18
theorem part20 : go applyRule 4 (opts.drop 2) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 1 1 0).1)) part16 part19
theorem part21 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 0 0 0).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 0).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part22 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part23 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 0).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 0 0 0).1) + (atom 0 1 1 1).1)) part21 part22
theorem part24 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 0 0 0).2) * (atom 0 1 1 2).2) ((0 + (atom 0 0 0 0).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part25 : go applyRule 4 (opts.drop 5) ((1 * (atom 0 0 0 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part26 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 0 0 0).2) * (atom 0 0 1 1).2) ((0 + (atom 0 0 0 0).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part27 : go applyRule 5 (opts.drop 7) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true := by decide +kernel
theorem part28 : go applyRule 5 (opts.drop 6) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part26 part27
theorem part29 : go applyRule 5 (opts.drop 5) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part25 part28
theorem part30 : go applyRule 5 (opts.drop 4) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part24 part29
theorem part31 : go applyRule 5 (opts.drop 3) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part23 part30
theorem part32 : go applyRule 5 (opts.drop 2) (1 * (atom 0 0 0 0).2) (0 + (atom 0 0 0 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 0 0 0).2)) (t:=(0 + (atom 0 0 0 0).1)) part20 part31
end K3.OldTwelve.Rich.N6
