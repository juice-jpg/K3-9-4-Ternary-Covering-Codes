import ThirteenMap
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.R11A
set_option maxHeartbeats 52000000
open K3.OldEleven
def applyRule (t p : Nat) :=
  if t=uniformTag then true else
    let u := table t
    let v := u.k*p
    acceptsKey 0 u.k && decide (lightValue v≤u.l) && decide (mediumValue v≤u.m) &&
      decide (9*u.l+u.m<allValue v)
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
theorem part53 : go applyRule 3 (opts.drop 5) ((1 * (atom 0 0 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part54 : go applyRule 4 (opts.drop 6) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part55 : go applyRule 4 (opts.drop 5) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 1 0).2)) (t:=(0 + (atom 0 0 1 0).1)) part53 part54
theorem part56 : go applyRule 4 (opts.drop 6) (1 * (atom 0 0 1 1).2) (0 + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part57 : go applyRule 4 (opts.drop 7) (1 * (atom 0 0 1 2).2) (0 + (atom 0 0 1 2).1) = true := by decide +kernel
theorem part58 : go applyRule 5 (opts.drop 8) 1 0 = true := by decide +kernel
theorem part59 : go applyRule 5 (opts.drop 7) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 2) (xs:=opts.drop 8) (p:=1) (t:=0) part57 part58
theorem part60 : go applyRule 5 (opts.drop 6) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=1) (t:=0) part56 part59
theorem part61 : go applyRule 5 (opts.drop 5) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=1) (t:=0) part55 part60
theorem part62 : go applyRule 5 (opts.drop 4) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=1) (t:=0) part52 part61
theorem part63 : go applyRule 5 (opts.drop 3) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=1) (t:=0) part47 part62
theorem part64 : go applyRule 5 (opts.drop 2) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=1) (t:=0) part40 part63
theorem part65 : go applyRule 5 (opts.drop 1) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=1) (t:=0) part31 part64
theorem part66 : go applyRule 5 (opts.drop 0) 1 0 = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=1) (t:=0) part18 part65
theorem passed : go applyRule 5 opts 1 0 = true := part66
#print axioms passed
end K3.OldTwelve.Rich.R11A

