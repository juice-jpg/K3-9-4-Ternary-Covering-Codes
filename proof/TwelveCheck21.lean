import TwelveCheck20
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Q2
set_option maxHeartbeats 42000000
theorem part33 : go 2 rate 3 (opts.drop 1) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part34 : go 2 rate 3 (opts.drop 2) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part35 : go 2 rate 3 (opts.drop 3) (((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part36 : go 2 rate 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part37 : go 2 rate 4 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part35 part36
theorem part38 : go 2 rate 4 (opts.drop 2) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part34 part37
theorem part39 : go 2 rate 4 (opts.drop 1) ((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 0 0 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 0 0 1).1)) part33 part38
theorem part40 : go 2 rate 3 (opts.drop 2) (((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) (((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part41 : go 2 rate 3 (opts.drop 3) (((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part42 : go 2 rate 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part43 : go 2 rate 4 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1)) part41 part42
theorem part44 : go 2 rate 4 (opts.drop 2) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 1 1 0).1)) part40 part43
theorem part45 : go 2 rate 3 (opts.drop 3) (((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part46 : go 2 rate 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part47 : go 2 rate 4 (opts.drop 3) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 0 0 1).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 0 0 1).1) + (atom 0 1 1 1).1)) part45 part46
theorem part48 : go 2 rate 4 (opts.drop 4) ((1 * (atom 0 0 0 1).2) * (atom 0 1 1 2).2) ((0 + (atom 0 0 0 1).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part49 : go 2 rate 4 (opts.drop 5) ((1 * (atom 0 0 0 1).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 0 1).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part50 : go 2 rate 5 (opts.drop 6) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true := by decide +kernel
theorem part51 : go 2 rate 5 (opts.drop 5) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (q:=2) (f:=rate) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part49 part50
theorem part52 : go 2 rate 5 (opts.drop 4) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (q:=2) (f:=rate) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part48 part51
theorem part53 : go 2 rate 5 (opts.drop 3) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (q:=2) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part47 part52
theorem part54 : go 2 rate 5 (opts.drop 2) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (q:=2) (f:=rate) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part44 part53
theorem part55 : go 2 rate 5 (opts.drop 1) (1 * (atom 0 0 0 1).2) (0 + (atom 0 0 0 1).1) = true :=
  peel (n:=4) (q:=2) (f:=rate) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=(1 * (atom 0 0 0 1).2)) (t:=(0 + (atom 0 0 0 1).1)) part39 part54
theorem part56 : go 2 rate 3 (opts.drop 2) (((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) (((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part57 : go 2 rate 3 (opts.drop 3) (((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) (((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part58 : go 2 rate 4 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part59 : go 2 rate 4 (opts.drop 3) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1)) part57 part58
theorem part60 : go 2 rate 4 (opts.drop 2) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1)) part56 part59
theorem part61 : go 2 rate 3 (opts.drop 3) (((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part62 : go 2 rate 4 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part63 : go 2 rate 4 (opts.drop 3) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (q:=2) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1)) part61 part62
end K3.OldTwelve.Q2
