import TwelveRich61
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N6
set_option maxHeartbeats 52000000
theorem part64 : go applyRule 4 (opts.drop 2) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=((1 * (atom 0 1 1 0).2) * (atom 0 1 1 0).2)) (t:=((0 + (atom 0 1 1 0).1) + (atom 0 1 1 0).1)) part60 part63
theorem part65 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part66 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part67 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 1 1 0).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 1 1 0).1) + (atom 0 1 1 1).1)) part65 part66
theorem part68 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part69 : go applyRule 4 (opts.drop 5) ((1 * (atom 0 1 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part70 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 1 1 0).2) * (atom 0 0 1 1).2) ((0 + (atom 0 1 1 0).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part71 : go applyRule 5 (opts.drop 7) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part72 : go applyRule 5 (opts.drop 6) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part70 part71
theorem part73 : go applyRule 5 (opts.drop 5) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part69 part72
theorem part74 : go applyRule 5 (opts.drop 4) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part68 part73
theorem part75 : go applyRule 5 (opts.drop 3) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part67 part74
theorem part76 : go applyRule 5 (opts.drop 2) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part64 part75
theorem part77 : go applyRule 3 (opts.drop 3) (((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part78 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part79 : go applyRule 4 (opts.drop 3) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1)) part77 part78
theorem part80 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part81 : go applyRule 4 (opts.drop 5) ((1 * (atom 0 1 1 1).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 1).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part82 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 1 1 1).2) * (atom 0 0 1 1).2) ((0 + (atom 0 1 1 1).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part83 : go applyRule 5 (opts.drop 7) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part84 : go applyRule 5 (opts.drop 6) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part82 part83
theorem part85 : go applyRule 5 (opts.drop 5) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part81 part84
theorem part86 : go applyRule 5 (opts.drop 4) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part80 part85
theorem part87 : go applyRule 5 (opts.drop 3) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part79 part86
theorem part88 : go applyRule 4 (opts.drop 4) ((1 * (atom 0 1 1 2).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 2).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part89 : go applyRule 4 (opts.drop 5) ((1 * (atom 0 1 1 2).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 2).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part90 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 1 1 2).2) * (atom 0 0 1 1).2) ((0 + (atom 0 1 1 2).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part91 : go applyRule 5 (opts.drop 7) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part92 : go applyRule 5 (opts.drop 6) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part90 part91
theorem part93 : go applyRule 5 (opts.drop 5) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part89 part92
theorem part94 : go applyRule 5 (opts.drop 4) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part88 part93
theorem part95 : go applyRule 4 (opts.drop 5) ((1 * (atom 0 0 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part96 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 0 1 0).2) * (atom 0 0 1 1).2) ((0 + (atom 0 0 1 0).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part97 : go applyRule 5 (opts.drop 7) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part98 : go applyRule 5 (opts.drop 6) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 0 1 0).2)) (t:=(0 + (atom 0 0 1 0).1)) part96 part97
theorem part99 : go applyRule 5 (opts.drop 5) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 1 0).2)) (t:=(0 + (atom 0 0 1 0).1)) part95 part98
theorem part100 : go applyRule 4 (opts.drop 6) ((1 * (atom 0 0 1 1).2) * (atom 0 0 1 1).2) ((0 + (atom 0 0 1 1).1) + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part101 : go applyRule 5 (opts.drop 7) (1 * (atom 0 0 1 1).2) (0 + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part102 : go applyRule 5 (opts.drop 6) (1 * (atom 0 0 1 1).2) (0 + (atom 0 0 1 1).1) = true :=
  peel (n:=4) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=(1 * (atom 0 0 1 1).2)) (t:=(0 + (atom 0 0 1 1).1)) part100 part101
theorem part103 : go applyRule 5 (opts.drop 7) (1 * (atom 0 0 1 2).2) (0 + (atom 0 0 1 2).1) = true := by decide +kernel
theorem part104 : go applyRule 6 (opts.drop 8) 1 0 = true := by decide +kernel
theorem part105 : go applyRule 6 (opts.drop 7) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 0 1 2) (xs:=opts.drop 8) (p:=1) (t:=0) part103 part104
theorem part106 : go applyRule 6 (opts.drop 6) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=1) (t:=0) part102 part105
theorem part107 : go applyRule 6 (opts.drop 5) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=1) (t:=0) part99 part106
theorem part108 : go applyRule 6 (opts.drop 4) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=1) (t:=0) part94 part107
theorem part109 : go applyRule 6 (opts.drop 3) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=1) (t:=0) part87 part108
theorem part110 : go applyRule 6 (opts.drop 2) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=1) (t:=0) part76 part109
theorem part111 : go applyRule 6 (opts.drop 1) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=1) (t:=0) part59 part110
theorem part112 : go applyRule 6 (opts.drop 0) 1 0 = true :=
  peel (n:=5) (f:=applyRule) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=1) (t:=0) part34 part111
theorem passed : go applyRule 6 opts 1 0 = true := part112
#print axioms passed
end K3.OldTwelve.Rich.N6
