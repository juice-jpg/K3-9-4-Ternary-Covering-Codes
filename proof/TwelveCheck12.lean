import TwelveCheck11
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Q1
set_option maxHeartbeats 42000000
theorem part64 : go 1 rate 4 (opts.drop 4) ((1 * (atom 0 1 1 0).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 0).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part65 : go 1 rate 4 (opts.drop 5) ((1 * (atom 0 1 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part66 : go 1 rate 5 (opts.drop 6) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true := by decide +kernel
theorem part67 : go 1 rate 5 (opts.drop 5) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part65 part66
theorem part68 : go 1 rate 5 (opts.drop 4) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part64 part67
theorem part69 : go 1 rate 5 (opts.drop 3) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part63 part68
theorem part70 : go 1 rate 5 (opts.drop 2) (1 * (atom 0 1 1 0).2) (0 + (atom 0 1 1 0).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=(1 * (atom 0 1 1 0).2)) (t:=(0 + (atom 0 1 1 0).1)) part60 part69
theorem part71 : go 1 rate 3 (opts.drop 3) (((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) (((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part72 : go 1 rate 4 (opts.drop 4) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part73 : go 1 rate 4 (opts.drop 3) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1) = true :=
  peel (n:=3) (q:=1) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=((1 * (atom 0 1 1 1).2) * (atom 0 1 1 1).2)) (t:=((0 + (atom 0 1 1 1).1) + (atom 0 1 1 1).1)) part71 part72
theorem part74 : go 1 rate 4 (opts.drop 4) ((1 * (atom 0 1 1 1).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 1).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part75 : go 1 rate 4 (opts.drop 5) ((1 * (atom 0 1 1 1).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 1).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part76 : go 1 rate 5 (opts.drop 6) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true := by decide +kernel
theorem part77 : go 1 rate 5 (opts.drop 5) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part75 part76
theorem part78 : go 1 rate 5 (opts.drop 4) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part74 part77
theorem part79 : go 1 rate 5 (opts.drop 3) (1 * (atom 0 1 1 1).2) (0 + (atom 0 1 1 1).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=(1 * (atom 0 1 1 1).2)) (t:=(0 + (atom 0 1 1 1).1)) part73 part78
theorem part80 : go 1 rate 4 (opts.drop 4) ((1 * (atom 0 1 1 2).2) * (atom 0 1 1 2).2) ((0 + (atom 0 1 1 2).1) + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part81 : go 1 rate 4 (opts.drop 5) ((1 * (atom 0 1 1 2).2) * (atom 0 0 1 0).2) ((0 + (atom 0 1 1 2).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part82 : go 1 rate 5 (opts.drop 6) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true := by decide +kernel
theorem part83 : go 1 rate 5 (opts.drop 5) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part81 part82
theorem part84 : go 1 rate 5 (opts.drop 4) (1 * (atom 0 1 1 2).2) (0 + (atom 0 1 1 2).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=(1 * (atom 0 1 1 2).2)) (t:=(0 + (atom 0 1 1 2).1)) part80 part83
theorem part85 : go 1 rate 4 (opts.drop 5) ((1 * (atom 0 0 1 0).2) * (atom 0 0 1 0).2) ((0 + (atom 0 0 1 0).1) + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part86 : go 1 rate 5 (opts.drop 6) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true := by decide +kernel
theorem part87 : go 1 rate 5 (opts.drop 5) (1 * (atom 0 0 1 0).2) (0 + (atom 0 0 1 0).1) = true :=
  peel (n:=4) (q:=1) (f:=rate) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=(1 * (atom 0 0 1 0).2)) (t:=(0 + (atom 0 0 1 0).1)) part85 part86
theorem part88 : go 1 rate 5 (opts.drop 6) (1 * (atom 0 0 1 1).2) (0 + (atom 0 0 1 1).1) = true := by decide +kernel
theorem part89 : go 1 rate 5 (opts.drop 7) (1 * (atom 0 0 1 2).2) (0 + (atom 0 0 1 2).1) = true := by decide +kernel
theorem part90 : go 1 rate 6 (opts.drop 8) 1 0 = true := by decide +kernel
theorem part91 : go 1 rate 6 (opts.drop 7) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 0 1 2) (xs:=opts.drop 8) (p:=1) (t:=0) part89 part90
theorem part92 : go 1 rate 6 (opts.drop 6) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 0 1 1) (xs:=opts.drop 7) (p:=1) (t:=0) part88 part91
theorem part93 : go 1 rate 6 (opts.drop 5) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 0 1 0) (xs:=opts.drop 6) (p:=1) (t:=0) part87 part92
theorem part94 : go 1 rate 6 (opts.drop 4) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 1 1 2) (xs:=opts.drop 5) (p:=1) (t:=0) part84 part93
theorem part95 : go 1 rate 6 (opts.drop 3) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 1 1 1) (xs:=opts.drop 4) (p:=1) (t:=0) part79 part94
theorem part96 : go 1 rate 6 (opts.drop 2) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 1 1 0) (xs:=opts.drop 3) (p:=1) (t:=0) part70 part95
theorem part97 : go 1 rate 6 (opts.drop 1) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 0 0 1) (xs:=opts.drop 2) (p:=1) (t:=0) part55 part96
theorem part98 : go 1 rate 6 (opts.drop 0) 1 0 = true :=
  peel (n:=5) (q:=1) (f:=rate) (x:=atom 0 0 0 0) (xs:=opts.drop 1) (p:=1) (t:=0) part32 part97
theorem passed : go 1 rate 6 opts 1 0 = true := part98
#print axioms passed
end K3.OldTwelve.Q1
