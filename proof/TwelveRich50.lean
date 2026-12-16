import TwelveRich50Stack04
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich.N5
set_option maxHeartbeats 52000000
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
end K3.OldTwelve.Rich.N5
