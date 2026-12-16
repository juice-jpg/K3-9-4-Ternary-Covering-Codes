import FairRun2Stack02
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair21 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,0,1⟩]=true := by decide +kernel
theorem pair22 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,0,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,0,1⟩]) pair20 pair21
theorem pair23 : visit (verify fetch) 4 (colors.drop 5) [⟨0,1,0,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[⟨0,1,0,1⟩]) pair19 pair22
theorem pair24 : visit (verify fetch) 4 (colors.drop 4) [⟨0,1,0,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,1⟩) (f:=verify fetch) (ys:=colors.drop 5) (xs:=[⟨0,1,0,1⟩]) pair18 pair23
theorem pair25 : visit (verify fetch) 4 (colors.drop 3) [⟨0,1,0,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,0⟩) (f:=verify fetch) (ys:=colors.drop 4) (xs:=[⟨0,1,0,1⟩]) pair17 pair24
theorem pair26 : visit (verify fetch) 4 (colors.drop 2) [⟨0,1,0,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,0,2⟩) (f:=verify fetch) (ys:=colors.drop 3) (xs:=[⟨0,1,0,1⟩]) pair16 pair25
theorem pair27 : visit (verify fetch) 4 (colors.drop 1) [⟨0,1,0,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,0,1⟩) (f:=verify fetch) (ys:=colors.drop 2) (xs:=[⟨0,1,0,1⟩]) pair15 pair26
end K3.Fair.Two
