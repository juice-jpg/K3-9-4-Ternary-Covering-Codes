import FairRun2
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair28 : visit (verify fetch) 3 (colors.drop 2) [⟨0,1,0,2⟩,⟨0,1,0,2⟩]=true := by decide +kernel
theorem pair29 : visit (verify fetch) 3 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,1,0,2⟩]=true := by decide +kernel
theorem pair30 : visit (verify fetch) 3 (colors.drop 4) [⟨0,1,1,1⟩,⟨0,1,0,2⟩]=true := by decide +kernel
theorem pair31 : visit (verify fetch) 3 (colors.drop 5) [⟨0,1,1,2⟩,⟨0,1,0,2⟩]=true := by decide +kernel
theorem pair32 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,0,2⟩]=true := by decide +kernel
theorem pair33 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,0,2⟩]=true := by decide +kernel
theorem pair34 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,0,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,0,2⟩]) pair32 pair33
theorem pair35 : visit (verify fetch) 4 (colors.drop 5) [⟨0,1,0,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[⟨0,1,0,2⟩]) pair31 pair34
theorem pair36 : visit (verify fetch) 4 (colors.drop 4) [⟨0,1,0,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,1⟩) (f:=verify fetch) (ys:=colors.drop 5) (xs:=[⟨0,1,0,2⟩]) pair30 pair35
theorem pair37 : visit (verify fetch) 4 (colors.drop 3) [⟨0,1,0,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,0⟩) (f:=verify fetch) (ys:=colors.drop 4) (xs:=[⟨0,1,0,2⟩]) pair29 pair36
theorem pair38 : visit (verify fetch) 4 (colors.drop 2) [⟨0,1,0,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,0,2⟩) (f:=verify fetch) (ys:=colors.drop 3) (xs:=[⟨0,1,0,2⟩]) pair28 pair37
end K3.Fair.Two
