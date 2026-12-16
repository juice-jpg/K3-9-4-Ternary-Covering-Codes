import FairRun3
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair39 : visit (verify fetch) 3 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,1,1,0⟩]=true := by decide +kernel
theorem pair40 : visit (verify fetch) 3 (colors.drop 4) [⟨0,1,1,1⟩,⟨0,1,1,0⟩]=true := by decide +kernel
theorem pair41 : visit (verify fetch) 3 (colors.drop 5) [⟨0,1,1,2⟩,⟨0,1,1,0⟩]=true := by decide +kernel
theorem pair42 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,1,0⟩]=true := by decide +kernel
theorem pair43 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,1,0⟩]=true := by decide +kernel
theorem pair44 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,1,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,1,0⟩]) pair42 pair43
theorem pair45 : visit (verify fetch) 4 (colors.drop 5) [⟨0,1,1,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[⟨0,1,1,0⟩]) pair41 pair44
theorem pair46 : visit (verify fetch) 4 (colors.drop 4) [⟨0,1,1,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,1⟩) (f:=verify fetch) (ys:=colors.drop 5) (xs:=[⟨0,1,1,0⟩]) pair40 pair45
theorem pair47 : visit (verify fetch) 4 (colors.drop 3) [⟨0,1,1,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,0⟩) (f:=verify fetch) (ys:=colors.drop 4) (xs:=[⟨0,1,1,0⟩]) pair39 pair46
theorem pair48 : visit (verify fetch) 3 (colors.drop 4) [⟨0,1,1,1⟩,⟨0,1,1,1⟩]=true := by decide +kernel
theorem pair49 : visit (verify fetch) 3 (colors.drop 5) [⟨0,1,1,2⟩,⟨0,1,1,1⟩]=true := by decide +kernel
theorem pair50 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,1,1⟩]=true := by decide +kernel
theorem pair51 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,1,1⟩]=true := by decide +kernel
theorem pair52 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,1,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,1,1⟩]) pair50 pair51
theorem pair53 : visit (verify fetch) 4 (colors.drop 5) [⟨0,1,1,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[⟨0,1,1,1⟩]) pair49 pair52
theorem pair54 : visit (verify fetch) 4 (colors.drop 4) [⟨0,1,1,1⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,1⟩) (f:=verify fetch) (ys:=colors.drop 5) (xs:=[⟨0,1,1,1⟩]) pair48 pair53
end K3.Fair.Two
