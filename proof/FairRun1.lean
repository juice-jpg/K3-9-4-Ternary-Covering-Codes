import FairRun0
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair2 : visit (verify fetch) 3 (colors.drop 2) [⟨0,1,0,2⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair3 : visit (verify fetch) 3 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair4 : visit (verify fetch) 3 (colors.drop 4) [⟨0,1,1,1⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair5 : visit (verify fetch) 3 (colors.drop 5) [⟨0,1,1,2⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair6 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair7 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair8 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,0,0⟩]) pair6 pair7
theorem pair9 : visit (verify fetch) 4 (colors.drop 5) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[⟨0,1,0,0⟩]) pair5 pair8
theorem pair10 : visit (verify fetch) 4 (colors.drop 4) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,1⟩) (f:=verify fetch) (ys:=colors.drop 5) (xs:=[⟨0,1,0,0⟩]) pair4 pair9
theorem pair11 : visit (verify fetch) 4 (colors.drop 3) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,0⟩) (f:=verify fetch) (ys:=colors.drop 4) (xs:=[⟨0,1,0,0⟩]) pair3 pair10
theorem pair12 : visit (verify fetch) 4 (colors.drop 2) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,0,2⟩) (f:=verify fetch) (ys:=colors.drop 3) (xs:=[⟨0,1,0,0⟩]) pair2 pair11
theorem pair13 : visit (verify fetch) 4 (colors.drop 1) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,0,1⟩) (f:=verify fetch) (ys:=colors.drop 2) (xs:=[⟨0,1,0,0⟩]) pair1 pair12
theorem pair14 : visit (verify fetch) 4 (colors.drop 0) [⟨0,1,0,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,0,0⟩) (f:=verify fetch) (ys:=colors.drop 1) (xs:=[⟨0,1,0,0⟩]) pair0 pair13
end K3.Fair.Two
