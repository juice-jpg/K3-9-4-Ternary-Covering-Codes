import FairRun4
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair55 : visit (verify fetch) 3 (colors.drop 5) [⟨0,1,1,2⟩,⟨0,1,1,2⟩]=true := by decide +kernel
theorem pair56 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,1,2⟩]=true := by decide +kernel
theorem pair57 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,1,2⟩]=true := by decide +kernel
theorem pair58 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,1,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,1,2⟩]) pair56 pair57
theorem pair59 : visit (verify fetch) 4 (colors.drop 5) [⟨0,1,1,2⟩]=true := 
  go (n:=3) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[⟨0,1,1,2⟩]) pair55 pair58
theorem pair60 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,2,0⟩]=true := by decide +kernel
theorem pair61 : visit (verify fetch) 4 (colors.drop 7) [⟨0,1,2,0⟩]=true := by decide +kernel
theorem pair62 : visit (verify fetch) 4 (colors.drop 6) [⟨0,1,2,0⟩]=true := 
  go (n:=3) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[⟨0,1,2,0⟩]) pair60 pair61
theorem pair63 : visit (verify fetch) 5 (colors.drop 7) []=true := by decide +kernel
theorem pair64 : visit (verify fetch) 5 (colors.drop 6) []=true := 
  go (n:=4) (q:=⟨0,1,2,0⟩) (f:=verify fetch) (ys:=colors.drop 7) (xs:=[]) pair62 pair63
theorem pair65 : visit (verify fetch) 5 (colors.drop 5) []=true := 
  go (n:=4) (q:=⟨0,1,1,2⟩) (f:=verify fetch) (ys:=colors.drop 6) (xs:=[]) pair59 pair64
theorem pair66 : visit (verify fetch) 5 (colors.drop 4) []=true := 
  go (n:=4) (q:=⟨0,1,1,1⟩) (f:=verify fetch) (ys:=colors.drop 5) (xs:=[]) pair54 pair65
theorem pair67 : visit (verify fetch) 5 (colors.drop 3) []=true := 
  go (n:=4) (q:=⟨0,1,1,0⟩) (f:=verify fetch) (ys:=colors.drop 4) (xs:=[]) pair47 pair66
theorem pair68 : visit (verify fetch) 5 (colors.drop 2) []=true := 
  go (n:=4) (q:=⟨0,1,0,2⟩) (f:=verify fetch) (ys:=colors.drop 3) (xs:=[]) pair38 pair67
theorem pair69 : visit (verify fetch) 5 (colors.drop 1) []=true := 
  go (n:=4) (q:=⟨0,1,0,1⟩) (f:=verify fetch) (ys:=colors.drop 2) (xs:=[]) pair27 pair68
theorem pair70 : visit (verify fetch) 5 (colors.drop 0) []=true := 
  go (n:=4) (q:=⟨0,1,0,0⟩) (f:=verify fetch) (ys:=colors.drop 1) (xs:=[]) pair14 pair69
theorem all : visit (verify fetch) 5 colors []=true := pair70

theorem forbid {v:Quad} (h:Risk v) : False := excluded all h
#print axioms forbid
#check forbid
end K3.Fair.Two
