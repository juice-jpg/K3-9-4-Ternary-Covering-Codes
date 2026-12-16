import FairEndStack01
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price15 : visit list6 3 (palette.drop 1) [⟨0,0,0,1⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price16 : visit list6 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price17 : visit list6 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price18 : visit list6 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price19 : visit list6 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price20 : visit list6 4 (palette.drop 6) [⟨0,0,0,1⟩]=true := by decide +kernel
theorem price21 : visit list6 4 (palette.drop 5) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[⟨0,0,0,1⟩]) price19 price20
theorem price22 : visit list6 4 (palette.drop 4) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=list6) (ys:=palette.drop 5) (xs:=[⟨0,0,0,1⟩]) price18 price21
theorem price23 : visit list6 4 (palette.drop 3) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=list6) (ys:=palette.drop 4) (xs:=[⟨0,0,0,1⟩]) price17 price22
theorem price24 : visit list6 4 (palette.drop 2) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=list6) (ys:=palette.drop 3) (xs:=[⟨0,0,0,1⟩]) price16 price23
theorem price25 : visit list6 4 (palette.drop 1) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,1⟩) (f:=list6) (ys:=palette.drop 2) (xs:=[⟨0,0,0,1⟩]) price15 price24

end K3.Fair.Four
