import FairEndStack03
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price35 : visit list6 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price36 : visit list6 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price37 : visit list6 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price38 : visit list6 4 (palette.drop 6) [⟨0,0,1,1⟩]=true := by decide +kernel
theorem price39 : visit list6 4 (palette.drop 5) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[⟨0,0,1,1⟩]) price37 price38
theorem price40 : visit list6 4 (palette.drop 4) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=list6) (ys:=palette.drop 5) (xs:=[⟨0,0,1,1⟩]) price36 price39
theorem price41 : visit list6 4 (palette.drop 3) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=list6) (ys:=palette.drop 4) (xs:=[⟨0,0,1,1⟩]) price35 price40
theorem price42 : visit list6 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,2⟩]=true := by decide +kernel

end K3.Fair.Four
