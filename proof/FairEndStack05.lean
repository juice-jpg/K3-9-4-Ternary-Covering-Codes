import FairEndStack04
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price43 : visit list6 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,2⟩]=true := by decide +kernel
theorem price44 : visit list6 4 (palette.drop 6) [⟨0,0,1,2⟩]=true := by decide +kernel
theorem price45 : visit list6 4 (palette.drop 5) [⟨0,0,1,2⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[⟨0,0,1,2⟩]) price43 price44
theorem price46 : visit list6 4 (palette.drop 4) [⟨0,0,1,2⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=list6) (ys:=palette.drop 5) (xs:=[⟨0,0,1,2⟩]) price42 price45
theorem price47 : visit list6 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem price48 : visit list6 4 (palette.drop 6) [⟨0,1,0,0⟩]=true := by decide +kernel
theorem price49 : visit list6 4 (palette.drop 5) [⟨0,1,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[⟨0,1,0,0⟩]) price47 price48

end K3.Fair.Four
