import FairEndStack02
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price26 : visit list6 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price27 : visit list6 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price28 : visit list6 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price29 : visit list6 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price30 : visit list6 4 (palette.drop 6) [⟨0,0,1,0⟩]=true := by decide +kernel
theorem price31 : visit list6 4 (palette.drop 5) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[⟨0,0,1,0⟩]) price29 price30
theorem price32 : visit list6 4 (palette.drop 4) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=list6) (ys:=palette.drop 5) (xs:=[⟨0,0,1,0⟩]) price28 price31
theorem price33 : visit list6 4 (palette.drop 3) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=list6) (ys:=palette.drop 4) (xs:=[⟨0,0,1,0⟩]) price27 price32
theorem price34 : visit list6 4 (palette.drop 2) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=list6) (ys:=palette.drop 3) (xs:=[⟨0,0,1,0⟩]) price26 price33

end K3.Fair.Four
