import FairData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price0 : visit list6 2 (palette.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price1 : visit list6 3 (palette.drop 1) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price2 : visit list6 3 (palette.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := 
  peel (n:=2) (q:=⟨0,0,0,0⟩) (f:=list6) (ys:=palette.drop 1) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) price0 price1
theorem price3 : visit list6 3 (palette.drop 1) [⟨0,0,0,1⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price4 : visit list6 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price5 : visit list6 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price6 : visit list6 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price7 : visit list6 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel

end K3.Fair.Four
