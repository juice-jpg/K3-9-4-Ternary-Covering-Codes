import FairEndStack05
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price50 : visit list6 4 (palette.drop 6) [⟨0,1,0,1⟩]=true := by decide +kernel
theorem price51 : visit list6 4 (palette.drop 7) [⟨0,1,0,2⟩]=true := by decide +kernel

end K3.Fair.Four
