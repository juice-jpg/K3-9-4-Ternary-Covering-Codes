import FairRun2Stack01
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair19 : visit (verify fetch) 3 (colors.drop 5) [⟨0,1,1,2⟩,⟨0,1,0,1⟩]=true := by decide +kernel
theorem pair20 : visit (verify fetch) 3 (colors.drop 6) [⟨0,1,2,0⟩,⟨0,1,0,1⟩]=true := by decide +kernel

end K3.Fair.Two
