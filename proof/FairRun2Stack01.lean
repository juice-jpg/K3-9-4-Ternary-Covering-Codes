import FairRun2Stack00
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem pair17 : visit (verify fetch) 3 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,1,0,1⟩]=true := by decide +kernel
theorem pair18 : visit (verify fetch) 3 (colors.drop 4) [⟨0,1,1,1⟩,⟨0,1,0,1⟩]=true := by decide +kernel

end K3.Fair.Two
