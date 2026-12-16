import LagoonCases
import LagoonTable
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 88000000
namespace K3.Fair.Lagoon
theorem check0 : OldSixBill.visit (probe table kept0) 3 [⟨0,0,1,1⟩,⟨0,0,1,2⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,2⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩] [⟨0,0,1,1⟩,⟨0,0,1,1⟩,⟨0,0,1,1⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem check1 : OldSixBill.visit (probe table kept0) 4 [⟨0,0,1,2⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,2⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩] [⟨0,0,1,1⟩,⟨0,0,1,1⟩,⟨0,0,1,1⟩]=true := by decide +kernel
end K3.Fair.Lagoon
