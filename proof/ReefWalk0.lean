import ReefTable
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000
namespace K3.Fair.Reef
theorem check0 : Order.visit table 3 [⟨0,0,0,0⟩,⟨0,0,0,1⟩,⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,0,1,2⟩,⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,2⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩] [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem check1 : Order.visit table 3 [⟨0,0,0,1⟩,⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,0,1,2⟩,⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,2⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩] [⟨0,0,0,1⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem check2 : Order.visit table 3 [⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,0,1,2⟩,⟨0,1,0,0⟩,⟨0,1,0,1⟩,⟨0,1,0,2⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨0,1,1,2⟩,⟨0,1,2,0⟩,⟨0,1,2,1⟩,⟨0,1,2,2⟩] [⟨0,0,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
end K3.Fair.Reef
