import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sample3m0 : Verified (Marked ribbon3) docks3Row0:=showMarks (by decide +kernel)
theorem sample3m1 : Verified (Marked ribbon3) docks3Row1:=showMarks (by decide +kernel)

end K3.Fair.Reef
