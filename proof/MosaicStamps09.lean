import MosaicData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem identify8q0 : Verified (Marked plate8) pile8Row0 :=showMarks (by decide +kernel)
end Marks
end K3.Fair.Reef
