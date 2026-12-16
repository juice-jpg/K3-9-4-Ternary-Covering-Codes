import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sample2m0 : Verified (Marked ribbon2) docks2Row0:=showMarks (by decide +kernel)
theorem sample2m1 : Verified (Marked ribbon2) docks2Row1:=showMarks (by decide +kernel)
theorem sample2m2 : Verified (Marked ribbon2) docks2Row2:=showMarks (by decide +kernel)
theorem sample2m3 : Verified (Marked ribbon2) docks2Row3:=showMarks (by decide +kernel)
end K3.Fair.Reef
