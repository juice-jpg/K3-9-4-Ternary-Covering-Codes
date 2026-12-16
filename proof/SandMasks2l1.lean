import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sample2m4 : Verified (Marked ribbon2) docks2Row4:=showMarks (by decide +kernel)
theorem sample2m5 : Verified (Marked ribbon2) docks2Row5:=showMarks (by decide +kernel)
theorem sample2m6 : Verified (Marked ribbon2) docks2Row6:=showMarks (by decide +kernel)
theorem sample2m7 : Verified (Marked ribbon2) docks2Row7:=showMarks (by decide +kernel)
end K3.Fair.Reef
