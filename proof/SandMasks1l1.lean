import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sample1m4 : Verified (Marked ribbon1) docks1Row4:=showMarks (by decide +kernel)
theorem sample1m5 : Verified (Marked ribbon1) docks1Row5:=showMarks (by decide +kernel)
theorem sample1m6 : Verified (Marked ribbon1) docks1Row6:=showMarks (by decide +kernel)
theorem sample1m7 : Verified (Marked ribbon1) docks1Row7:=showMarks (by decide +kernel)
end K3.Fair.Reef
