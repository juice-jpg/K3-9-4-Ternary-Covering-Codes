import ReefMarks2Pier00
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins10:Verified (Marked signs) reserveRow10:=showMarks (by decide +kernel)
theorem apart10:Verified DistinctFour reserveRow10:=showFour (by decide +kernel)
theorem far10:Verified (fun v=>21≤score v) reserveRow10:=showScore (by decide +kernel)
theorem pins11:Verified (Marked signs) reserveRow11:=showMarks (by decide +kernel)
theorem apart11:Verified DistinctFour reserveRow11:=showFour (by decide +kernel)
theorem far11:Verified (fun v=>21≤score v) reserveRow11:=showScore (by decide +kernel)
end K3.Fair.Reef
