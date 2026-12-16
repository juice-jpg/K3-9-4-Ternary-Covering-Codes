import ReefMarks7Pier00
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins30:Verified (Marked signs) reserveRow30:=showMarks (by decide +kernel)
theorem apart30:Verified DistinctFour reserveRow30:=showFour (by decide +kernel)
theorem far30:Verified (fun v=>21≤score v) reserveRow30:=showScore (by decide +kernel)
theorem pins31:Verified (Marked signs) reserveRow31:=showMarks (by decide +kernel)
theorem apart31:Verified DistinctFour reserveRow31:=showFour (by decide +kernel)
theorem far31:Verified (fun v=>21≤score v) reserveRow31:=showScore (by decide +kernel)
end K3.Fair.Reef
