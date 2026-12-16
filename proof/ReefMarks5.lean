import ReefMarks5Stack02
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins23:Verified (Marked signs) reserveRow23:=showMarks (by decide +kernel)
theorem apart23:Verified DistinctFour reserveRow23:=showFour (by decide +kernel)
theorem far23:Verified (fun v=>21≤score v) reserveRow23:=showScore (by decide +kernel)
end K3.Fair.Reef
