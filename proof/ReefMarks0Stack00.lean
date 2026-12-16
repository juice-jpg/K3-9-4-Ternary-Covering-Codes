import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins0:Verified (Marked signs) reserveRow0:=showMarks (by decide +kernel)
theorem apart0:Verified DistinctFour reserveRow0:=showFour (by decide +kernel)
theorem far0:Verified (fun v=>21≤score v) reserveRow0:=showScore (by decide +kernel)

end K3.Fair.Reef
