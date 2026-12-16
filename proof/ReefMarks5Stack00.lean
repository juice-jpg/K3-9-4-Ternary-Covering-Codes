import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins20:Verified (Marked signs) reserveRow20:=showMarks (by decide +kernel)
theorem apart20:Verified DistinctFour reserveRow20:=showFour (by decide +kernel)
theorem far20:Verified (fun v=>21≤score v) reserveRow20:=showScore (by decide +kernel)

end K3.Fair.Reef
