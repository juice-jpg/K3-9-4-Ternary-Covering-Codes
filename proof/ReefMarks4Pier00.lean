import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins16:Verified (Marked signs) reserveRow16:=showMarks (by decide +kernel)
theorem apart16:Verified DistinctFour reserveRow16:=showFour (by decide +kernel)
theorem far16:Verified (fun v=>21≤score v) reserveRow16:=showScore (by decide +kernel)
theorem pins17:Verified (Marked signs) reserveRow17:=showMarks (by decide +kernel)
theorem apart17:Verified DistinctFour reserveRow17:=showFour (by decide +kernel)
theorem far17:Verified (fun v=>21≤score v) reserveRow17:=showScore (by decide +kernel)

end K3.Fair.Reef
