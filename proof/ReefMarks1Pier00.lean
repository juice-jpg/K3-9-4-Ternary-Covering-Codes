import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins4:Verified (Marked signs) reserveRow4:=showMarks (by decide +kernel)
theorem apart4:Verified DistinctFour reserveRow4:=showFour (by decide +kernel)
theorem far4:Verified (fun v=>21≤score v) reserveRow4:=showScore (by decide +kernel)
theorem pins5:Verified (Marked signs) reserveRow5:=showMarks (by decide +kernel)
theorem apart5:Verified DistinctFour reserveRow5:=showFour (by decide +kernel)
theorem far5:Verified (fun v=>21≤score v) reserveRow5:=showScore (by decide +kernel)

end K3.Fair.Reef
