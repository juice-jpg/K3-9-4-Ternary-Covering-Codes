import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins12:Verified (Marked signs) reserveRow12:=showMarks (by decide +kernel)
theorem apart12:Verified DistinctFour reserveRow12:=showFour (by decide +kernel)
theorem far12:Verified (fun v=>21≤score v) reserveRow12:=showScore (by decide +kernel)
theorem pins13:Verified (Marked signs) reserveRow13:=showMarks (by decide +kernel)
theorem apart13:Verified DistinctFour reserveRow13:=showFour (by decide +kernel)
theorem far13:Verified (fun v=>21≤score v) reserveRow13:=showScore (by decide +kernel)

end K3.Fair.Reef
