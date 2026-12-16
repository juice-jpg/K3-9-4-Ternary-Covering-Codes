import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins32:Verified (Marked signs) reserveRow32:=showMarks (by decide +kernel)
theorem apart32:Verified DistinctFour reserveRow32:=showFour (by decide +kernel)
theorem far32:Verified (fun v=>21≤score v) reserveRow32:=showScore (by decide +kernel)
theorem pins33:Verified (Marked signs) reserveRow33:=showMarks (by decide +kernel)
theorem apart33:Verified DistinctFour reserveRow33:=showFour (by decide +kernel)
theorem far33:Verified (fun v=>21≤score v) reserveRow33:=showScore (by decide +kernel)

end K3.Fair.Reef
