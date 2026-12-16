import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins36:Verified (Marked signs) reserveRow36:=showMarks (by decide +kernel)
theorem apart36:Verified DistinctFour reserveRow36:=showFour (by decide +kernel)
theorem far36:Verified (fun v=>21≤score v) reserveRow36:=showScore (by decide +kernel)
theorem pins37:Verified (Marked signs) reserveRow37:=showMarks (by decide +kernel)
theorem apart37:Verified DistinctFour reserveRow37:=showFour (by decide +kernel)
theorem far37:Verified (fun v=>21≤score v) reserveRow37:=showScore (by decide +kernel)

end K3.Fair.Reef
