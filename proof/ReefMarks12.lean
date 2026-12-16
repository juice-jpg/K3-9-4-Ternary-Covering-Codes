import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins48:Verified (Marked signs) reserveRow48:=showMarks (by decide +kernel)
theorem apart48:Verified DistinctFour reserveRow48:=showFour (by decide +kernel)
theorem far48:Verified (fun v=>21≤score v) reserveRow48:=showScore (by decide +kernel)
theorem pins49:Verified (Marked signs) reserveRow49:=showMarks (by decide +kernel)
theorem apart49:Verified DistinctFour reserveRow49:=showFour (by decide +kernel)
theorem far49:Verified (fun v=>21≤score v) reserveRow49:=showScore (by decide +kernel)
theorem pins50:Verified (Marked signs) reserveRow50:=showMarks (by decide +kernel)
theorem apart50:Verified DistinctFour reserveRow50:=showFour (by decide +kernel)
theorem far50:Verified (fun v=>21≤score v) reserveRow50:=showScore (by decide +kernel)
end K3.Fair.Reef
