import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins28:Verified (Marked signs) reserveRow28:=showMarks (by decide +kernel)
theorem apart28:Verified DistinctFour reserveRow28:=showFour (by decide +kernel)
theorem far28:Verified (fun v=>21≤score v) reserveRow28:=showScore (by decide +kernel)
theorem pins29:Verified (Marked signs) reserveRow29:=showMarks (by decide +kernel)
theorem apart29:Verified DistinctFour reserveRow29:=showFour (by decide +kernel)
theorem far29:Verified (fun v=>21≤score v) reserveRow29:=showScore (by decide +kernel)

end K3.Fair.Reef
