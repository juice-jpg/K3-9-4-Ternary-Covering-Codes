import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins8:Verified (Marked signs) reserveRow8:=showMarks (by decide +kernel)
theorem apart8:Verified DistinctFour reserveRow8:=showFour (by decide +kernel)
theorem far8:Verified (fun v=>21≤score v) reserveRow8:=showScore (by decide +kernel)
theorem pins9:Verified (Marked signs) reserveRow9:=showMarks (by decide +kernel)
theorem apart9:Verified DistinctFour reserveRow9:=showFour (by decide +kernel)
theorem far9:Verified (fun v=>21≤score v) reserveRow9:=showScore (by decide +kernel)

end K3.Fair.Reef
