import ReefReserved
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem pins24:Verified (Marked signs) reserveRow24:=showMarks (by decide +kernel)
theorem apart24:Verified DistinctFour reserveRow24:=showFour (by decide +kernel)
theorem far24:Verified (fun v=>21≤score v) reserveRow24:=showScore (by decide +kernel)
theorem pins25:Verified (Marked signs) reserveRow25:=showMarks (by decide +kernel)
theorem apart25:Verified DistinctFour reserveRow25:=showFour (by decide +kernel)
theorem far25:Verified (fun v=>21≤score v) reserveRow25:=showScore (by decide +kernel)

end K3.Fair.Reef
