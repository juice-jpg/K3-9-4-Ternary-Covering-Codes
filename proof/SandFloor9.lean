import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep45 : Verified (fun v=>22≤score v) reefsRow45 :=showScore (by decide +kernel)
theorem deep46 : Verified (fun v=>22≤score v) reefsRow46 :=showScore (by decide +kernel)
end K3.Fair.Reef
