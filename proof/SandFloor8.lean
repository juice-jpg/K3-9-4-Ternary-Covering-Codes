import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep40 : Verified (fun v=>22≤score v) reefsRow40 :=showScore (by decide +kernel)
theorem deep41 : Verified (fun v=>22≤score v) reefsRow41 :=showScore (by decide +kernel)
theorem deep42 : Verified (fun v=>22≤score v) reefsRow42 :=showScore (by decide +kernel)
theorem deep43 : Verified (fun v=>22≤score v) reefsRow43 :=showScore (by decide +kernel)
theorem deep44 : Verified (fun v=>22≤score v) reefsRow44 :=showScore (by decide +kernel)
end K3.Fair.Reef
