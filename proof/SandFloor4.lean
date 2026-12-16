import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep20 : Verified (fun v=>22≤score v) reefsRow20 :=showScore (by decide +kernel)
theorem deep21 : Verified (fun v=>22≤score v) reefsRow21 :=showScore (by decide +kernel)
theorem deep22 : Verified (fun v=>22≤score v) reefsRow22 :=showScore (by decide +kernel)
theorem deep23 : Verified (fun v=>22≤score v) reefsRow23 :=showScore (by decide +kernel)
theorem deep24 : Verified (fun v=>22≤score v) reefsRow24 :=showScore (by decide +kernel)
theorem intoReefs20 : Verified (Alive reefs) openBankRow20 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs21 : Verified (Alive reefs) openBankRow21 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs22 : Verified (Alive reefs) openBankRow22 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs23 : Verified (Alive reefs) openBankRow23 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs24 : Verified (Alive reefs) openBankRow24 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
