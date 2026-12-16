import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep30 : Verified (fun v=>22≤score v) reefsRow30 :=showScore (by decide +kernel)
theorem deep31 : Verified (fun v=>22≤score v) reefsRow31 :=showScore (by decide +kernel)
theorem deep32 : Verified (fun v=>22≤score v) reefsRow32 :=showScore (by decide +kernel)
theorem deep33 : Verified (fun v=>22≤score v) reefsRow33 :=showScore (by decide +kernel)
theorem deep34 : Verified (fun v=>22≤score v) reefsRow34 :=showScore (by decide +kernel)
theorem intoReefs30 : Verified (Alive reefs) openBankRow30 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs31 : Verified (Alive reefs) openBankRow31 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs32 : Verified (Alive reefs) openBankRow32 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs33 : Verified (Alive reefs) openBankRow33 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs34 : Verified (Alive reefs) openBankRow34 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
