import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep10 : Verified (fun v=>22≤score v) reefsRow10 :=showScore (by decide +kernel)
theorem deep11 : Verified (fun v=>22≤score v) reefsRow11 :=showScore (by decide +kernel)
theorem deep12 : Verified (fun v=>22≤score v) reefsRow12 :=showScore (by decide +kernel)
theorem deep13 : Verified (fun v=>22≤score v) reefsRow13 :=showScore (by decide +kernel)
theorem deep14 : Verified (fun v=>22≤score v) reefsRow14 :=showScore (by decide +kernel)
theorem intoReefs10 : Verified (Alive reefs) openBankRow10 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs11 : Verified (Alive reefs) openBankRow11 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs12 : Verified (Alive reefs) openBankRow12 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs13 : Verified (Alive reefs) openBankRow13 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs14 : Verified (Alive reefs) openBankRow14 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
