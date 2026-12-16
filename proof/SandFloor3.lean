import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep15 : Verified (fun v=>22≤score v) reefsRow15 :=showScore (by decide +kernel)
theorem deep16 : Verified (fun v=>22≤score v) reefsRow16 :=showScore (by decide +kernel)
theorem deep17 : Verified (fun v=>22≤score v) reefsRow17 :=showScore (by decide +kernel)
theorem deep18 : Verified (fun v=>22≤score v) reefsRow18 :=showScore (by decide +kernel)
theorem deep19 : Verified (fun v=>22≤score v) reefsRow19 :=showScore (by decide +kernel)
theorem intoReefs15 : Verified (Alive reefs) openBankRow15 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs16 : Verified (Alive reefs) openBankRow16 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs17 : Verified (Alive reefs) openBankRow17 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs18 : Verified (Alive reefs) openBankRow18 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs19 : Verified (Alive reefs) openBankRow19 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
