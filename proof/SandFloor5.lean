import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep25 : Verified (fun v=>22≤score v) reefsRow25 :=showScore (by decide +kernel)
theorem deep26 : Verified (fun v=>22≤score v) reefsRow26 :=showScore (by decide +kernel)
theorem deep27 : Verified (fun v=>22≤score v) reefsRow27 :=showScore (by decide +kernel)
theorem deep28 : Verified (fun v=>22≤score v) reefsRow28 :=showScore (by decide +kernel)
theorem deep29 : Verified (fun v=>22≤score v) reefsRow29 :=showScore (by decide +kernel)
theorem intoReefs25 : Verified (Alive reefs) openBankRow25 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs26 : Verified (Alive reefs) openBankRow26 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs27 : Verified (Alive reefs) openBankRow27 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs28 : Verified (Alive reefs) openBankRow28 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs29 : Verified (Alive reefs) openBankRow29 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
