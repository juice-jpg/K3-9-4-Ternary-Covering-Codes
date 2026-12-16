import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep35 : Verified (fun v=>22≤score v) reefsRow35 :=showScore (by decide +kernel)
theorem deep36 : Verified (fun v=>22≤score v) reefsRow36 :=showScore (by decide +kernel)
theorem deep37 : Verified (fun v=>22≤score v) reefsRow37 :=showScore (by decide +kernel)
theorem deep38 : Verified (fun v=>22≤score v) reefsRow38 :=showScore (by decide +kernel)
theorem deep39 : Verified (fun v=>22≤score v) reefsRow39 :=showScore (by decide +kernel)
theorem intoReefs35 : Verified (Alive reefs) openBankRow35 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs36 : Verified (Alive reefs) openBankRow36 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs37 : Verified (Alive reefs) openBankRow37 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs38 : Verified (Alive reefs) openBankRow38 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs39 : Verified (Alive reefs) openBankRow39 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
