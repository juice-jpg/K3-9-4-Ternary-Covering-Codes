import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep0 : Verified (fun v=>22≤score v) reefsRow0 :=showScore (by decide +kernel)
theorem deep1 : Verified (fun v=>22≤score v) reefsRow1 :=showScore (by decide +kernel)
theorem deep2 : Verified (fun v=>22≤score v) reefsRow2 :=showScore (by decide +kernel)
theorem deep3 : Verified (fun v=>22≤score v) reefsRow3 :=showScore (by decide +kernel)
theorem deep4 : Verified (fun v=>22≤score v) reefsRow4 :=showScore (by decide +kernel)
theorem intoReefs0 : Verified (Alive reefs) openBankRow0 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs1 : Verified (Alive reefs) openBankRow1 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs2 : Verified (Alive reefs) openBankRow2 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs3 : Verified (Alive reefs) openBankRow3 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs4 : Verified (Alive reefs) openBankRow4 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks0 : Verified (Alive reefs) docks3Row0 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks1 : Verified (Alive reefs) docks3Row1 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks2 : Verified (Alive reefs) docks3Row2 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks3 : Verified (Alive reefs) docks3Row3 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks4 : Verified (Alive reefs) docks3Row4 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
