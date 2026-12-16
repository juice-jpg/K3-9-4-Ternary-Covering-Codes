import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deep5 : Verified (fun v=>22≤score v) reefsRow5 :=showScore (by decide +kernel)
theorem deep6 : Verified (fun v=>22≤score v) reefsRow6 :=showScore (by decide +kernel)
theorem deep7 : Verified (fun v=>22≤score v) reefsRow7 :=showScore (by decide +kernel)
theorem deep8 : Verified (fun v=>22≤score v) reefsRow8 :=showScore (by decide +kernel)
theorem deep9 : Verified (fun v=>22≤score v) reefsRow9 :=showScore (by decide +kernel)
theorem intoReefs5 : Verified (Alive reefs) openBankRow5 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs6 : Verified (Alive reefs) openBankRow6 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs7 : Verified (Alive reefs) openBankRow7 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs8 : Verified (Alive reefs) openBankRow8 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoReefs9 : Verified (Alive reefs) openBankRow9 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks5 : Verified (Alive reefs) docks3Row5 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks6 : Verified (Alive reefs) docks3Row6 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
theorem intoDocks7 : Verified (Alive reefs) docks3Row7 :=audit (P:=fun v=>shows v reefs) (by decide +kernel)
end K3.Fair.Reef
