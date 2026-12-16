import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem sum23x12 : Verified (fun v=>23≤score v) openBankRow12:=showScore (by decide +kernel)
theorem sum23x13 : Verified (fun v=>23≤score v) openBankRow13:=showScore (by decide +kernel)
theorem sum23x14 : Verified (fun v=>23≤score v) openBankRow14:=showScore (by decide +kernel)
theorem sum23x15 : Verified (fun v=>23≤score v) openBankRow15:=showScore (by decide +kernel)
theorem sum23x16 : Verified (fun v=>23≤score v) openBankRow16:=showScore (by decide +kernel)
theorem sum23x17 : Verified (fun v=>23≤score v) openBankRow17:=showScore (by decide +kernel)
end Marks
end K3.Fair.Reef
