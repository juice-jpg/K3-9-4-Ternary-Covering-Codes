import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes0 : Verified (fun q=>route q=true) openBankRow0 := audit (by decide +kernel)
theorem routes1 : Verified (fun q=>route q=true) openBankRow1 := audit (by decide +kernel)
theorem routes2 : Verified (fun q=>route q=true) openBankRow2 := audit (by decide +kernel)
theorem routes3 : Verified (fun q=>route q=true) openBankRow3 := audit (by decide +kernel)
theorem routes4 : Verified (fun q=>route q=true) openBankRow4 := audit (by decide +kernel)
theorem routes5 : Verified (fun q=>route q=true) openBankRow5 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
