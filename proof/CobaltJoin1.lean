import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes6 : Verified (fun q=>route q=true) openBankRow6 := audit (by decide +kernel)
theorem routes7 : Verified (fun q=>route q=true) openBankRow7 := audit (by decide +kernel)
theorem routes8 : Verified (fun q=>route q=true) openBankRow8 := audit (by decide +kernel)
theorem routes9 : Verified (fun q=>route q=true) openBankRow9 := audit (by decide +kernel)
theorem routes10 : Verified (fun q=>route q=true) openBankRow10 := audit (by decide +kernel)
theorem routes11 : Verified (fun q=>route q=true) openBankRow11 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
