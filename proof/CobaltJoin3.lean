import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes18 : Verified (fun q=>route q=true) openBankRow18 := audit (by decide +kernel)
theorem routes19 : Verified (fun q=>route q=true) openBankRow19 := audit (by decide +kernel)
theorem routes20 : Verified (fun q=>route q=true) openBankRow20 := audit (by decide +kernel)
theorem routes21 : Verified (fun q=>route q=true) openBankRow21 := audit (by decide +kernel)
theorem routes22 : Verified (fun q=>route q=true) openBankRow22 := audit (by decide +kernel)
theorem routes23 : Verified (fun q=>route q=true) openBankRow23 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
