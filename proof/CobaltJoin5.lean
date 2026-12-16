import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes30 : Verified (fun q=>route q=true) openBankRow30 := audit (by decide +kernel)
theorem routes31 : Verified (fun q=>route q=true) openBankRow31 := audit (by decide +kernel)
theorem routes32 : Verified (fun q=>route q=true) openBankRow32 := audit (by decide +kernel)
theorem routes33 : Verified (fun q=>route q=true) openBankRow33 := audit (by decide +kernel)
theorem routes34 : Verified (fun q=>route q=true) openBankRow34 := audit (by decide +kernel)
theorem routes35 : Verified (fun q=>route q=true) openBankRow35 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
