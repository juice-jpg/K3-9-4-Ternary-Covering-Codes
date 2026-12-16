import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes36 : Verified (fun q=>route q=true) openBankRow36 := audit (by decide +kernel)
theorem routes37 : Verified (fun q=>route q=true) openBankRow37 := audit (by decide +kernel)
theorem routes38 : Verified (fun q=>route q=true) openBankRow38 := audit (by decide +kernel)
theorem routes39 : Verified (fun q=>route q=true) openBankRow39 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
