import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes12 : Verified (fun q=>route q=true) openBankRow12 := audit (by decide +kernel)
theorem routes13 : Verified (fun q=>route q=true) openBankRow13 := audit (by decide +kernel)
theorem routes14 : Verified (fun q=>route q=true) openBankRow14 := audit (by decide +kernel)
theorem routes15 : Verified (fun q=>route q=true) openBankRow15 := audit (by decide +kernel)
theorem routes16 : Verified (fun q=>route q=true) openBankRow16 := audit (by decide +kernel)
theorem routes17 : Verified (fun q=>route q=true) openBankRow17 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
