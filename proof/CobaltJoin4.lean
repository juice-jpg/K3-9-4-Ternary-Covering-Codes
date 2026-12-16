import CobaltData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes24 : Verified (fun q=>route q=true) openBankRow24 := audit (by decide +kernel)
theorem routes25 : Verified (fun q=>route q=true) openBankRow25 := audit (by decide +kernel)
theorem routes26 : Verified (fun q=>route q=true) openBankRow26 := audit (by decide +kernel)
theorem routes27 : Verified (fun q=>route q=true) openBankRow27 := audit (by decide +kernel)
theorem routes28 : Verified (fun q=>route q=true) openBankRow28 := audit (by decide +kernel)
theorem routes29 : Verified (fun q=>route q=true) openBankRow29 := audit (by decide +kernel)
end Marks
end K3.Fair.Reef
