import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides20 : Verified (fun v=>banks openBank docks0 v=true) largeRow20 :=audit (by decide +kernel)
theorem newSides21 : Verified (fun v=>banks openBank docks0 v=true) largeRow21 :=audit (by decide +kernel)
theorem newSides22 : Verified (fun v=>banks openBank docks0 v=true) largeRow22 :=audit (by decide +kernel)
theorem newSides23 : Verified (fun v=>banks openBank docks0 v=true) largeRow23 :=audit (by decide +kernel)
theorem newSides24 : Verified (fun v=>banks openBank docks0 v=true) largeRow24 :=audit (by decide +kernel)
theorem newReach20 : Verified (Wide 3) openBankRow20 :=showWide (by decide +kernel)
theorem newReach21 : Verified (Wide 3) openBankRow21 :=showWide (by decide +kernel)
theorem newReach22 : Verified (Wide 3) openBankRow22 :=showWide (by decide +kernel)
theorem newReach23 : Verified (Wide 3) openBankRow23 :=showWide (by decide +kernel)
theorem newReach24 : Verified (Wide 3) openBankRow24 :=showWide (by decide +kernel)
end K3.Fair.Reef
