import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides0 : Verified (fun v=>banks openBank docks0 v=true) largeRow0 :=audit (by decide +kernel)
theorem newSides1 : Verified (fun v=>banks openBank docks0 v=true) largeRow1 :=audit (by decide +kernel)
theorem newSides2 : Verified (fun v=>banks openBank docks0 v=true) largeRow2 :=audit (by decide +kernel)
theorem newSides3 : Verified (fun v=>banks openBank docks0 v=true) largeRow3 :=audit (by decide +kernel)
theorem newSides4 : Verified (fun v=>banks openBank docks0 v=true) largeRow4 :=audit (by decide +kernel)
theorem newReach0 : Verified (Wide 3) openBankRow0 :=showWide (by decide +kernel)
theorem newReach1 : Verified (Wide 3) openBankRow1 :=showWide (by decide +kernel)
theorem newReach2 : Verified (Wide 3) openBankRow2 :=showWide (by decide +kernel)
theorem newReach3 : Verified (Wide 3) openBankRow3 :=showWide (by decide +kernel)
theorem newReach4 : Verified (Wide 3) openBankRow4 :=showWide (by decide +kernel)
end K3.Fair.Reef
