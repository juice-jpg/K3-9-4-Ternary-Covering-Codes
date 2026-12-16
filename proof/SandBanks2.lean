import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides10 : Verified (fun v=>banks openBank docks0 v=true) largeRow10 :=audit (by decide +kernel)
theorem newSides11 : Verified (fun v=>banks openBank docks0 v=true) largeRow11 :=audit (by decide +kernel)
theorem newSides12 : Verified (fun v=>banks openBank docks0 v=true) largeRow12 :=audit (by decide +kernel)
theorem newSides13 : Verified (fun v=>banks openBank docks0 v=true) largeRow13 :=audit (by decide +kernel)
theorem newSides14 : Verified (fun v=>banks openBank docks0 v=true) largeRow14 :=audit (by decide +kernel)
theorem newReach10 : Verified (Wide 3) openBankRow10 :=showWide (by decide +kernel)
theorem newReach11 : Verified (Wide 3) openBankRow11 :=showWide (by decide +kernel)
theorem newReach12 : Verified (Wide 3) openBankRow12 :=showWide (by decide +kernel)
theorem newReach13 : Verified (Wide 3) openBankRow13 :=showWide (by decide +kernel)
theorem newReach14 : Verified (Wide 3) openBankRow14 :=showWide (by decide +kernel)
end K3.Fair.Reef
