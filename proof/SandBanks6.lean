import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides30 : Verified (fun v=>banks openBank docks0 v=true) largeRow30 :=audit (by decide +kernel)
theorem newSides31 : Verified (fun v=>banks openBank docks0 v=true) largeRow31 :=audit (by decide +kernel)
theorem newSides32 : Verified (fun v=>banks openBank docks0 v=true) largeRow32 :=audit (by decide +kernel)
theorem newSides33 : Verified (fun v=>banks openBank docks0 v=true) largeRow33 :=audit (by decide +kernel)
theorem newSides34 : Verified (fun v=>banks openBank docks0 v=true) largeRow34 :=audit (by decide +kernel)
theorem newReach30 : Verified (Wide 3) openBankRow30 :=showWide (by decide +kernel)
theorem newReach31 : Verified (Wide 3) openBankRow31 :=showWide (by decide +kernel)
theorem newReach32 : Verified (Wide 3) openBankRow32 :=showWide (by decide +kernel)
theorem newReach33 : Verified (Wide 3) openBankRow33 :=showWide (by decide +kernel)
theorem newReach34 : Verified (Wide 3) openBankRow34 :=showWide (by decide +kernel)
end K3.Fair.Reef
