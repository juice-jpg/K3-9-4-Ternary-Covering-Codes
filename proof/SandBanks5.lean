import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides25 : Verified (fun v=>banks openBank docks0 v=true) largeRow25 :=audit (by decide +kernel)
theorem newSides26 : Verified (fun v=>banks openBank docks0 v=true) largeRow26 :=audit (by decide +kernel)
theorem newSides27 : Verified (fun v=>banks openBank docks0 v=true) largeRow27 :=audit (by decide +kernel)
theorem newSides28 : Verified (fun v=>banks openBank docks0 v=true) largeRow28 :=audit (by decide +kernel)
theorem newSides29 : Verified (fun v=>banks openBank docks0 v=true) largeRow29 :=audit (by decide +kernel)
theorem newReach25 : Verified (Wide 3) openBankRow25 :=showWide (by decide +kernel)
theorem newReach26 : Verified (Wide 3) openBankRow26 :=showWide (by decide +kernel)
theorem newReach27 : Verified (Wide 3) openBankRow27 :=showWide (by decide +kernel)
theorem newReach28 : Verified (Wide 3) openBankRow28 :=showWide (by decide +kernel)
theorem newReach29 : Verified (Wide 3) openBankRow29 :=showWide (by decide +kernel)
end K3.Fair.Reef
