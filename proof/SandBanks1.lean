import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides5 : Verified (fun v=>banks openBank docks0 v=true) largeRow5 :=audit (by decide +kernel)
theorem newSides6 : Verified (fun v=>banks openBank docks0 v=true) largeRow6 :=audit (by decide +kernel)
theorem newSides7 : Verified (fun v=>banks openBank docks0 v=true) largeRow7 :=audit (by decide +kernel)
theorem newSides8 : Verified (fun v=>banks openBank docks0 v=true) largeRow8 :=audit (by decide +kernel)
theorem newSides9 : Verified (fun v=>banks openBank docks0 v=true) largeRow9 :=audit (by decide +kernel)
theorem newReach5 : Verified (Wide 3) openBankRow5 :=showWide (by decide +kernel)
theorem newReach6 : Verified (Wide 3) openBankRow6 :=showWide (by decide +kernel)
theorem newReach7 : Verified (Wide 3) openBankRow7 :=showWide (by decide +kernel)
theorem newReach8 : Verified (Wide 3) openBankRow8 :=showWide (by decide +kernel)
theorem newReach9 : Verified (Wide 3) openBankRow9 :=showWide (by decide +kernel)
end K3.Fair.Reef
