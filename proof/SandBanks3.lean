import SandData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem newSides15 : Verified (fun v=>banks openBank docks0 v=true) largeRow15 :=audit (by decide +kernel)
theorem newSides16 : Verified (fun v=>banks openBank docks0 v=true) largeRow16 :=audit (by decide +kernel)
theorem newSides17 : Verified (fun v=>banks openBank docks0 v=true) largeRow17 :=audit (by decide +kernel)
theorem newSides18 : Verified (fun v=>banks openBank docks0 v=true) largeRow18 :=audit (by decide +kernel)
theorem newSides19 : Verified (fun v=>banks openBank docks0 v=true) largeRow19 :=audit (by decide +kernel)
theorem newReach15 : Verified (Wide 3) openBankRow15 :=showWide (by decide +kernel)
theorem newReach16 : Verified (Wide 3) openBankRow16 :=showWide (by decide +kernel)
theorem newReach17 : Verified (Wide 3) openBankRow17 :=showWide (by decide +kernel)
theorem newReach18 : Verified (Wide 3) openBankRow18 :=showWide (by decide +kernel)
theorem newReach19 : Verified (Wide 3) openBankRow19 :=showWide (by decide +kernel)
end K3.Fair.Reef
