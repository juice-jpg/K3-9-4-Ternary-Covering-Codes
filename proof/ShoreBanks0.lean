import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides0 : Verified (fun v=>banks large short0 v=true) reserveRow0 :=audit (by decide +kernel)
theorem sides1 : Verified (fun v=>banks large short0 v=true) reserveRow1 :=audit (by decide +kernel)
theorem sides2 : Verified (fun v=>banks large short0 v=true) reserveRow2 :=audit (by decide +kernel)
theorem sides3 : Verified (fun v=>banks large short0 v=true) reserveRow3 :=audit (by decide +kernel)
theorem sides4 : Verified (fun v=>banks large short0 v=true) reserveRow4 :=audit (by decide +kernel)
theorem reach0 : Verified (Wide 2) largeRow0 :=showWide (by decide +kernel)
theorem reach1 : Verified (Wide 2) largeRow1 :=showWide (by decide +kernel)
theorem reach2 : Verified (Wide 2) largeRow2 :=showWide (by decide +kernel)
theorem reach3 : Verified (Wide 2) largeRow3 :=showWide (by decide +kernel)
theorem reach4 : Verified (Wide 2) largeRow4 :=showWide (by decide +kernel)
end K3.Fair.Reef
