import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides5 : Verified (fun v=>banks large short0 v=true) reserveRow5 :=audit (by decide +kernel)
theorem sides6 : Verified (fun v=>banks large short0 v=true) reserveRow6 :=audit (by decide +kernel)
theorem sides7 : Verified (fun v=>banks large short0 v=true) reserveRow7 :=audit (by decide +kernel)
theorem sides8 : Verified (fun v=>banks large short0 v=true) reserveRow8 :=audit (by decide +kernel)
theorem sides9 : Verified (fun v=>banks large short0 v=true) reserveRow9 :=audit (by decide +kernel)
theorem reach5 : Verified (Wide 2) largeRow5 :=showWide (by decide +kernel)
theorem reach6 : Verified (Wide 2) largeRow6 :=showWide (by decide +kernel)
theorem reach7 : Verified (Wide 2) largeRow7 :=showWide (by decide +kernel)
theorem reach8 : Verified (Wide 2) largeRow8 :=showWide (by decide +kernel)
theorem reach9 : Verified (Wide 2) largeRow9 :=showWide (by decide +kernel)
end K3.Fair.Reef
