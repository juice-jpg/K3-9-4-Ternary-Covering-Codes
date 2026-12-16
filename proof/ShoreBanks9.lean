import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides45 : Verified (fun v=>banks large short0 v=true) reserveRow45 :=audit (by decide +kernel)
theorem sides46 : Verified (fun v=>banks large short0 v=true) reserveRow46 :=audit (by decide +kernel)
theorem sides47 : Verified (fun v=>banks large short0 v=true) reserveRow47 :=audit (by decide +kernel)
theorem sides48 : Verified (fun v=>banks large short0 v=true) reserveRow48 :=audit (by decide +kernel)
theorem sides49 : Verified (fun v=>banks large short0 v=true) reserveRow49 :=audit (by decide +kernel)
theorem reach45 : Verified (Wide 2) largeRow45 :=showWide (by decide +kernel)
theorem reach46 : Verified (Wide 2) largeRow46 :=showWide (by decide +kernel)
theorem reach47 : Verified (Wide 2) largeRow47 :=showWide (by decide +kernel)
theorem reach48 : Verified (Wide 2) largeRow48 :=showWide (by decide +kernel)
end K3.Fair.Reef
