import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides30 : Verified (fun v=>banks large short0 v=true) reserveRow30 :=audit (by decide +kernel)
theorem sides31 : Verified (fun v=>banks large short0 v=true) reserveRow31 :=audit (by decide +kernel)
theorem sides32 : Verified (fun v=>banks large short0 v=true) reserveRow32 :=audit (by decide +kernel)
theorem sides33 : Verified (fun v=>banks large short0 v=true) reserveRow33 :=audit (by decide +kernel)
theorem sides34 : Verified (fun v=>banks large short0 v=true) reserveRow34 :=audit (by decide +kernel)
theorem reach30 : Verified (Wide 2) largeRow30 :=showWide (by decide +kernel)
theorem reach31 : Verified (Wide 2) largeRow31 :=showWide (by decide +kernel)
theorem reach32 : Verified (Wide 2) largeRow32 :=showWide (by decide +kernel)
theorem reach33 : Verified (Wide 2) largeRow33 :=showWide (by decide +kernel)
theorem reach34 : Verified (Wide 2) largeRow34 :=showWide (by decide +kernel)
end K3.Fair.Reef
