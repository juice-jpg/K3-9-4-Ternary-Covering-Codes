import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides25 : Verified (fun v=>banks large short0 v=true) reserveRow25 :=audit (by decide +kernel)
theorem sides26 : Verified (fun v=>banks large short0 v=true) reserveRow26 :=audit (by decide +kernel)
theorem sides27 : Verified (fun v=>banks large short0 v=true) reserveRow27 :=audit (by decide +kernel)
theorem sides28 : Verified (fun v=>banks large short0 v=true) reserveRow28 :=audit (by decide +kernel)
theorem sides29 : Verified (fun v=>banks large short0 v=true) reserveRow29 :=audit (by decide +kernel)
theorem reach25 : Verified (Wide 2) largeRow25 :=showWide (by decide +kernel)
theorem reach26 : Verified (Wide 2) largeRow26 :=showWide (by decide +kernel)
theorem reach27 : Verified (Wide 2) largeRow27 :=showWide (by decide +kernel)
theorem reach28 : Verified (Wide 2) largeRow28 :=showWide (by decide +kernel)
theorem reach29 : Verified (Wide 2) largeRow29 :=showWide (by decide +kernel)
end K3.Fair.Reef
