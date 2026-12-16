import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides40 : Verified (fun v=>banks large short0 v=true) reserveRow40 :=audit (by decide +kernel)
theorem sides41 : Verified (fun v=>banks large short0 v=true) reserveRow41 :=audit (by decide +kernel)
theorem sides42 : Verified (fun v=>banks large short0 v=true) reserveRow42 :=audit (by decide +kernel)
theorem sides43 : Verified (fun v=>banks large short0 v=true) reserveRow43 :=audit (by decide +kernel)
theorem sides44 : Verified (fun v=>banks large short0 v=true) reserveRow44 :=audit (by decide +kernel)
theorem reach40 : Verified (Wide 2) largeRow40 :=showWide (by decide +kernel)
theorem reach41 : Verified (Wide 2) largeRow41 :=showWide (by decide +kernel)
theorem reach42 : Verified (Wide 2) largeRow42 :=showWide (by decide +kernel)
theorem reach43 : Verified (Wide 2) largeRow43 :=showWide (by decide +kernel)
theorem reach44 : Verified (Wide 2) largeRow44 :=showWide (by decide +kernel)
end K3.Fair.Reef
