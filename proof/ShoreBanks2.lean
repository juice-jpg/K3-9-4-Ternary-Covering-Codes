import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides10 : Verified (fun v=>banks large short0 v=true) reserveRow10 :=audit (by decide +kernel)
theorem sides11 : Verified (fun v=>banks large short0 v=true) reserveRow11 :=audit (by decide +kernel)
theorem sides12 : Verified (fun v=>banks large short0 v=true) reserveRow12 :=audit (by decide +kernel)
theorem sides13 : Verified (fun v=>banks large short0 v=true) reserveRow13 :=audit (by decide +kernel)
theorem sides14 : Verified (fun v=>banks large short0 v=true) reserveRow14 :=audit (by decide +kernel)
theorem reach10 : Verified (Wide 2) largeRow10 :=showWide (by decide +kernel)
theorem reach11 : Verified (Wide 2) largeRow11 :=showWide (by decide +kernel)
theorem reach12 : Verified (Wide 2) largeRow12 :=showWide (by decide +kernel)
theorem reach13 : Verified (Wide 2) largeRow13 :=showWide (by decide +kernel)
theorem reach14 : Verified (Wide 2) largeRow14 :=showWide (by decide +kernel)
end K3.Fair.Reef
