import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides35 : Verified (fun v=>banks large short0 v=true) reserveRow35 :=audit (by decide +kernel)
theorem sides36 : Verified (fun v=>banks large short0 v=true) reserveRow36 :=audit (by decide +kernel)
theorem sides37 : Verified (fun v=>banks large short0 v=true) reserveRow37 :=audit (by decide +kernel)
theorem sides38 : Verified (fun v=>banks large short0 v=true) reserveRow38 :=audit (by decide +kernel)
theorem sides39 : Verified (fun v=>banks large short0 v=true) reserveRow39 :=audit (by decide +kernel)
theorem reach35 : Verified (Wide 2) largeRow35 :=showWide (by decide +kernel)
theorem reach36 : Verified (Wide 2) largeRow36 :=showWide (by decide +kernel)
theorem reach37 : Verified (Wide 2) largeRow37 :=showWide (by decide +kernel)
theorem reach38 : Verified (Wide 2) largeRow38 :=showWide (by decide +kernel)
theorem reach39 : Verified (Wide 2) largeRow39 :=showWide (by decide +kernel)
end K3.Fair.Reef
