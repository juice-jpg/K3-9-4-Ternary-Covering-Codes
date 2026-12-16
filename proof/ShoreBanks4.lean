import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides20 : Verified (fun v=>banks large short0 v=true) reserveRow20 :=audit (by decide +kernel)
theorem sides21 : Verified (fun v=>banks large short0 v=true) reserveRow21 :=audit (by decide +kernel)
theorem sides22 : Verified (fun v=>banks large short0 v=true) reserveRow22 :=audit (by decide +kernel)
theorem sides23 : Verified (fun v=>banks large short0 v=true) reserveRow23 :=audit (by decide +kernel)
theorem sides24 : Verified (fun v=>banks large short0 v=true) reserveRow24 :=audit (by decide +kernel)
theorem reach20 : Verified (Wide 2) largeRow20 :=showWide (by decide +kernel)
theorem reach21 : Verified (Wide 2) largeRow21 :=showWide (by decide +kernel)
theorem reach22 : Verified (Wide 2) largeRow22 :=showWide (by decide +kernel)
theorem reach23 : Verified (Wide 2) largeRow23 :=showWide (by decide +kernel)
theorem reach24 : Verified (Wide 2) largeRow24 :=showWide (by decide +kernel)
end K3.Fair.Reef
