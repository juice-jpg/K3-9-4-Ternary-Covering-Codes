import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides50 : Verified (fun v=>banks large short0 v=true) reserveRow50 :=audit (by decide +kernel)
end K3.Fair.Reef
