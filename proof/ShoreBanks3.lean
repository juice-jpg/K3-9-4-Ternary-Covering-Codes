import ShoreData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem sides15 : Verified (fun v=>banks large short0 v=true) reserveRow15 :=audit (by decide +kernel)
theorem sides16 : Verified (fun v=>banks large short0 v=true) reserveRow16 :=audit (by decide +kernel)
theorem sides17 : Verified (fun v=>banks large short0 v=true) reserveRow17 :=audit (by decide +kernel)
theorem sides18 : Verified (fun v=>banks large short0 v=true) reserveRow18 :=audit (by decide +kernel)
theorem sides19 : Verified (fun v=>banks large short0 v=true) reserveRow19 :=audit (by decide +kernel)
theorem reach15 : Verified (Wide 2) largeRow15 :=showWide (by decide +kernel)
theorem reach16 : Verified (Wide 2) largeRow16 :=showWide (by decide +kernel)
theorem reach17 : Verified (Wide 2) largeRow17 :=showWide (by decide +kernel)
theorem reach18 : Verified (Wide 2) largeRow18 :=showWide (by decide +kernel)
theorem reach19 : Verified (Wide 2) largeRow19 :=showWide (by decide +kernel)
end K3.Fair.Reef
