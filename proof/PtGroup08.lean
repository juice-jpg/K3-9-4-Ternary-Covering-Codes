import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry30 : cost (canon 3 0 5) 0 0 4 ≤ 11*(3+0) := by decide +kernel
theorem ptentry31 : cost (canon 3 1 4) 0 0 4 ≤ 11*(3+1) := by decide +kernel
theorem ptentry32 : cost (canon 3 2 3) 0 0 4 ≤ 11*(3+2) := by decide +kernel
end K3.Double
