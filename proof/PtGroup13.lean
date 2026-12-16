import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry60 : cost (canon 6 0 2) 0 0 4 ≤ 11*(6+0) := by decide +kernel
theorem ptentry61 : cost (canon 6 1 1) 0 0 4 ≤ 11*(6+1) := by decide +kernel
theorem ptentry62 : cost (canon 6 2 0) 0 0 4 ≤ 11*(6+2) := by decide +kernel
end K3.Double
