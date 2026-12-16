import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry10 : cost (canon 1 0 7) 0 0 4 ≤ 11*(1+0) := by decide +kernel
theorem ptentry11 : cost (canon 1 1 6) 0 0 4 ≤ 11*(1+1) := by decide +kernel
theorem ptentry12 : cost (canon 1 2 5) 0 0 4 ≤ 11*(1+2) := by decide +kernel
end K3.Double
