import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry21 : cost (canon 2 1 5) 0 0 4 ≤ 11*(2+1) := by decide +kernel
theorem ptentry22 : cost (canon 2 2 4) 0 0 4 ≤ 11*(2+2) := by decide +kernel
theorem ptentry23 : cost (canon 2 3 3) 0 0 4 ≤ 11*(2+3) := by decide +kernel
end K3.Double
