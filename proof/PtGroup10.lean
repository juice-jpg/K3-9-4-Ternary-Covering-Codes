import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry40 : cost (canon 4 0 4) 0 0 4 ≤ 11*(4+0) := by decide +kernel
theorem ptentry41 : cost (canon 4 1 3) 0 0 4 ≤ 11*(4+1) := by decide +kernel
theorem ptentry42 : cost (canon 4 2 2) 0 0 4 ≤ 11*(4+2) := by decide +kernel
end K3.Double
