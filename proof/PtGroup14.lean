import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry70 : cost (canon 7 0 1) 0 0 4 ≤ 11*(7+0) := by decide +kernel
theorem ptentry71 : cost (canon 7 1 0) 0 0 4 ≤ 11*(7+1) := by decide +kernel
theorem ptentry80 : cost (canon 8 0 0) 0 0 4 ≤ 11*(8+0) := by decide +kernel
end K3.Double
