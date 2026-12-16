import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry00 : cost (canon 0 0 8) 0 0 4 ≤ 11*(0+0) := by decide +kernel
theorem ptentry01 : cost (canon 0 1 7) 0 0 4 ≤ 11*(0+1) := by decide +kernel
theorem ptentry02 : cost (canon 0 2 6) 0 0 4 ≤ 11*(0+2) := by decide +kernel
end K3.Double
