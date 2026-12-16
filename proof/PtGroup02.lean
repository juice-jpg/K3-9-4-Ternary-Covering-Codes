import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry06 : cost (canon 0 6 2) 0 0 4 ≤ 11*(0+6) := by decide +kernel
theorem ptentry07 : cost (canon 0 7 1) 0 0 4 ≤ 11*(0+7) := by decide +kernel
theorem ptentry08 : cost (canon 0 8 0) 0 0 4 ≤ 11*(0+8) := by decide +kernel
end K3.Double
