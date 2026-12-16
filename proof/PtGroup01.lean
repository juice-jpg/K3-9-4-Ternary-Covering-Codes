import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry03 : cost (canon 0 3 5) 0 0 4 ≤ 11*(0+3) := by decide +kernel
theorem ptentry04 : cost (canon 0 4 4) 0 0 4 ≤ 11*(0+4) := by decide +kernel
theorem ptentry05 : cost (canon 0 5 3) 0 0 4 ≤ 11*(0+5) := by decide +kernel
end K3.Double
