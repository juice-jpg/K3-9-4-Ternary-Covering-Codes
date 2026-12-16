import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry13 : cost (canon 1 3 4) 0 0 4 ≤ 11*(1+3) := by decide +kernel
theorem ptentry14 : cost (canon 1 4 3) 0 0 4 ≤ 11*(1+4) := by decide +kernel
theorem ptentry15 : cost (canon 1 5 2) 0 0 4 ≤ 11*(1+5) := by decide +kernel
end K3.Double
