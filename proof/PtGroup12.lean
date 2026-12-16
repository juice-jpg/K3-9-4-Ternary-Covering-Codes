import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry51 : cost (canon 5 1 2) 0 0 4 ≤ 11*(5+1) := by decide +kernel
theorem ptentry52 : cost (canon 5 2 1) 0 0 4 ≤ 11*(5+2) := by decide +kernel
theorem ptentry53 : cost (canon 5 3 0) 0 0 4 ≤ 11*(5+3) := by decide +kernel
end K3.Double
