import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry33 : cost (canon 3 3 2) 0 0 4 ≤ 11*(3+3) := by decide +kernel
theorem ptentry34 : cost (canon 3 4 1) 0 0 4 ≤ 11*(3+4) := by decide +kernel
theorem ptentry35 : cost (canon 3 5 0) 0 0 4 ≤ 11*(3+5) := by decide +kernel
end K3.Double
