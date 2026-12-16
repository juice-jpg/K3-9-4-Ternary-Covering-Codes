import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry43 : cost (canon 4 3 1) 0 0 4 ≤ 11*(4+3) := by decide +kernel
theorem ptentry44 : cost (canon 4 4 0) 0 0 4 ≤ 11*(4+4) := by decide +kernel
theorem ptentry50 : cost (canon 5 0 3) 0 0 4 ≤ 11*(5+0) := by decide +kernel
end K3.Double
