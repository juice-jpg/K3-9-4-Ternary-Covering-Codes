import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry24 : cost (canon 2 4 2) 0 0 4 ≤ 11*(2+4) := by decide +kernel
theorem ptentry25 : cost (canon 2 5 1) 0 0 4 ≤ 11*(2+5) := by decide +kernel
theorem ptentry26 : cost (canon 2 6 0) 0 0 4 ≤ 11*(2+6) := by decide +kernel
end K3.Double
