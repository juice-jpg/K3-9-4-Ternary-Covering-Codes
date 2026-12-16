import PtSeed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
theorem ptentry16 : cost (canon 1 6 1) 0 0 4 ≤ 11*(1+6) := by decide +kernel
theorem ptentry17 : cost (canon 1 7 0) 0 0 4 ≤ 11*(1+7) := by decide +kernel
theorem ptentry20 : cost (canon 2 0 6) 0 0 4 ≤ 11*(2+0) := by decide +kernel
end K3.Double
