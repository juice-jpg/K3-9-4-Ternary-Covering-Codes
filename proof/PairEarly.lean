import PairEarlyMap
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 200000000
namespace K3.OldCut
open K3.OldSheet (Quad)
open K3.OldSixBill

theorem checked74 : visit (test2 7 4 pairPrices) 6 colors []=true := by decide +kernel
theorem twoSeven {H M U:List Nat} (B:Can H M U) (high:H.length=2) (mid:M.length=7) (low:U.length=4) : False :=
  noTwo checked74 B high mid low
#print axioms twoSeven
#check twoSeven
end K3.OldCut
