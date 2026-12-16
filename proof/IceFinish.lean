import IceReadings
import IceShelf
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap

theorem threeNeeded {x:Nat}{M L:List Nat} (h:Mix x M L):Sharp x M:=
  fromFinite measured (@narrowShelf) h
theorem localSeven {A:Family}{x:Nat}{M L:List Nat}(o:A.ok x M L):Sharp x M:=by
  exact govern measured (narrowShelf (self o)) o
#print axioms threeNeeded
#print axioms localSeven

end K3.IceCap
