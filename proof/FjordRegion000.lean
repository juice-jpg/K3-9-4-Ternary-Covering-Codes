import FjordReceipt0000
import FjordReceipt0014
import FjordReceipt0027
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region0 : Strip portal book0 0 32:=
  (stripJoin receipt0 (stripJoin receipt14 receipt27))
#print axioms region0

end K3.IceCap
