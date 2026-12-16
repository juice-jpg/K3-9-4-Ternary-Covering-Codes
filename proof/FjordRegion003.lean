import FjordReceipt0096
import FjordReceipt0102
import FjordReceipt0108
import FjordReceipt0119
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region3 : Strip portal book3 96 128:=
  (stripJoin (stripJoin receipt96 receipt102) (stripJoin receipt108 receipt119))
#print axioms region3

end K3.IceCap
