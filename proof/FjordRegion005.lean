import FjordReceipt0160
import FjordReceipt0171
import FjordReceipt0181
import FjordReceipt0185
import FjordReceipt0191
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region5 : Strip portal book5 160 192:=
  (stripJoin (stripJoin receipt160 receipt171) (stripJoin receipt181 (stripJoin receipt185 receipt191)))
#print axioms region5

end K3.IceCap
