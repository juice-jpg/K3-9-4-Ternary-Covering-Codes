import FjordReceipt1088
import FjordReceipt1101
import FjordReceipt1109
import FjordReceipt1111
import FjordReceipt1112
import FjordReceipt1114
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region34 : Strip portal book34 1088 1120:=
  (stripJoin (stripJoin receipt1088 (stripJoin receipt1101 receipt1109)) (stripJoin receipt1111 (stripJoin receipt1112 receipt1114)))
#print axioms region34

end K3.IceCap
