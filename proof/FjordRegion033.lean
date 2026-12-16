import FjordReceipt1056
import FjordReceipt1061
import FjordReceipt1066
import FjordReceipt1074
import FjordReceipt1082
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region33 : Strip portal book33 1056 1088:=
  (stripJoin (stripJoin receipt1056 receipt1061) (stripJoin receipt1066 (stripJoin receipt1074 receipt1082)))
#print axioms region33

end K3.IceCap
