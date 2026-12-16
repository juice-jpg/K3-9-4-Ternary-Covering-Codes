import FjordReceipt0128
import FjordReceipt0142
import FjordReceipt0152
import FjordReceipt0158
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region4 : Strip portal book4 128 160:=
  (stripJoin (stripJoin receipt128 receipt142) (stripJoin receipt152 receipt158))
#print axioms region4

end K3.IceCap
