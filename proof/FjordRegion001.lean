import FjordReceipt0032
import FjordReceipt0046
import FjordReceipt0060
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region1 : Strip portal book1 32 64:=
  (stripJoin receipt32 (stripJoin receipt46 receipt60))
#print axioms region1

end K3.IceCap
