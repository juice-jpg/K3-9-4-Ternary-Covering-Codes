import FjordReceipt0192
import FjordReceipt0197
import FjordReceipt0209
import FjordReceipt0217
import FjordReceipt0221
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region6 : Strip portal book6 192 224:=
  (stripJoin (stripJoin receipt192 receipt197) (stripJoin receipt209 (stripJoin receipt217 receipt221)))
#print axioms region6

end K3.IceCap
