import FjordReceipt0224
import FjordReceipt0232
import FjordReceipt0241
import FjordReceipt0247
import FjordReceipt0252
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region7 : Strip portal book7 224 256:=
  (stripJoin (stripJoin receipt224 receipt232) (stripJoin receipt241 (stripJoin receipt247 receipt252)))
#print axioms region7

end K3.IceCap
