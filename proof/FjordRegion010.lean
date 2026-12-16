import FjordReceipt0320
import FjordReceipt0322
import FjordReceipt0327
import FjordReceipt0330
import FjordReceipt0332
import FjordReceipt0333
import FjordReceipt0334
import FjordReceipt0344
import FjordReceipt0349
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region10 : Strip portal book10 320 352:=
  (stripJoin (stripJoin (stripJoin receipt320 receipt322) (stripJoin receipt327 receipt330)) (stripJoin (stripJoin receipt332 receipt333) (stripJoin receipt334 (stripJoin receipt344 receipt349))))
#print axioms region10

end K3.IceCap
