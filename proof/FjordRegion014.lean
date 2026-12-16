import FjordReceipt0448
import FjordReceipt0459
import FjordReceipt0464
import FjordReceipt0468
import FjordReceipt0470
import FjordReceipt0478
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region14 : Strip portal book14 448 480:=
  (stripJoin (stripJoin receipt448 (stripJoin receipt459 receipt464)) (stripJoin receipt468 (stripJoin receipt470 receipt478)))
#print axioms region14

end K3.IceCap
