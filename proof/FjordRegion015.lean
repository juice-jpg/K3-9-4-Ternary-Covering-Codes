import FjordReceipt0480
import FjordReceipt0485
import FjordReceipt0490
import FjordReceipt0496
import FjordReceipt0498
import FjordReceipt0504
import FjordReceipt0506
import FjordReceipt0508
import FjordReceipt0509
import FjordReceipt0510
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region15 : Strip portal book15 480 512:=
  (stripJoin (stripJoin (stripJoin receipt480 receipt485) (stripJoin receipt490 (stripJoin receipt496 receipt498))) (stripJoin (stripJoin receipt504 receipt506) (stripJoin receipt508 (stripJoin receipt509 receipt510))))
#print axioms region15

end K3.IceCap
