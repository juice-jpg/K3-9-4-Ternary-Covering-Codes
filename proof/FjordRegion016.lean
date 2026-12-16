import FjordReceipt0512
import FjordReceipt0519
import FjordReceipt0522
import FjordReceipt0523
import FjordReceipt0525
import FjordReceipt0526
import FjordReceipt0529
import FjordReceipt0531
import FjordReceipt0532
import FjordReceipt0533
import FjordReceipt0536
import FjordReceipt0539
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region16 : Strip portal book16 512 544:=
  (stripJoin (stripJoin (stripJoin receipt512 (stripJoin receipt519 receipt522)) (stripJoin receipt523 (stripJoin receipt525 receipt526))) (stripJoin (stripJoin receipt529 (stripJoin receipt531 receipt532)) (stripJoin receipt533 (stripJoin receipt536 receipt539))))
#print axioms region16

end K3.IceCap
