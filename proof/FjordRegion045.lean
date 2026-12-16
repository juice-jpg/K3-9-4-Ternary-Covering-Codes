import FjordReceipt1440
import FjordReceipt1446
import FjordReceipt1449
import FjordReceipt1453
import FjordReceipt1458
import FjordReceipt1463
import FjordReceipt1465
import FjordReceipt1467
import FjordReceipt1468
import FjordReceipt1469
import FjordReceipt1470
import FjordReceipt1471
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region45 : Strip portal book45 1440 1472:=
  (stripJoin (stripJoin (stripJoin receipt1440 (stripJoin receipt1446 receipt1449)) (stripJoin receipt1453 (stripJoin receipt1458 receipt1463))) (stripJoin (stripJoin receipt1465 (stripJoin receipt1467 receipt1468)) (stripJoin receipt1469 (stripJoin receipt1470 receipt1471))))
#print axioms region45

end K3.IceCap
