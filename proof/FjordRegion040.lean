import FjordReceipt1280
import FjordReceipt1287
import FjordReceipt1295
import FjordReceipt1300
import FjordReceipt1308
import FjordReceipt1311
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region40 : Strip portal book40 1280 1312:=
  (stripJoin (stripJoin receipt1280 (stripJoin receipt1287 receipt1295)) (stripJoin receipt1300 (stripJoin receipt1308 receipt1311)))
#print axioms region40

end K3.IceCap
