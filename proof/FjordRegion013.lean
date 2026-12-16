import FjordReceipt0416
import FjordReceipt0422
import FjordReceipt0423
import FjordReceipt0425
import FjordReceipt0427
import FjordReceipt0429
import FjordReceipt0432
import FjordReceipt0434
import FjordReceipt0435
import FjordReceipt0447
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region13 : Strip portal book13 416 448:=
  (stripJoin (stripJoin (stripJoin receipt416 receipt422) (stripJoin receipt423 (stripJoin receipt425 receipt427))) (stripJoin (stripJoin receipt429 receipt432) (stripJoin receipt434 (stripJoin receipt435 receipt447))))
#print axioms region13

end K3.IceCap
