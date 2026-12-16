import FjordReceipt2400
import FjordReceipt2404
import FjordReceipt2406
import FjordReceipt2407
import FjordReceipt2408
import FjordReceipt2409
import FjordReceipt2412
import FjordReceipt2414
import FjordReceipt2416
import FjordReceipt2420
import FjordReceipt2431
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region75 : Strip portal book75 2400 2432:=
  (stripJoin (stripJoin (stripJoin receipt2400 receipt2404) (stripJoin receipt2406 (stripJoin receipt2407 receipt2408))) (stripJoin (stripJoin receipt2409 (stripJoin receipt2412 receipt2414)) (stripJoin receipt2416 (stripJoin receipt2420 receipt2431))))
#print axioms region75

end K3.IceCap
