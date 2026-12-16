import FjordReceipt0384
import FjordReceipt0393
import FjordReceipt0395
import FjordReceipt0398
import FjordReceipt0400
import FjordReceipt0401
import FjordReceipt0403
import FjordReceipt0408
import FjordReceipt0413
import FjordReceipt0415
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region12 : Strip portal book12 384 416:=
  (stripJoin (stripJoin (stripJoin receipt384 receipt393) (stripJoin receipt395 (stripJoin receipt398 receipt400))) (stripJoin (stripJoin receipt401 receipt403) (stripJoin receipt408 (stripJoin receipt413 receipt415))))
#print axioms region12

end K3.IceCap
