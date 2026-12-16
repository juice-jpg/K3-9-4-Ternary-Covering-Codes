import FjordReceipt0256
import FjordReceipt0264
import FjordReceipt0269
import FjordReceipt0276
import FjordReceipt0280
import FjordReceipt0281
import FjordReceipt0284
import FjordReceipt0287
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region8 : Strip portal book8 256 288:=
  (stripJoin (stripJoin (stripJoin receipt256 receipt264) (stripJoin receipt269 receipt276)) (stripJoin (stripJoin receipt280 receipt281) (stripJoin receipt284 receipt287)))
#print axioms region8

end K3.IceCap
