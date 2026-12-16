import FjordReceipt0800
import FjordReceipt0803
import FjordReceipt0807
import FjordReceipt0820
import FjordReceipt0829
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region25 : Strip portal book25 800 832:=
  (stripJoin (stripJoin receipt800 receipt803) (stripJoin receipt807 (stripJoin receipt820 receipt829)))
#print axioms region25

end K3.IceCap
