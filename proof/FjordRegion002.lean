import FjordReceipt0064
import FjordReceipt0075
import FjordReceipt0084
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region2 : Strip portal book2 64 96:=
  (stripJoin receipt64 (stripJoin receipt75 receipt84))
#print axioms region2

end K3.IceCap
