import FjordReceipt2880
import FjordReceipt2886
import FjordReceipt2889
import FjordReceipt2891
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region90 : Strip portal book90 2880 2893:=
  (stripJoin (stripJoin receipt2880 receipt2886) (stripJoin receipt2889 receipt2891))
#print axioms region90

end K3.IceCap
