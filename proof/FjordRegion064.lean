import FjordReceipt2048
import FjordReceipt2055
import FjordReceipt2060
import FjordReceipt2061
import FjordReceipt2063
import FjordReceipt2064
import FjordReceipt2068
import FjordReceipt2070
import FjordReceipt2073
import FjordReceipt2075
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region64 : Strip portal book64 2048 2080:=
  (stripJoin (stripJoin (stripJoin receipt2048 receipt2055) (stripJoin receipt2060 (stripJoin receipt2061 receipt2063))) (stripJoin (stripJoin receipt2064 receipt2068) (stripJoin receipt2070 (stripJoin receipt2073 receipt2075))))
#print axioms region64

end K3.IceCap
