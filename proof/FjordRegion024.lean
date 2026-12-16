import FjordReceipt0768
import FjordReceipt0777
import FjordReceipt0785
import FjordReceipt0790
import FjordReceipt0793
import FjordReceipt0794
import FjordReceipt0797
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region24 : Strip portal book24 768 800:=
  (stripJoin (stripJoin receipt768 (stripJoin receipt777 receipt785)) (stripJoin (stripJoin receipt790 receipt793) (stripJoin receipt794 receipt797)))
#print axioms region24

end K3.IceCap
