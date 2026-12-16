import FjordReceipt0704
import FjordReceipt0706
import FjordReceipt0709
import FjordReceipt0712
import FjordReceipt0715
import FjordReceipt0717
import FjordReceipt0718
import FjordReceipt0719
import FjordReceipt0731
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region22 : Strip portal book22 704 736:=
  (stripJoin (stripJoin (stripJoin receipt704 receipt706) (stripJoin receipt709 receipt712)) (stripJoin (stripJoin receipt715 receipt717) (stripJoin receipt718 (stripJoin receipt719 receipt731))))
#print axioms region22

end K3.IceCap
