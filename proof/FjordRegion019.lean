import FjordReceipt0608
import FjordReceipt0610
import FjordReceipt0612
import FjordReceipt0614
import FjordReceipt0615
import FjordReceipt0617
import FjordReceipt0620
import FjordReceipt0621
import FjordReceipt0623
import FjordReceipt0628
import FjordReceipt0631
import FjordReceipt0633
import FjordReceipt0634
import FjordReceipt0637
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region19 : Strip portal book19 608 640:=
  (stripJoin (stripJoin (stripJoin receipt608 (stripJoin receipt610 receipt612)) (stripJoin (stripJoin receipt614 receipt615) (stripJoin receipt617 receipt620))) (stripJoin (stripJoin receipt621 (stripJoin receipt623 receipt628)) (stripJoin (stripJoin receipt631 receipt633) (stripJoin receipt634 receipt637))))
#print axioms region19

end K3.IceCap
