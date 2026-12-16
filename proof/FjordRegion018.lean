import FjordReceipt0576
import FjordReceipt0580
import FjordReceipt0583
import FjordReceipt0585
import FjordReceipt0586
import FjordReceipt0589
import FjordReceipt0593
import FjordReceipt0597
import FjordReceipt0598
import FjordReceipt0602
import FjordReceipt0605
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region18 : Strip portal book18 576 608:=
  (stripJoin (stripJoin (stripJoin receipt576 receipt580) (stripJoin receipt583 (stripJoin receipt585 receipt586))) (stripJoin (stripJoin receipt589 (stripJoin receipt593 receipt597)) (stripJoin receipt598 (stripJoin receipt602 receipt605))))
#print axioms region18

end K3.IceCap
