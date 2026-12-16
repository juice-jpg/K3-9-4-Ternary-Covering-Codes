import FjordReceipt1600
import FjordReceipt1601
import FjordReceipt1602
import FjordReceipt1606
import FjordReceipt1608
import FjordReceipt1611
import FjordReceipt1613
import FjordReceipt1615
import FjordReceipt1616
import FjordReceipt1624
import FjordReceipt1626
import FjordReceipt1627
import FjordReceipt1628
import FjordReceipt1630
import FjordReceipt1631
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region50 : Strip portal book50 1600 1632:=
  (stripJoin (stripJoin (stripJoin receipt1600 (stripJoin receipt1601 receipt1602)) (stripJoin (stripJoin receipt1606 receipt1608) (stripJoin receipt1611 receipt1613))) (stripJoin (stripJoin (stripJoin receipt1615 receipt1616) (stripJoin receipt1624 receipt1626)) (stripJoin (stripJoin receipt1627 receipt1628) (stripJoin receipt1630 receipt1631))))
#print axioms region50

end K3.IceCap
