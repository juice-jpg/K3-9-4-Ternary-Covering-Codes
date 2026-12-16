import FjordReceipt0960
import FjordReceipt0970
import FjordReceipt0984
import FjordReceipt0991
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region30 : Strip portal book30 960 992:=
  (stripJoin (stripJoin receipt960 receipt970) (stripJoin receipt984 receipt991))
#print axioms region30

end K3.IceCap
