import FjordReceipt1024
import FjordReceipt1027
import FjordReceipt1030
import FjordReceipt1031
import FjordReceipt1033
import FjordReceipt1034
import FjordReceipt1037
import FjordReceipt1041
import FjordReceipt1043
import FjordReceipt1047
import FjordReceipt1052
import FjordReceipt1054
import FjordReceipt1055
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region32 : Strip portal book32 1024 1056:=
  (stripJoin (stripJoin (stripJoin receipt1024 (stripJoin receipt1027 receipt1030)) (stripJoin receipt1031 (stripJoin receipt1033 receipt1034))) (stripJoin (stripJoin receipt1037 (stripJoin receipt1041 receipt1043)) (stripJoin (stripJoin receipt1047 receipt1052) (stripJoin receipt1054 receipt1055))))
#print axioms region32

end K3.IceCap
