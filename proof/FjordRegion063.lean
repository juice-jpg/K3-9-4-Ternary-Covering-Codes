import FjordReceipt2016
import FjordReceipt2017
import FjordReceipt2018
import FjordReceipt2019
import FjordReceipt2023
import FjordReceipt2025
import FjordReceipt2027
import FjordReceipt2028
import FjordReceipt2035
import FjordReceipt2040
import FjordReceipt2043
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region63 : Strip portal book63 2016 2048:=
  (stripJoin (stripJoin (stripJoin receipt2016 receipt2017) (stripJoin receipt2018 (stripJoin receipt2019 receipt2023))) (stripJoin (stripJoin receipt2025 (stripJoin receipt2027 receipt2028)) (stripJoin receipt2035 (stripJoin receipt2040 receipt2043))))
#print axioms region63

end K3.IceCap
