import FjordReceipt2240
import FjordReceipt2242
import FjordReceipt2243
import FjordReceipt2244
import FjordReceipt2246
import FjordReceipt2248
import FjordReceipt2249
import FjordReceipt2251
import FjordReceipt2253
import FjordReceipt2254
import FjordReceipt2258
import FjordReceipt2267
import FjordReceipt2271
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem region70 : Strip portal book70 2240 2272:=
  (stripJoin (stripJoin (stripJoin receipt2240 (stripJoin receipt2242 receipt2243)) (stripJoin receipt2244 (stripJoin receipt2246 receipt2248))) (stripJoin (stripJoin receipt2249 (stripJoin receipt2251 receipt2253)) (stripJoin (stripJoin receipt2254 receipt2258) (stripJoin receipt2267 receipt2271))))
#print axioms region70

end K3.IceCap
