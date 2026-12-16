import FjordRule
import FjordTable
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 95000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Fjord
open K3.OldPacket K3.OldSheet K3.OldTide
theorem leg4 : OldSixBill.visit (sample table) 6 (colors.drop 4) []=true:=by decide +kernel
end K3.Fair.Fjord
