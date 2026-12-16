import MosaicFloor0
import MosaicFloor1
import MosaicFloor2
import MosaicFloor3
import MosaicFloor4
import MosaicFloor5
import MosaicFloor6
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem verified23 : Verified (fun v=>23≤score v) openBank:= (Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut sum23x0 sum23x1) (Verified.cut sum23x2 (Verified.cut sum23x3 sum23x4))) (Verified.cut (Verified.cut sum23x5 sum23x6) (Verified.cut sum23x7 (Verified.cut sum23x8 sum23x9)))) (Verified.cut (Verified.cut (Verified.cut sum23x10 sum23x11) (Verified.cut sum23x12 (Verified.cut sum23x13 sum23x14))) (Verified.cut (Verified.cut sum23x15 sum23x16) (Verified.cut sum23x17 (Verified.cut sum23x18 sum23x19))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut sum23x20 sum23x21) (Verified.cut sum23x22 (Verified.cut sum23x23 sum23x24))) (Verified.cut (Verified.cut sum23x25 sum23x26) (Verified.cut sum23x27 (Verified.cut sum23x28 sum23x29)))) (Verified.cut (Verified.cut (Verified.cut sum23x30 sum23x31) (Verified.cut sum23x32 (Verified.cut sum23x33 sum23x34))) (Verified.cut (Verified.cut sum23x35 sum23x36) (Verified.cut sum23x37 (Verified.cut sum23x38 sum23x39))))))
#print axioms verified23
end Marks
end K3.Fair.Reef
