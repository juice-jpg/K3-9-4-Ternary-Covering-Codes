import SandMasks3l1
import SandMasks3l0
import SandMasks2l1
import SandMasks2l0
import SandMasks1l2
import SandMasks1l1
import SandMasks1l0
import SandBanks0
import SandBanks1
import SandBanks2
import SandBanks3
import SandBanks4
import SandBanks5
import SandBanks6
import SandBanks7
import SandBanks8
import SandBanks9
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem openBankWide : Verified (Wide 3) openBank :=(Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut newReach0 newReach1) (Verified.cut newReach2 (Verified.cut newReach3 newReach4))) (Verified.cut (Verified.cut newReach5 newReach6) (Verified.cut newReach7 (Verified.cut newReach8 newReach9)))) (Verified.cut (Verified.cut (Verified.cut newReach10 newReach11) (Verified.cut newReach12 (Verified.cut newReach13 newReach14))) (Verified.cut (Verified.cut newReach15 newReach16) (Verified.cut newReach17 (Verified.cut newReach18 newReach19))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut newReach20 newReach21) (Verified.cut newReach22 (Verified.cut newReach23 newReach24))) (Verified.cut (Verified.cut newReach25 newReach26) (Verified.cut newReach27 (Verified.cut newReach28 newReach29)))) (Verified.cut (Verified.cut (Verified.cut newReach30 newReach31) (Verified.cut newReach32 (Verified.cut newReach33 newReach34))) (Verified.cut (Verified.cut newReach35 newReach36) (Verified.cut newReach37 (Verified.cut newReach38 newReach39))))))
theorem divide0 (p:Stage large):Fork openBank docks0:=p.fork ((Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut newSides0 (Verified.cut newSides1 newSides2)) (Verified.cut newSides3 (Verified.cut newSides4 newSides5))) (Verified.cut (Verified.cut newSides6 (Verified.cut newSides7 newSides8)) (Verified.cut newSides9 (Verified.cut newSides10 newSides11)))) (Verified.cut (Verified.cut (Verified.cut newSides12 (Verified.cut newSides13 newSides14)) (Verified.cut newSides15 (Verified.cut newSides16 newSides17))) (Verified.cut (Verified.cut newSides18 (Verified.cut newSides19 newSides20)) (Verified.cut newSides21 (Verified.cut newSides22 newSides23))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut newSides24 (Verified.cut newSides25 newSides26)) (Verified.cut newSides27 (Verified.cut newSides28 newSides29))) (Verified.cut (Verified.cut newSides30 (Verified.cut newSides31 newSides32)) (Verified.cut newSides33 (Verified.cut newSides34 newSides35)))) (Verified.cut (Verified.cut (Verified.cut newSides36 (Verified.cut newSides37 newSides38)) (Verified.cut newSides39 (Verified.cut newSides40 newSides41))) (Verified.cut (Verified.cut newSides42 (Verified.cut newSides43 newSides44)) (Verified.cut (Verified.cut newSides45 newSides46) (Verified.cut newSides47 newSides48)))))))
theorem dye1 (h:Fork openBank docks1)(p:Layer lantern0):Layer lantern1:=h.paint p openBankWide ((Verified.cut (Verified.cut (Verified.cut sample1m0 sample1m1) (Verified.cut sample1m2 sample1m3)) (Verified.cut (Verified.cut sample1m4 sample1m5) (Verified.cut sample1m6 (Verified.cut sample1m7 sample1m8))))) (by decide +kernel)
theorem dye2 (h:Fork openBank docks2)(p:Layer lantern0):Layer lantern2:=h.paint p openBankWide ((Verified.cut (Verified.cut (Verified.cut sample2m0 sample2m1) (Verified.cut sample2m2 sample2m3)) (Verified.cut (Verified.cut sample2m4 sample2m5) (Verified.cut sample2m6 sample2m7)))) (by decide +kernel)
theorem dye3 (h:Fork openBank docks3)(p:Layer lantern0):Layer lantern3:=h.paint p openBankWide ((Verified.cut (Verified.cut (Verified.cut sample3m0 sample3m1) (Verified.cut sample3m2 sample3m3)) (Verified.cut (Verified.cut sample3m4 sample3m5) (Verified.cut sample3m6 sample3m7)))) (by decide +kernel)
#print axioms openBankWide
#print axioms dye1
end K3.Fair.Reef
