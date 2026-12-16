import FjordData0
import FjordData1
import FjordData2
import FjordData3
import FjordData4
import FjordData5
import FjordData6
import FjordData7
import FjordData8
import FjordData9
import FjordData10
import FjordData11
import FjordData12
import FjordData13
import FjordData14
import FjordData15
import FjordData16
import FjordData17
import FjordData18
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Fjord
def table : Catalogue := (Catalogue.cut 191499477 (Catalogue.cut 186545857 (Catalogue.cut 172393263 (Catalogue.cut 172216098 p0 p1) (Catalogue.cut 172393749 p2 p3)) (Catalogue.cut 186723018 (Catalogue.cut 186722640 p4 p5) (Catalogue.cut 191322287 p6 (Catalogue.cut 191499070 p7 p8)))) (Catalogue.cut 193150085 (Catalogue.cut 191558447 (Catalogue.cut 191558182 p9 p10) (Catalogue.cut 192914420 p11 (Catalogue.cut 193091393 p12 p13))) (Catalogue.cut 193621860 (Catalogue.cut 193150561 p14 p15) (Catalogue.cut 193681110 p16 (Catalogue.cut 193700780 p17 p18)))))
theorem tableOK : Verified table := (Verified.cut (Verified.cut (Verified.cut (Verified.cut q0 q1) (Verified.cut q2 q3)) (Verified.cut (Verified.cut q4 q5) (Verified.cut q6 (Verified.cut q7 q8)))) (Verified.cut (Verified.cut (Verified.cut q9 q10) (Verified.cut q11 (Verified.cut q12 q13))) (Verified.cut (Verified.cut q14 q15) (Verified.cut q16 (Verified.cut q17 q18)))))
#print axioms tableOK
end K3.Fair.Fjord
