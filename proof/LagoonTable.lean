import LagoonData0
import LagoonData1
import LagoonData2
import LagoonData3
import LagoonData4
import LagoonData5
import LagoonData6
import LagoonData7
import LagoonData8
import LagoonData9
import LagoonData10
import LagoonData11
import LagoonData12
import LagoonData13
import LagoonData14
import LagoonData15
import LagoonData16
import LagoonData17
import LagoonData18
import LagoonData19
import LagoonData20
import LagoonData21
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Lagoon
def table : Catalogue := (Catalogue.cut 5232478007 (Catalogue.cut 5231770194 (Catalogue.cut 5227690973 (Catalogue.cut 5226981739 p0 p1) (Catalogue.cut 5230177560 p2 (Catalogue.cut 5231768725 p3 p4))) (Catalogue.cut 5232301219 (Catalogue.cut 5231771262 p5 (Catalogue.cut 5232300274 p6 p7)) (Catalogue.cut 5232302217 p8 (Catalogue.cut 5232303198 p9 p10)))) (Catalogue.cut 5232538218 (Catalogue.cut 5232479454 (Catalogue.cut 5232478402 p11 p12) (Catalogue.cut 5232480273 p13 (Catalogue.cut 5232537329 p14 p15))) (Catalogue.cut 5232558243 (Catalogue.cut 5232539259 p16 (Catalogue.cut 5232557099 p17 p18)) (Catalogue.cut 5232563705 p19 (Catalogue.cut 5232565857 p20 p21)))))
theorem tableOK : Verified table := (Verified.cut (Verified.cut (Verified.cut (Verified.cut q0 q1) (Verified.cut q2 (Verified.cut q3 q4))) (Verified.cut (Verified.cut q5 (Verified.cut q6 q7)) (Verified.cut q8 (Verified.cut q9 q10)))) (Verified.cut (Verified.cut (Verified.cut q11 q12) (Verified.cut q13 (Verified.cut q14 q15))) (Verified.cut (Verified.cut q16 (Verified.cut q17 q18)) (Verified.cut q19 (Verified.cut q20 q21)))))
#print axioms tableOK
end K3.Fair.Lagoon
