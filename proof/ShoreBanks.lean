import ShoreBanks0
import ShoreBanks1
import ShoreBanks2
import ShoreBanks3
import ShoreBanks4
import ShoreBanks5
import ShoreBanks6
import ShoreBanks7
import ShoreBanks8
import ShoreBanks9
import ShoreBanks10
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem largeWide : Verified (Wide 2) large :=(Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut reach0 (Verified.cut reach1 reach2)) (Verified.cut reach3 (Verified.cut reach4 reach5))) (Verified.cut (Verified.cut reach6 (Verified.cut reach7 reach8)) (Verified.cut reach9 (Verified.cut reach10 reach11)))) (Verified.cut (Verified.cut (Verified.cut reach12 (Verified.cut reach13 reach14)) (Verified.cut reach15 (Verified.cut reach16 reach17))) (Verified.cut (Verified.cut reach18 (Verified.cut reach19 reach20)) (Verified.cut reach21 (Verified.cut reach22 reach23))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut reach24 (Verified.cut reach25 reach26)) (Verified.cut reach27 (Verified.cut reach28 reach29))) (Verified.cut (Verified.cut reach30 (Verified.cut reach31 reach32)) (Verified.cut reach33 (Verified.cut reach34 reach35)))) (Verified.cut (Verified.cut (Verified.cut reach36 (Verified.cut reach37 reach38)) (Verified.cut reach39 (Verified.cut reach40 reach41))) (Verified.cut (Verified.cut reach42 (Verified.cut reach43 reach44)) (Verified.cut (Verified.cut reach45 reach46) (Verified.cut reach47 reach48))))))
theorem part0 (p:Stage reserve):Fork large short0:=p.fork ((Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut sides0 (Verified.cut sides1 sides2)) (Verified.cut sides3 (Verified.cut sides4 sides5))) (Verified.cut (Verified.cut sides6 (Verified.cut sides7 sides8)) (Verified.cut sides9 (Verified.cut sides10 sides11)))) (Verified.cut (Verified.cut (Verified.cut sides12 (Verified.cut sides13 sides14)) (Verified.cut sides15 (Verified.cut sides16 sides17))) (Verified.cut (Verified.cut sides18 (Verified.cut sides19 sides20)) (Verified.cut (Verified.cut sides21 sides22) (Verified.cut sides23 sides24))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut sides25 (Verified.cut sides26 sides27)) (Verified.cut sides28 (Verified.cut sides29 sides30))) (Verified.cut (Verified.cut sides31 (Verified.cut sides32 sides33)) (Verified.cut (Verified.cut sides34 sides35) (Verified.cut sides36 sides37)))) (Verified.cut (Verified.cut (Verified.cut sides38 (Verified.cut sides39 sides40)) (Verified.cut sides41 (Verified.cut sides42 sides43))) (Verified.cut (Verified.cut sides44 (Verified.cut sides45 sides46)) (Verified.cut (Verified.cut sides47 sides48) (Verified.cut sides49 sides50)))))))
theorem speck1m0 : Verified (Marked strip1) short1Row0:=showMarks (by decide +kernel)
theorem coat1 (h:Fork large short1)(p:Layer signs):Layer lamp1:=h.paint p largeWide (speck1m0) (by decide +kernel)
theorem speck2m0 : Verified (Marked strip2) short2Row0:=showMarks (by decide +kernel)
theorem coat2 (h:Fork large short2)(p:Layer signs):Layer lamp2:=h.paint p largeWide (speck2m0) (by decide +kernel)
#print axioms largeWide
#print axioms coat1
end K3.Fair.Reef
