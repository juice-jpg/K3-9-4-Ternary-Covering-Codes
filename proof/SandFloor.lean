import SandFloor0
import SandFloor1
import SandFloor2
import SandFloor3
import SandFloor4
import SandFloor5
import SandFloor6
import SandFloor7
import SandFloor8
import SandFloor9
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
theorem deepRoot : Verified (fun v=>22≤score v) reefs :=(Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut deep0 deep1) (Verified.cut deep2 (Verified.cut deep3 deep4))) (Verified.cut (Verified.cut deep5 (Verified.cut deep6 deep7)) (Verified.cut deep8 (Verified.cut deep9 deep10)))) (Verified.cut (Verified.cut (Verified.cut deep11 (Verified.cut deep12 deep13)) (Verified.cut deep14 (Verified.cut deep15 deep16))) (Verified.cut (Verified.cut deep17 (Verified.cut deep18 deep19)) (Verified.cut deep20 (Verified.cut deep21 deep22))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut deep23 (Verified.cut deep24 deep25)) (Verified.cut deep26 (Verified.cut deep27 deep28))) (Verified.cut (Verified.cut deep29 (Verified.cut deep30 deep31)) (Verified.cut deep32 (Verified.cut deep33 deep34)))) (Verified.cut (Verified.cut (Verified.cut deep35 (Verified.cut deep36 deep37)) (Verified.cut deep38 (Verified.cut deep39 deep40))) (Verified.cut (Verified.cut deep41 (Verified.cut deep42 deep43)) (Verified.cut deep44 (Verified.cut deep45 deep46))))))
theorem intoOpen : Verified (Alive reefs) openBank :=(Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut intoReefs0 intoReefs1) (Verified.cut intoReefs2 (Verified.cut intoReefs3 intoReefs4))) (Verified.cut (Verified.cut intoReefs5 intoReefs6) (Verified.cut intoReefs7 (Verified.cut intoReefs8 intoReefs9)))) (Verified.cut (Verified.cut (Verified.cut intoReefs10 intoReefs11) (Verified.cut intoReefs12 (Verified.cut intoReefs13 intoReefs14))) (Verified.cut (Verified.cut intoReefs15 intoReefs16) (Verified.cut intoReefs17 (Verified.cut intoReefs18 intoReefs19))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut intoReefs20 intoReefs21) (Verified.cut intoReefs22 (Verified.cut intoReefs23 intoReefs24))) (Verified.cut (Verified.cut intoReefs25 intoReefs26) (Verified.cut intoReefs27 (Verified.cut intoReefs28 intoReefs29)))) (Verified.cut (Verified.cut (Verified.cut intoReefs30 intoReefs31) (Verified.cut intoReefs32 (Verified.cut intoReefs33 intoReefs34))) (Verified.cut (Verified.cut intoReefs35 intoReefs36) (Verified.cut intoReefs37 (Verified.cut intoReefs38 intoReefs39))))))
theorem intoDocked : Verified (Alive reefs) docks3 :=(Verified.cut (Verified.cut (Verified.cut intoDocks0 intoDocks1) (Verified.cut intoDocks2 intoDocks3)) (Verified.cut (Verified.cut intoDocks4 intoDocks5) (Verified.cut intoDocks6 intoDocks7)))
end K3.Fair.Reef
