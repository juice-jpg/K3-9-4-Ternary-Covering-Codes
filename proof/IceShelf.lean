import IceIndex
import IcePanels
set_option autoImplicit false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem narrowShelf {A:Family} {x:Nat} {M L:List Nat}(h:A.ok x M L):
    ∃i,i<2893 ∧ Best A (liftTag (portal i)):=forward globalIndex panelProof h
#print axioms narrowShelf

end K3.IceCap
