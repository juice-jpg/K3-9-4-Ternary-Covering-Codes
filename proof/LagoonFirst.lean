import LagoonCluster0
import LagoonCluster1
import LagoonCluster2
import LagoonCluster3
import LagoonCluster4
import LagoonCluster5
import LagoonCluster6
import LagoonCluster7
import LagoonCluster8
import LagoonCluster9
import LagoonCluster10
import LagoonCluster11
import LagoonCluster12
import LagoonCluster13
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Lagoon
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
set_option maxHeartbeats 200000000
set_option maxRecDepth 36000
theorem combine {n:Nat} {x:Quad} {ys xs:List Quad}
   (l:OldSixBill.visit (probe table kept0) n (x::ys) (x::xs)=true)
   (r:OldSixBill.visit (probe table kept0) (n+1) ys xs=true):
   OldSixBill.visit (probe table kept0) (n+1) (x::ys) xs=true:=by
  rw [OldSixBill.visitStep, l, r];rfl
theorem start0 : Layer kept0 := beginLayer tableOK (combine (combine (combine (combine check0 check1) (combine check2 (combine check3 check4))) (combine (combine check5 (combine check6 check7)) (combine (combine check8 check9) (combine check10 check11)))) (combine (combine (combine check12 (combine check13 check14)) (combine (combine check15 check16) (combine check17 check18))) (combine (combine (combine check19 check20) (combine check21 check22)) (combine (combine check23 check24) (combine check25 check26)))))
#print axioms start0
end K3.Fair.Lagoon
