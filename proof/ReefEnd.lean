import ReefOpening
import ReefFloor
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Reef
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
open K3.Fair.Lagoon (rest)
theorem distinctEight (v:Live M L):M.Nodup:=uniqueM distinct v
theorem amongFour (v:Live M L):Safe 21 M:=survived distinct gap v
theorem fourAvoid (sh:Shape14 cs)(cov:Covers 9 4 cs)(I J:Col)(a b:Nat)(ij:I≠J)
    (ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)(s:group cs I a+group cs J b=8):
    ∃M L,Wharf cs I J a b M L ∧ Safe 21 (M.map (rest I J)):=
    edge distinct gap sh cov I J a b ij ha hb o s
theorem finalReduction (f:Verified Banned reserve):Lagoon.NoThin 0:=
  noDisjoint (disallow initial f)
theorem through15 (f:Verified Banned reserve) (u:Lagoon.NoThin 1) (w:K3.R17):LowerBound 9 4 15:=
  Lagoon.lower15Via (finalReduction f) u w
#print axioms distinctEight
#print axioms amongFour
#print axioms fourAvoid
#print axioms through15
#check fourAvoid
#check through15
end K3.Fair.Reef
