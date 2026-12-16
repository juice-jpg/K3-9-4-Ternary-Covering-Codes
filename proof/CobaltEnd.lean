import CobaltCount
import CobaltSweep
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
namespace Marks
theorem exact233:Force233:=by
  intro M L B
  exact pattern noneFour B
variable {I J K:Col}
theorem sevenShape (sh:Shape14 cs)(cov:Covers 9 4 cs)
    (ij:I≠J)(ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)
    (s:group cs I a+group cs J b=8)(ki:K≠I)(kj:K≠J):
    Pattern (K3.twice cs I J K a b 0) (K3.twice cs I J K a b 1) (K3.twice cs I J K a b 2):=
  twentyThree exact233 sh cov ij ha hb o s ki kj
theorem jointThree (sh:Shape14 cs)(cov:Covers 9 4 cs)
    (ij:I≠J)(ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)
    (s:group cs I a+group cs J b=8)(ki:K≠I)(kj:K≠J)(hc:c<3)
    (w:group cs K c=4):
    overlap cs I K a c+overlap cs J K b c=3:=
  (fourCross exact233 sh cov ij ha hb o s ki kj hc).2.2.1 w
theorem jointTwo (sh:Shape14 cs)(cov:Covers 9 4 cs)
    (ij:I≠J)(ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)
    (s:group cs I a+group cs J b=8)(ki:K≠I)(kj:K≠J)(hc:c<3)
    (w:group cs K c=6):
    overlap cs I K a c+overlap cs J K b c=2:=
  (fourCross exact233 sh cov ij ha hb o s ki kj hc).2.2.2 w
theorem proceed15 (f:Verified Banned clearance) (u:Lagoon.NoThin 1) (w:K3.R17):LowerBound 9 4 15:=
  Lagoon.lower15Via (noDisjoint (disallow cleared f)) u w
#print axioms exact233
#print axioms sevenShape
#print axioms jointThree
#print axioms jointTwo
#print axioms proceed15
#check sevenShape
#check jointThree
#check proceed15
end Marks
end K3.Fair.Reef
