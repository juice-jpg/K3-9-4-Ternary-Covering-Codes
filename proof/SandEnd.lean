import ShoreEnd
import SandBanks
import SandCut0
import SandCut1
import SandCut2
import SandFloor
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
theorem lanternStart : Layer lantern0:= Stage.signal wideStage initialMask largeWide (by decide +kernel)
theorem thinBank0 : Fork openBank docks0:=divide0 wideStage
theorem thinBank1 : Fork openBank docks1:=Fork.shrink thinBank0 (returnSet0 lanternStart)
theorem light1 : Layer lantern1:=dye1 thinBank1 lanternStart
theorem thinBank2 : Fork openBank docks2:=Fork.shrink thinBank1 (returnSet1 light1)
theorem light2 : Layer lantern2:=dye2 thinBank2 lanternStart
theorem thinBank3 : Fork openBank docks3:=Fork.shrink thinBank2 (returnSet2 light2)
theorem light3 : Layer lantern3:=dye3 thinBank3 lanternStart
theorem leftStage : Stage reefs:=Fork.fuse thinBank3 intoOpen intoDocked
theorem score22 {q:Quad}(h:Risk q):22≤score q:=Stage.depth leftStage deepRoot h
theorem all22 (h:Live M L):Safe 22 M :=survived distinct score22 h
theorem tightSeven (sh:Shape14 cs)(cov:Covers 9 4 cs)(I J:Col)(a b:Nat)(ij:I≠J)
    (ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)(s:group cs I a+group cs J b=8):
    ∃M L,Wharf cs I J a b M L ∧ SplitTwo (M.map (rest I J)) ∧ Safe 22 (M.map (rest I J)):=by
  obtain ⟨M,L,w⟩:=wharf sh cov ij ha hb o s
  exact ⟨_,_,w,gapTwo w.live,all22 w.live⟩
theorem follow15 (f:Verified Banned reefs) (u:Lagoon.NoThin 1) (w:K3.R17):LowerBound 9 4 15:=
  Lagoon.lower15Via (noDisjoint (disallow leftStage f)) u w
#print axioms light3
#print axioms leftStage
#print axioms score22
#print axioms tightSeven
#print axioms follow15
#check tightSeven
#check follow15
end K3.Fair.Reef
