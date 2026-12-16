import MosaicWalk
import MosaicFloor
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
open K3.Fair.Lagoon (rest)
theorem allWide {q:Quad}(h:Risk q):Wide 3 q:=Stage.spread fresh openBankWide h
theorem score23 {q:Quad}(h:Risk q):23≤score q:=Stage.depth fresh verified23 h
def PairLimit (n:Nat)(M:List Nat):Prop:=∀a b:Nat,∀U:List Nat,M.Perm (a::b::U)→n≤dist 7 a b
theorem generalPair (t:∀{q:Quad},Risk q→Wide n q) (z:Live M L):PairLimit n M:=by
  intro a b U p
  have f:=z.rearrange p
  have g:=f.m
  match U with
  | [] | [_] =>simp at g
  | c::d::q=>exact (t (q:=⟨a,b,c,d⟩) ⟨q,L,f⟩).1
theorem pairThree (z:Live M L):PairLimit 3 M:=generalPair allWide z
theorem all23 (z:Live M L):Safe 23 M:=survived distinct score23 z
theorem threeInSeven (sh:Shape14 cs)(cov:Covers 9 4 cs)(I J:Col)(a b:Nat)(ij:I≠J)
    (ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)(s:group cs I a+group cs J b=8):
    ∃M L,Wharf cs I J a b M L ∧ PairLimit 3 (M.map (rest I J)) ∧ Safe 23 (M.map (rest I J)):=by
  obtain ⟨M,L,w⟩:=wharf sh cov ij ha hb o s
  exact ⟨_,_,w,pairThree w.live,all23 w.live⟩
theorem continue15 (f:Verified Banned openBank) (u:Lagoon.NoThin 1) (w:K3.R17):LowerBound 9 4 15:=
  Lagoon.lower15Via (noDisjoint (disallow fresh f)) u w
#print axioms pairThree
#print axioms score23
#print axioms threeInSeven
#print axioms continue15
#check threeInSeven
#check continue15
end Marks
end K3.Fair.Reef
