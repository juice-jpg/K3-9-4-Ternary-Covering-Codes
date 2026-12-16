import Breakwater
import KelpParts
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
namespace Kelp
open K3.Fair.Lagoon (rest location)
variable {I J K:Col}
/-- In at least one other column, every group of four has a nontrivial split
    (one, two) or (two, one) against the disjoint pair. -/
theorem split (sh:Shape14 cs)(cov:Covers 9 4 cs)
    (ij:I≠J)(ha:a<3)(hb:b<3)(ga:group cs I a=4)(gb:group cs J b=4)
    (o:overlap cs I J a b=0):
    ∃K:Col,K≠I ∧ K≠J ∧ ∀c,c<3→group cs K c=4→
      (overlap cs I K a c=1 ∧ overlap cs J K b c=2) ∨
      (overlap cs I K a c=2 ∧ overlap cs J K b c=1):=by
  have s:group cs I a+group cs J b=8:=by omega
  obtain ⟨M,L,z⟩:=wharf sh cov ij ha hb o s
  obtain ⟨U,V,p,f,g⟩:=halves z
  obtain ⟨v,e⟩:=quad (U:=U.map (rest I J)) (by rw [List.length_map,four f ga])
  obtain ⟨w,h⟩:=quad (U:=V.map (rest I J)) (by rw [List.length_map,four g gb])
  have j:=p.map (rest I J)
  rw [List.map_append,e,h] at j
  obtain ⟨i,hi,q⟩:=Breakwater.narrow v w (z.live.rearrange j)
  obtain ⟨K,ki,kj,r⟩:=location ij hi
  refine ⟨K,ki,kj,?_⟩
  intro c hc gc
  have n:=q c hc
  rw [←e,←h,block f r,block g r] at n
  have t:overlap cs I K a c+overlap cs J K b c=3:=
      (Marks.fourCross Marks.exact233 sh cov ij ha hb o s ki kj hc).2.2.1 gc
  omega
theorem joint (q:Lagoon.NoThin 1):Lagoon.NoThin 0:=by
  intro cs sh cov I J a b ij ha hb ga gb o
  obtain ⟨K,ki,kj,r⟩:=split sh cov ij ha hb ga gb o
  obtain ⟨s,t⟩:=choose_four sh.2.2 (Lagoon.allFour sh cov)
  obtain ⟨hc,gc⟩:=t K
  rcases r (s K) hc gc with e|e
  · exact q sh cov I K a _ ki.symm ha hc ga gc e.1
  exact q sh cov J K b _ kj.symm hb hc gb gc e.2
theorem bridge15 (q:Lagoon.NoThin 1)(r:K3.R17):LowerBound 9 4 15:=
  Lagoon.lower15Via (joint q) q r
#print axioms split
#print axioms joint
#print axioms bridge15
#check split
#check bridge15
end Kelp
end K3.Fair.Reef
