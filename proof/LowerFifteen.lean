import MarshBridge
import OysterThin
import SailsFinish
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 42000000
namespace K3.IceCap
/-- The old projection and the new price arguments concern exactly the same instance. -/
def marshFamily : Family where
  ok := K3.Fair.Marsh.Live
  counts := fun {_ _ _} h=>⟨h.m,h.l⟩
  words := fun {_ _ _} h=>⟨h.high,h.mid,h.low⟩
  act := fun {_ _ _ _} h i=>h.image ⟨i.valid,i.onto,i.dists⟩
  rear := fun {_ _ _ _} h p=>h.rearrange p
  cover := fun {_ _ _} h=>h.cover
theorem properQuota : Permit.Quota marshFamily:=by
  intro x M L a
  change K3.Fair.Marsh.Live x M L at a
  exact ⟨a.mid,a.low,a.rich,a.depth⟩
theorem noMarsh : K3.Fair.Marsh.Stop:=by
  intro x M L a
  exact K3.IceCap.discard (A:=marshFamily) properQuota a
#print axioms properQuota
#print axioms noMarsh
end K3.IceCap
namespace K3
theorem lower15 : LowerBound 9 4 15:=by
  apply lower_of_exact (m:=14) (by decide)
  intro cs cg cn len cc
  have sh:Shape14 cs:=⟨cg,cn,len⟩
  have h1:Fair.Lagoon.NoThin 1:=Fair.Marsh.singleOut IceCap.noMarsh
  obtain ⟨i,j,a,b,ij,u,v,f,g,c⟩:=Oyster.twoOptions sh cc (Fair.Lagoon.allFour sh cc)
  rcases c with e|e
  · exact Fair.Reef.Kelp.joint h1 sh cc i j a b ij u v f g e
  exact h1 sh cc i j a b ij u v f g e
#print axioms lower15
#check lower15
end K3
