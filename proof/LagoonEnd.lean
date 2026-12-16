import LagoonNarrow0
import LagoonNarrow1
import LagoonNarrow2
import LagoonNarrow3
import LagoonLock
import LagoonFirst
set_option autoImplicit false
set_option maxRecDepth 16000
namespace K3.Fair.Lagoon
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
set_option maxHeartbeats 60000000
theorem tighten0 (h:Layer kept0):Layer kept1:=by
  apply step h
  intro v m e
  simp only [kept0,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (drop0p0 h e)
  · simp [kept1]
  · exact False.elim (drop0p2 h e)
  · exact False.elim (drop0p3 h e)
  · exact False.elim (drop0p4 h e)
  · exact False.elim (drop0p5 h e)
  · exact False.elim (drop0p6 h e)
  · simp [kept1]
  · simp [kept1]
  · exact False.elim (drop0p9 h e)
  · simp [kept1]
  · simp [kept1]
  · exact False.elim (drop0p12 h e)
  · simp [kept1]
  · exact False.elim (drop0p14 h e)
  · simp [kept1]
  · exact False.elim (drop0p16 h e)
  · exact False.elim (drop0p17 h e)
  · exact False.elim (drop0p18 h e)
  · exact False.elim (drop0p19 h e)
  · exact False.elim (drop0p20 h e)
  · exact False.elim (drop0p21 h e)
  · exact False.elim (drop0p22 h e)
  · exact False.elim (drop0p23 h e)

theorem tighten1 (h:Layer kept1):Layer kept2:=by
  apply step h
  intro v m e
  simp only [kept1,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (drop1p0 h e)
  · exact False.elim (drop1p1 h e)
  · exact False.elim (drop1p2 h e)
  · exact False.elim (drop1p3 h e)
  · simp [kept2]
  · exact False.elim (drop1p5 h e)
  · simp [kept2]

theorem tighten2 (h:Layer kept2):Layer kept3:=by
  apply step h
  intro v m e
  simp only [kept2,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · simp [kept3]
  · exact False.elim (drop2p1 h e)

theorem forbidden (B:Live x M L):False:=by
  obtain ⟨v,l,q⟩:=B.choose
  have r:=tighten2 (tighten1 (tighten0 start0))
  obtain ⟨w,m,p,_⟩:=r _ l q
  simp only [kept3,List.mem_cons,List.not_mem_nil,or_false] at m
  subst w
  exact none r p
#print axioms forbidden
#check forbidden
end K3.Fair.Lagoon
