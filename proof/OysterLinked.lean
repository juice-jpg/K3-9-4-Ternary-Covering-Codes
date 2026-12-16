import OysterInventory
import OysterPrices
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
theorem pinned {vs:List Nat}(g:Plot vs)(h:Witness vs):
    ∃i,i<9351 ∧ restore (catalog i) 14=vs:=by
  obtain ⟨i,b,c⟩:=inventory g
  obtain ⟨j,d,u⟩:=keep (OysterPricesOK (Nat.zero_le i) b) g h c
  refine ⟨j,d,?_⟩
  rw [u,←g.len,restored g.fit]
def FinalList:Prop:=∀i,i<9351→¬Witness (restore (catalog i) 14)
theorem doneOfList (e:FinalList):Done:=by
  intro vs p h
  obtain ⟨i,k,r⟩:=pinned p h
  apply e i k;rw [r];exact h
theorem linkedCatalog (e:FinalList)(shape:Shape14 cs)(cover:Covers 9 4 cs)
    (lower:MinGroup cs 4)(four:Four cs s)(linked:Linked cs s):False:=
  excludeLinked (doneOfList e) shape cover lower four linked
#print axioms pinned
#print axioms linkedCatalog
end K3.Oyster
