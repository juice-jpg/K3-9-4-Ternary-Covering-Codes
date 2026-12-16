import OysterLatch
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def ThinAt (cs:List Nat)(s:Col→Nat):Prop:=
    ∃ i j:Col, i≠j ∧ overlap cs i j (s i) (s j)≤1
theorem thinAt (shape:Shape14 cs)(cover:Covers 9 4 cs)(lower:MinGroup cs 4)
    (four:Four cs s):ThinAt cs s:=by
  apply Classical.byContradiction
  intro e
  apply rejectLinked shape cover lower four
  intro i j ij
  have q:¬overlap cs i j (s i) (s j)≤1:=fun o=>e ⟨i,j,ij,o⟩
  omega
theorem twoOptions (shape:Shape14 cs)(cover:Covers 9 4 cs)(lower:MinGroup cs 4):
    ∃i j:Col,∃a b:Nat,i≠j ∧ a<3 ∧ b<3 ∧ group cs i a=4 ∧ group cs j b=4 ∧
      (overlap cs i j a b=0 ∨ overlap cs i j a b=1):=by
  obtain ⟨s,four⟩:=choose_four shape.2.2 lower
  obtain ⟨i,j,g,r⟩:=thinAt shape cover lower four
  exact ⟨i,j,s i,s j,g,(four i).1,(four j).1,(four i).2,(four j).2,by omega⟩
#print axioms thinAt
#print axioms twoOptions
end K3.Oyster
