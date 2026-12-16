import FjordSort
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}

variable {A:Family}
open K3.Cut (flag)
def quit (x:Nat) (P:List Nat) (p k l m:Nat) :=
  accepted k l && noMore p (v7x3 k) m && decide ((6-P.length)*m < income x P k l)
theorem impossible (f:Screen A x P p) (h:quit x P p k l m=true):¬Extension A x P:=by
  rintro ⟨M,L,a⟩
  simp only [quit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨s,u⟩,r⟩:=h
  rw [v7x3_spec] at u
  have g:Good 7 M:=fun y o=>(A.words a).2.1 _ (List.mem_append.mpr (.inr o))
  have w:=noMoreSum (accepted.safe s) g (f a) u
  have z:=(A.counts a).1
  rw [List.length_append] at z
  rw [show M.length=6-P.length by omega] at w
  exact Nat.not_le_of_lt r (Nat.le_trans (incomeLower a s) w)

theorem emptyFlag (h:flag 0 y):False:=by rw [Cut.limb] at h;simp [half,cell] at h
#print axioms impossible

end K3.IceCap
