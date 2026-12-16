import SailsDocs
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
namespace Permit
variable {db:Ledger}{R:Registry}
theorem mergeGone {a b:Catalog} (f:Gone db a R i j)(g:Gone db b R j k):
     Gone db (mergeBook j a b) R i k:=by
  intro u lo hi
  rw [mergeBook]
  by_cases t:u<j
  · rw [if_pos t];exact f u lo t
  rw [if_neg t];exact g u (by omega) hi
#print axioms mergeGone
end Permit

end K3.IceCap
