import FjordWindow
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}

variable {db:Ledger}
def mergeBook (j:Nat)(a b:Catalog):Catalog:=fun u=>if u<j then a u else b u
theorem joinBook {a b:Catalog}(left:Strip db a i j)(right:Strip db b j k):
    Strip db (mergeBook j a b) i k:=by
  intro u lo hi
  rw [Obstruction,mergeBook]
  by_cases t:u<j
  · rw [if_pos t]; exact left u lo t
  rw [if_neg t];exact right u (by omega) hi
#print axioms joinBook

end K3.IceCap
