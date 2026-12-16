import FairRows
import FairExist
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
namespace Six
theorem reject (B:OldCut.Can [a,b] M U) (z:Zone 6 a b M U) (m:M.length=8) (u:U.length=3) :
    False:=Eight.impossible z.diff (trim B z m u (fun ⟨_,h⟩=>Two.forbid h)) m
end Six
namespace Triple
open K3.Tangent (Context)
variable {T:Triple cs}
theorem rule (B:Context cs) (t:T.level=2):False:=by
  obtain ⟨x,y,e⟩:=T.pair t
  have p:=T.proj B
  rw [A6,e] at p
  obtain ⟨m,u⟩:=T.lengths B t
  exact Six.reject p (T.mapZone B t e) m u
theorem three (B:Context cs) (T:Triple cs) : 3≤T.level:=by
  have v:=Tangent.triple B T.ij T.ki T.kj T.A.1 T.B.1 T.C.1 T.cap
  rw [T.sizes] at v
  have g:T.level≠2:=T.rule B

  have n:T.level≠0:=v.1
  have l:T.level≠1:=fun h=>Nat.not_le_of_lt (by decide : 12<14) (v.2.1 h)
  omega
end Triple
#print axioms Triple.three
#check Triple.three
end K3.Fair
