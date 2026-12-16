import MosaicLogic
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
open K3.Fair.Lagoon (Price within panel7)
def sanitize (t:Plan):=panel7 &&& paper t
theorem clearFlag {t:Plan} (h:Layer s)(B:Live (row v++M) L)(e:ordered s v t=true)(m:w∈M):
    flag (sanitize t) w:=OldCut.shared (within (middle B _ m)) (shield h B e m)
theorem pruneSafe (t:Plan) (d:Price)
    (e:(ordered s v t && ready (row v) (sanitize t) d)=true) (h:Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>clearFlag h B u m) ok
theorem blockedSafe (t:Plan)(e:(ordered s v t && sanitize t == 0)=true)(h:Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  have size:=B.m
  rw [List.length_append] at size
  have vlen:(row v).length=4:=rfl
  cases M with
  | nil=>simp only [List.length_nil] at size;omega
  | cons y ys=>
    have q:=clearFlag h B u (List.mem_cons_self (a:=y) (l:=ys))
    rw [beq_iff_eq.mp ok] at q
    simp [flag] at q
theorem blockersSafe (t:Plan) (d:Price) (u:Ruled v x) (q:Ruled v y)
    (e:(ordered s v t && ready (row v) (eraseTwo (sanitize t) x y) d)=true) (h:Layer s):Empty v:=by
  obtain ⟨p,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>kept (clearFlag h B p m) (gone u B m) (gone q B m)) ok
#print axioms pruneSafe
#print axioms blockersSafe
end Marks
end K3.Fair.Reef
