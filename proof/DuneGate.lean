import DuneBar
import DuneCost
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
namespace Dune
open K3.Fair.Lagoon (Price within panel7)
def gate (u:Lane):=fence u.p u.bars
structure Plan where
  abc:Lane
  abd:Lane
  acd:Lane
  bcd:Lane
def ordered (s:Nat) (v:Quad) (t:Plan):=
 legal s v.a v.b v.c t.abc && legal s v.a v.b v.d t.abd &&
 legal s v.a v.c v.d t.acd && legal s v.b v.c v.d t.bcd
def paper (t:Plan) := gate t.abc &&& gate t.abd &&& gate t.acd &&& gate t.bcd
theorem shield {t:Plan} (h:Marks.Layer s)(B:Live (row v++M) L) (e:ordered s v t=true) (m:w∈M):
    flag (paper t) w:=by
  simp only [ordered,Bool.and_eq_true] at e
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=e
  have P:=B.rearrange ((List.Perm.refl (row v)).append (List.perm_cons_erase m))
  let C:=M.erase w
  change Live (v.a::v.b::v.c::v.d::w::C) L at P
  have i:=P.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have j:=P.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have k:=j.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have l:=P.rearrange (.cons _ (.swap _ _ _))
  have g:=l.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have n:=g.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have z:=P.rearrange (.swap _ _ _)
  have t₁:=z.rearrange (.cons _ (.swap _ _ _))
  have t₂:=t₁.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have t₃:=t₂.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  exact OldCut.shared (OldCut.shared (OldCut.shared
    (lane h ⟨v.d::C,L,i⟩ a)
    (lane h ⟨v.c::C,L,k⟩ b))
    (lane h ⟨v.b::C,L,n⟩ c))
    (lane h ⟨v.a::C,L,t₃⟩ d)


theorem old (t:Plan)(d:Price)
    (e:(ordered s v t && ready (row v) (paper t) d)=true)(h:Marks.Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>shield h B u m) ok
theorem fresh (t:Plan)(d:Price)
    (e:(ordered s v t && auditPrice (row v) (paper t) d)=true)(h:Marks.Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact finish B d (fun _ m=>shield h B u m) ok
theorem split (t:Plan)(d:Price)(a:Marks.Denied v D)
    (e:(ordered s v t && auditPrice (row v) (Marks.eraseMany (paper t) D) d)=true)
    (h:Marks.Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact finish B d (fun _ m=>Marks.keptMany (shield h B u m) B m a) ok
theorem child (t:Plan)(d:Price)
    (e:(ordered s v t && auditPrice (row v++[x]) (paper t) d)=true)
    (h:Marks.Layer s):Marks.Ruled v x:=by
  obtain ⟨a,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  intro M L B
  have r:Live (row v++(x::M)) L:=by simpa only [List.append_assoc,List.singleton_append] using B
  exact finish B d (fun _ m=>shield h r a (List.mem_cons_of_mem _ m)) ok
#print axioms old
#print axioms fresh
#print axioms split
#print axioms child
end Dune
end K3.Fair.Reef
