import CutLoop
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldCut
set_option maxHeartbeats 12000000
open K3.OldSheet K3.OldPacket
variable {m u:Nat} {q:Quad} {f:Nat→Nat} {H M U:List Nat}
structure Duo (q:Quad) (m u:Nat) : Prop where
 same:q.a=q.c ∧ q.a=q.d
 risk:∃ M U,M.length=m ∧ U.length=u ∧ Can [q.a,q.b] M U
theorem Duo.valid (B:Duo q m u) : GoodQ (3^6) q := by
  obtain ⟨M,U,_,_,p⟩:=B.risk
  have a:=p.high q.a (by simp)
  exact ⟨a,p.high _ (by simp),by rwa [←B.same.1],by rwa [←B.same.2]⟩
theorem Duo.image (B:Duo q m u) (I:Iso 6 f) : Duo (q.app f) m u := by
  obtain ⟨M,U,c,d,p⟩:=B.risk
  exact ⟨⟨congrArg f B.same.1,congrArg f B.same.2⟩,M.map f,U.map f,
    by rwa [List.length_map],by rwa [List.length_map],p.image I⟩
def test2 (m u:Nat) (p:Nat→List Note) (q:Quad) :=
  if q.a=q.c then scan [q.a,q.b] m u first first (p q.b) else true
theorem invalid2 {t:Nat→List Note} (a:OldSixBill.visit (test2 m u t) 6 OldSixBill.colors []=true)
    (B:Duo q m u) : False := by
  obtain ⟨xs,len,ok,p⟩:=pack B.valid
  obtain ⟨h,f,I,l⟩:=convert ok
  rw [len] at I
  rw [p] at l
  have c:=B.image I;rw [l] at c
  have s:=OldSixBill.thin h c.same.2
  have g:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,k,r⟩:=OldSixBill.walk a s g
  rw [List.append_nil] at k
  obtain ⟨j,J,w⟩:=permute k (paletteOK h)
  rw [g] at J
  have live:=c.image J;rw [w] at live
  rw [test2,if_pos live.same.1] at r
  obtain ⟨M,U,e,u,d⟩:=live.risk
  apply closed d (ns:=_)
  rwa [e,u]
theorem noTwo {t:Nat→List Note} (a:OldSixBill.visit (test2 m u t) 6 OldSixBill.colors []=true)
    (B:Can H M U) (high:H.length=2) (mid:M.length=m) (low:U.length=u) : False := by
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at high
  obtain ⟨y,rfl⟩:=List.length_eq_one_iff.mp (show l.length=1 by omega)
  exact invalid2 (q:=⟨x,y,x,x⟩) a ⟨⟨rfl,rfl⟩,M,U,mid,low,B⟩
#print axioms noTwo
end K3.OldCut
