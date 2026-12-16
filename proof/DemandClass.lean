import DemandLive
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Tariff
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump redact preserves)
def Quota (H M:List Nat) := Minimum (6-H.length) 6 (H++H++H++M)
structure Risk (q:Quad) : Prop where
  same : q.a=q.d
  sorted : OldCut.ordered q.a q.b q.c
  alive : ∃M U,M.length=4 ∧ U.length=7 ∧ Live [q.a,q.b,q.c] [] M U
variable {v:Quad}
theorem Risk.good (B:Risk v) : GoodQ (3^6) v := by
  obtain ⟨M,U,_,_,r⟩:=B.alive
  exact ⟨r.fit.high _ (by simp),r.fit.high _ (by simp),r.fit.high _ (by simp),by rw [←B.same];exact r.fit.high _ (by simp)⟩
theorem Risk.image (B:Risk v) (F:Iso 6 f) : Risk (v.app f) := by
  obtain ⟨M,U,e,r,w⟩:=B.alive
  obtain ⟨l,h,k,_⟩:=B.good
  refine ⟨congrArg f B.same,?_,M.map f,U.map f,by rwa [List.length_map],by rwa [List.length_map],w.image F⟩
  simp only [OldCut.ordered,Quad.app,F.dists _ _ l h,F.dists _ _ l k,F.dists _ _ h k]
  exact B.sorted
def sample (S:List (List Nat)) (v:Quad) := if OldCut.ordered v.a v.b v.c then S.contains [v.a,v.b,v.c] else true
def Eliminated (S:List (List Nat)) := ∀ H∈S, Empty H [] 4 7
variable {S S':List (List Nat)}
theorem Eliminated.nil : Eliminated []:= by intro H m;cases m
theorem Eliminated.cons (e:Empty H [] 4 7) (l:Eliminated S):Eliminated (H::S):=by
  intro X m;rcases List.mem_cons.mp m with rfl|m
  · exact e
  · exact l _ m
theorem Eliminated.sum (e:Eliminated S) (l:Eliminated S') : Eliminated (S++S'):=by
  intro X m;rcases List.mem_append.mp m with m|m
  · exact e _ m
  · exact l _ m
theorem exclude (B:Risk v) (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S) : False:=by
  obtain ⟨xs,len,ok,p⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [p] at j
  have b:=B.image I
  rw [j] at b
  have s:=OldSixBill.thin h b.same
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.sorted,List.contains_iff_mem] at r
  obtain ⟨M,U,m,u,d⟩:=live.alive
  exact e _ r m u d
theorem forbidden (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S)
    (B:OldCut.Can H M U) (w:Quota H M) (hi:H.length=3) (mi:M.length=4) (lo:U.length=7) : False:=by
  have s:Live H [] M U:=⟨B,w⟩
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨y,r,rfl⟩:=OldTwelve.pickHead (xs:=l) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp (show r.length=1 by omega)
  obtain ⟨b,c,d,o,g⟩:=OldCut.arrange x y z
  exact exclude (v:=⟨b,c,d,b⟩) ⟨rfl,o,M,U,mi,lo,s.reorder g⟩ t e
#print axioms forbidden
namespace Pair
structure Risk (q:Quad) : Prop where
  same : q.a=q.c ∧ q.a=q.d
  alive : ∃M U,M.length=8 ∧ U.length=4 ∧ Live [q.a,q.b] [] M U
variable {v:Quad}
theorem Risk.good (B:Risk v) : GoodQ (3^6) v := by
  obtain ⟨M,U,_,_,r⟩:=B.alive
  have a:=r.fit.high v.a (by simp)
  exact ⟨a,r.fit.high _ (by simp),by rwa [←B.same.1],by rwa [←B.same.2]⟩
theorem Risk.image (B:Risk v) (F:Iso 6 f) : Risk (v.app f) := by
  obtain ⟨M,U,e,r,w⟩:=B.alive
  exact ⟨⟨congrArg f B.same.1,congrArg f B.same.2⟩,M.map f,U.map f,by rwa [List.length_map],
    by rwa [List.length_map],w.image F⟩
def sample (S:List (List Nat)) (v:Quad) := if v.a=v.c then S.contains [v.a,v.b] else true
def Eliminated (S:List (List Nat)) := ∀ H∈S, Empty H [] 8 4
variable {S S':List (List Nat)}
theorem Eliminated.nil : Eliminated []:= by intro H m;cases m
theorem Eliminated.cons (e:Empty H [] 8 4) (l:Eliminated S):Eliminated (H::S):=by
  intro X m;rcases List.mem_cons.mp m with rfl|m
  · exact e
  · exact l _ m
theorem Eliminated.sum (e:Eliminated S) (l:Eliminated S') : Eliminated (S++S'):=by
  intro X m;rcases List.mem_append.mp m with m|m
  · exact e _ m
  · exact l _ m
theorem exclude (B:Risk v) (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S) : False:=by
  obtain ⟨xs,len,ok,p⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [p] at j
  have b:=B.image I
  rw [j] at b
  have s:=OldSixBill.thin h b.same.2
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.same.1,List.contains_iff_mem] at r
  obtain ⟨M,U,m,u,d⟩:=live.alive
  exact e _ r m u d
theorem forbidden (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S) 
    (B:OldCut.Can H M U) (w:Quota H M) (hi:H.length=2) (mi:M.length=8) (lo:U.length=4) : False:=by
  have s:Live H [] M U:=⟨B,w⟩
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨y,rfl⟩:=List.length_eq_one_iff.mp (show l.length=1 by omega)
  exact exclude (v:=⟨x,y,x,x⟩) ⟨⟨rfl,rfl⟩,M,U,mi,lo,s⟩ t e
def pairs : List (List Nat):=[[0,0],[0,243],[0,324],[0,351],[0,360],[0,363],[0,364]]
theorem sweep : OldSixBill.visit (sample pairs) 6 OldSixBill.colors []=true:=by decide +kernel
#print axioms forbidden
#print axioms sweep
end Pair
end K3.Fair.Tariff
