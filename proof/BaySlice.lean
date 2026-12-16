import BayMate
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Bay
open K3.OldSheet
variable {n i j:Nat}
variable {T:Slice cs} {C H M U P V:List Nat}
structure Cluster (T:Slice cs) (x y z w v:Nat):Prop where
 D:Chosen cs T.i T.j T.k T.a T.b T.c w v
 B:Trio cs T.i T.a x y z
 bx:digit x T.j=T.b
 byy:digit y T.j=T.b
 bz:digit z T.j≠T.b

theorem Chosen.make (D:Chosen cs I J K a b c w v):
   ∃(T:Slice cs)(x y z:Nat),Cluster T x y z w v:=by
  have h:=D.pair.E
  have cap:NoTriple cs I J K a b c:=by
    intro t m
    by_cases q:digit t I=a
    · exact .inr (.inr (disjoint_imp D.pit _ m q))
    exact .inl q
  have hc:c<3:=D.k ▸ val w K
  let T:Slice cs:=⟨I,J,K,a,b,c,Ne.symm D.pair.j,D.localK.1,D.localK.2,h.good,D.pair.good,hc,cap⟩
  obtain ⟨x,y,z,B⟩:=unpack h.F h.g
  have r:=D.pair.h
  rw [B.piece] at r
  by_cases p:digit x J=b
  · by_cases q:digit y J=b
    · have u:digit z J≠b:=by intro u;simp [on,p,q,u] at r
      exact ⟨T,_,_,_,D,B,p,q,u⟩
    have u:digit z J=b:=by by_cases u:digit z J=b;exact u;simp [on,p,q,u] at r
    exact ⟨T,_,_,_,D,B.flip,p,u,q⟩
  have q:digit y J=b ∧ digit z J=b:=by rw [on,if_neg p,on,on] at r;split at r<;>split at r<;>omega
  exact ⟨T,_,_,_,D,B.swap.flip,q.1,q.2,p⟩

namespace Cluster
variable (R:Cluster T x y z w v)
include R
theorem sizes : T.doubles.length=3 ∧ T.alone.length=6 ∧ T.miss.length=5:=by
  obtain ⟨e,l,m⟩:=lengths T R.B.F.shape
  have t:=R.D.pair.E.tint T.ki T.C
  have o:=R.D.pit
  have g:=R.D.pair.proj o
  have u:overlap cs T.j T.k T.b T.c=overlap cs T.k T.j T.c T.b:=by
    unfold overlap;apply total_eq;intro a _;exact Nat.mul_comm _ _
  rw [on,on,if_pos R.D.k,if_neg R.D.non] at g
  rw [twice,u,R.D.pair.h] at e
  rw [R.B.size,R.D.pair.size] at l;omega
theorem off (m:u∈cs) (h:digit u T.i=T.a):digit u T.k≠T.c:= disjoint_imp R.D.pit u m h
theorem doubles : T.doubles.Perm [x,y,w]:=by
  apply List.Perm.symm
  apply Inlet.full
  · have a:=R.B.ax;have b:=R.B.ay;have c:=R.D.pair.ow
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil];have u:=R.B.xy
    exact ⟨fun h=>h.elim u (fun t=>t.elim (fun e=>c (e ▸ a)) id),fun h=>h.elim (fun e=>c (e ▸ b)) id,id,⟨⟩⟩
  · have mem {s:Nat}(m:s∈cs)(t:T.digits s=2):s∈T.doubles:=List.mem_filter.mpr ⟨m,beq_iff_eq.mpr t⟩
    intro s h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact mem R.B.mx (by simp [Slice.digits,CrossBridge.tally,on,R.B.ax,R.bx,R.off R.B.mx R.B.ax])
    · exact mem R.B.my (by simp [Slice.digits,CrossBridge.tally,on,R.B.ay,R.byy,R.off R.B.my R.B.ay])
    exact mem R.D.pair.mw (by simp [Slice.digits,CrossBridge.tally,on,R.D.pair.ow,R.D.pair.rw,R.D.k])
  exact R.sizes.1.symm
theorem alone : ∃P:List Nat,T.alone.Perm (z::(P++[v])) ∧ P.length=4:=by
  have n:z≠v:=by intro e;exact R.D.pair.ov (e ▸ R.B.az)
  have t:[z,v]⊆T.alone:=by
    intro s h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    apply List.mem_filter.mpr
    rcases h with rfl|rfl
    · exact ⟨R.B.mz,by simp [Slice.digits,CrossBridge.tally,on,R.B.az,R.bz,R.off R.B.mz R.B.az]⟩
    exact ⟨R.D.pair.mv,by simp [Slice.digits,CrossBridge.tally,on,R.D.pair.ov,R.D.pair.rv,R.D.non]⟩
  obtain ⟨P,h⟩:=prepend (by simp [n]) t
  have l:=h.length_eq
  rw [R.sizes.2.1,List.length_append] at l
  have m:(v::P).Perm (P++[v]):=by simpa using (List.perm_middle (l₁:=P) (l₂:=[]) (a:=v)).symm
  exact ⟨P,h.trans (m.cons z),by simp only [List.length_cons,List.length_nil] at l;omega⟩
end Cluster
end Bay
end K3.Fair.Ridge
