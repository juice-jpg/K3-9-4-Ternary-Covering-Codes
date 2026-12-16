import ArcShadow
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Arc
theorem removeCopy {M U:List Nat} (r:OldCut.Can [x,y,z,z] M U):OldCut.Can [x,y,z] M U:=by
  refine ⟨?_,r.mid,r.low,?_⟩
  · intro s m;apply r.high;simpa using m
  intro s h
  rcases r.cover s h with ⟨v,m,b⟩|q
  · exact .inl ⟨v,by simpa using m,b⟩
  exact .inr q
theorem clash (F:Facts cs) (T:Slice cs)
    (s:∀L,T.out L→digit z L=digit w L)
    (len:T.doubles.length=4)(tot:T.alone.length≤5)
    (n:[x,y,z,w].Nodup)(r:[x,y,z,w]⊆T.doubles) : False:=by
  obtain ⟨Y,p⟩:=prepend n r
  have q:=p.length_eq
  rw [len,List.length_append] at q
  have by4:([x,y,z,w]:List Nat).length=4:=rfl
  have e:Y=[]:=List.length_eq_zero_iff.mp (by omega)
  rw [e,List.append_nil] at p
  have b:=p.map T.rest
  simp only [List.map_cons,List.map_nil,sameTail T s] at b
  have l:=removeCopy ((T.proj F.shape.1 F.cover).reorder b)
  have a:=(lengths T F.shape).2.2
  have u:T.B6.length≤5:=by rw [Slice.B6,List.length_map];omega
  have v:T.B6.length+T.C6.length=5+5:=by
    rw [Slice.B6,List.length_map,Slice.C6,List.length_map];omega
  obtain ⟨_,_,m,o,g⟩:=Tangent.promote l u v
  exact OldCut.Q3 g rfl m o
theorem Link.impossible (D:Link cs I J a b x y z w):False:=by
  obtain ⟨K,r⟩:=pick D.ij
  have i:=D.flip.separate r
  have j:=D.separate r
  have cap:=D.A.dis (J:=J) (K:=K) (b:=b) (c:=digit z K)
      (fun e=>i e.2) (fun e=>j e.2) (fun e=>D.off e.1)
  let T:Slice cs:=⟨I,J,K,a,b,digit z K,D.ij,r.1,r.2,D.A.good,D.B.good,val _ _,cap⟩
  have g:twice cs I J K a b (digit z K)=4:=by
    rw [twice,D.two,D.A.piece,D.B.piece]
    simp [on,i,j,(D.agree r).symm]
  have q:T.doubles.length=4:=(lengths T D.A.F.shape).1.trans g
  have length:T.alone.length≤5:=by
    have c: T.alone.length+2*T.doubles.length=group cs I a+group cs J b+group cs K (digit z K):=
      (lengths T D.A.F.shape).2.1
    have d:=D.narrow r;have a0:=D.A.size;have b0:=D.B.size;omega
  have nd:[x,y,z,w].Nodup:=by simp [D.A.xy,D.A.xz,D.B.xz,D.A.yz,D.B.yz,D.zw]
  have s:∀L,T.out L→digit z L=digit w L:=fun _ p=>D.agree ⟨p.1,p.2.1⟩
  apply clash D.A.F T s q length nd
  intro t m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m <;> subst t <;>
    simp [Slice.doubles,Slice.digits,CrossBridge.tally,T,on,D.A.ax,D.A.ay,D.A.az,D.B.ax,D.B.ay,D.B.az,
      D.A.mx,D.A.my,D.A.mz,D.B.mz,D.off,D.out,(D.agree r).symm,i,j]
#print axioms Link.impossible
end Arc
namespace Arc
namespace Pair
variable (D:Pair cs I J a b)
include D
theorem reject (h:overlap cs I J a b=2) (T:Trio cs I a x y z)(u:digit x J=b)(v:digit y J=b)(e:digit z J≠b):False:=by
  have m:=part_split cs I J a b
  rw [D.B,h] at m
  obtain ⟨w,l,p⟩:=witnesses (show 0<total cs (part I a J b) by omega)
  have t:=part_le w I J a b
  obtain ⟨i,j⟩:=(part_hit w I J a b).mp (show part I a J b w=1 by omega)
  have B:Trio cs J b x y w:=⟨D.F,D.B,T.mx,T.my,l,u,v,j,T.xy,
    fun eq=>i (eq ▸ T.ax),fun eq=>i (eq ▸ T.ay)⟩
  exact Link.impossible (Link.mk T B D.ij e i)
theorem equal:overlap cs I J a b=3:=by
  by_cases h:overlap cs I J a b=2
  · obtain ⟨x,y,z,T⟩:=unpack D.F D.A
    apply False.elim
    have t:=h;rw [T.piece] at t
    unfold on at t
    split at t<;>split at t<;>split at t<;>
      first
      |omega
      |exact D.reject h T (by assumption) (by assumption) (by assumption)
      |exact D.reject h T.flip (by assumption) (by assumption) (by assumption)
      |exact D.reject h T.swap.flip (by assumption) (by assumption) (by assumption)
  have r:=D.meet;omega
theorem few (r:remote I J K)(hc:c<3):4≤group cs K c:=by
  by_cases e:group cs K c=3
  · have p:=D.equalOnly r hc e
    have q:=D.equal;omega
  have d:=D.F.low K c hc;omega
theorem sunlight:Bright cs I a (remote I J):=
  D.clear (fun _ r _ u=>by have v:=D.few r u;omega)
end Pair
theorem twinGroup (sh:Shape14 cs)(cov:Covers 9 4 cs)(ij:I≠J)
    (A:group cs I a=3)(B:group cs J b=3):
    overlap cs I J a b=3 ∧ ∀K,remote I J K→∀c<3,4≤group cs K c:=by
  obtain ⟨_,_,_,t⟩:=unpack ⟨sh,cov⟩ A
  obtain ⟨_,_,_,u⟩:=unpack ⟨sh,cov⟩ B
  have d:Pair cs I J a b:=⟨t.F,ij,t.good,u.good,A,B⟩
  exact ⟨d.equal,fun _ h _ k=>d.few h k⟩
#print axioms twinGroup
end Arc
end K3.Fair.Ridge
