import RiverBridge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
open Tariff (Slice)
open K3.OldSheet
namespace Pivoted
variable {T:Slice cs}
theorem correct (E:Pivoted cs T.i T.j a x y z u v) (t:Target T.i T.j T.k L a x u w):
    River.valid (Quad.app ⟨x,y,z,w⟩ T.rest)=true:=by
  have sep:=E.separate t.uK
  have dl:T.out L:=⟨t.uL.1,E.spoke t.uL,Ne.symm t.nz⟩
  have iw:=((part_hit _ _ _ _ _).mp t.endJ.2).1
  have s (p:Col)(r:T.out p)(m:digit x p=digit w p):p=L:=
    t.safe p ⟨r.1,r.2.1⟩ ⟨r.1,(part_hit _ _ _ _ _).mpr ⟨iw,m.symm⟩⟩
  have m:6+dist 6 (T.rest y) (T.rest w)≤
      dist 6 (T.rest x) (T.rest w)+dist 6 (T.rest z) (T.rest w)+dist 6 (T.rest y) (T.rest z):=by
    apply balance T (fun _ r=>E.D.notXY r.1) (fun _ r=>E.D.notXZ r.1)
    intro p r h
    rw [s p r h];exact E.separate t.uL
  have xw:dist 6 (T.rest x) (T.rest w)<6:=
     haveSame T ⟨L,dl,((part_hit _ _ _ _ _).mp t.endL.2).2.symm⟩
  have w1:=rawCap T (fun p=>p=L) s
  have w2:=single (P:=fun p=>p=L) (fun _ _ p q=>p.trans q.symm)
  have w3:=allHits T x w
  obtain ⟨p,j,h⟩:=E.other
  have yz:dist 6 (T.rest y) (T.rest z)<6:=by
    apply haveSame;exact ⟨p,⟨j.1,j.2,by intro g;subst p;exact sep h⟩,h⟩
  have y1:=rawCap (x:=y) (y:=z) T (shadow T.i T.j a x u)
    (fun _ p v=>⟨⟨p.1,p.2.1⟩,fun r=>E.separate r v⟩)
  have y2:=E.weight;have y3:=allHits T y z
  simp only [River.valid,Quad.app,decide_eq_true_eq];omega
theorem validGate (T:Slice cs)(E:Pivoted cs T.i T.j a x y z u v) (t:Target T.i T.j T.k L a x u w)
    (sum:group cs T.i T.a+group cs T.j T.b+group cs T.k T.c=12)
    (r:twice cs T.i T.j T.k T.a T.b T.c=3)
    (mw:w∈cs) (tx:T.digits x=2)(ty:T.digits y=2)(tz:T.digits z=1)(tw:T.digits w=2) : False:=by
  have B:=E.D.B
  have i:=((part_hit _ _ _ _ _).mp t.endJ.2).1
  have wx:x≠w:=fun e=>i (e ▸ B.ax)
  have wy:y≠w:=fun e=>i (e ▸ B.ay)
  have l:=lengths T B.F.shape
  have mx:=B.mx;have my:=B.my;have mz:=B.mz
  apply riverLift (v:=⟨x,y,z,w⟩) T E.D (correct E t)
  · change T.doubles.length=3;omega
  · change T.alone.length=1+5;omega
  · omega
  · simp [H,B.xy,wx,wy]
  · change [x,y,w]⊆T.doubles
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with g|g|g <;>subst j <;>simp [Slice.doubles, *]
  · simp [tail]
  · change [z]⊆T.alone
    intro j m
    simp only [List.mem_singleton] at m
    subst j;simp [Slice.alone,mz,tz]
end Pivoted
namespace Pivoted
variable (E:Pivoted cs I J a x y z u v)
include E
theorem flip :Pivoted cs I J a x z y u v:=by
  obtain ⟨l,p,h⟩:=E.other
  exact ⟨E.D.flip,E.P,E.deg,E.merge.symm,l,p,h.symm⟩
theorem close (m:w∈cs)(t:Target I J K L a x u w)
    (c:prod cs (wing I a x J) (wing I a x K)≥1)(e:digit w K=digit y K):False:=by
  have D:=E.D
  have H:=D.B
  have A:=D.A J E.P.j
  have k:=t.uK.1;have l:=E.spoke t.uK
  have p:=D.notXY k;have q:=D.notXZ k;have r:=E.separate t.uK
  have g:Tangent.Wheel (digit x K) (digit y K) (digit z K):=⟨val _ _,val _ _,val _ _,p,q,r⟩
  have h:overlap cs I K a (digit y K)=1:=by
    rw [H.piece];simp [on,p,Ne.symm r]
  have s:=D.score _ k _ (val y K) p
  have f:=D.quota E.P.j k l (val y K) p
  have b:=D.quota E.P.j k l (val z K) q
  have d:=Spread.sumProd (K:=K) A g
  have o:prod cs (part I a J (digit x J)) (part I a K (digit y K))=1:=by
    unfold wing at c f b;omega
  have cap:NoTriple cs I J K a (digit x J) (digit y K):=by
    intro i n
    by_cases h:digit i I=a
    · by_cases v:digit i J=digit x J
      · rw [A.unique n h v];exact .inr (.inr p)
      exact .inr (.inl v)
    exact .inl h
  rw [p_over cap] at o
  let T:Slice cs:=⟨I,J,K,a,digit x J,digit y K,A.diff,k,l,H.good,val _ _,val _ _,cap⟩
  have count:twice cs I J K a (digit x J) (digit y K)=3:=by rw [twice,A.count,h,o]
  have size:group cs I a+group cs J (digit x J)+group cs K (digit y K)=12:=by
    rw [H.size,A.size];omega
  have jy:=D.notXY E.P.j;have jz:=D.notXZ E.P.j
  obtain ⟨iw,jw⟩:=(part_hit _ _ _ _ _).mp t.endJ.2
  apply validGate T E t size count m <;>
    simp [T,Slice.digits,CrossBridge.tally,on,H.ax,H.ay,H.az,p,Ne.symm jy,Ne.symm jz,Ne.symm r,iw,jw,e]
theorem impossible:False:=by
  obtain ⟨w,m,K,L,t,c⟩:=E.target
  have p:=E.D.notXY t.uK.1;have q:=E.D.notXZ t.uK.1;have r:=E.separate t.uK
  have i:=((part_hit _ _ _ _ _).mp t.endJ.2).1
  have d:digit w K≠digit x K:=by
    intro g
    exact t.nz (t.safe K ⟨t.uK.1,E.spoke t.uK⟩ ⟨t.uK.1,(part_hit _ _ _ _ _).mpr ⟨i,g⟩⟩)
  have a0:=val x K;have a1:=val y K;have a2:=val z K;have b:=val w K
  by_cases e:digit w K=digit y K
  · exact E.close m t c e
  exact E.flip.close m t c (by omega)
end Pivoted
theorem Layer.impossible (D:Layer cs I a x y z):False:=by
  obtain ⟨_,_,_,t⟩:=D.gather
  exact t.impossible
theorem mustInteract (F:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3):
    ∃K:Col,K≠I ∧ ∃b<3,group cs K b=3 ∨ (group cs K b=5 ∧ overlap cs I K a b=0):=by
  obtain ⟨x,y,z,h⟩:=unpack ⟨F,cov⟩ g
  by_cases u:∃K:Col,K≠I ∧ ∃b<3,group cs K b=3 ∨ (group cs K b=5 ∧ overlap cs I K a b=0)
  · exact u
  have t:Dry cs I a:=by
    intro K k b p
    have n:¬(group cs K b=3 ∨ (group cs K b=5 ∧ overlap cs I K a b=0)):=
      fun v=>u ⟨K,k,b,p,v⟩
    have r:=h.F.low K b p
    refine ⟨by omega,?_⟩
    intro o
    have l:=(K3.Bridge.fullCross cs F cov).2.1 I K a b (Ne.symm k) h.good p o
    omega
  rcases alignment h t with q|q|q <;>exact False.elim q.impossible
#print axioms mustInteract
#check mustInteract
end K3.Fair.Ridge
