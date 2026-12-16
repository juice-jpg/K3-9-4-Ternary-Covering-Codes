import ArcProng
import SundialPrices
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
variable {P:Col→Prop}
open K3.OldSheet K3.OldPacket
theorem debit (D:Aligned cs I a x y z P)(j:P J)(d:Nat)(h:d<3):
    6≤on x J d+(on x J d+(on y J d+(on z J d+group cs J d))):=by
  have e:=D.B.piece J d
  by_cases r:digit x J=d
  · have q:=D.A _ j;have u:=q.size;have c:=q.count
    rw [r] at u c
    have v:on x J d=1:=by simp [on,r]
    omega
  have p:=D.score _ j _ h r;omega
theorem addTax (T:Slice cs)(D:Aligned cs T.i a x y z (remote T.i T.j)):
    Tariff.Minimum 6 6 (T.rest x::T.rest x::T.rest y::T.rest z::(T.A6++T.B6++T.C6)):=by
  intro p hp d hd
  obtain ⟨l,r,j⟩:=T.coordinate hp
  have g:=debit D ⟨r.1,r.2.1⟩ d hd
  have b:=Seven.includeAll T l d
  simp only [Slice.A6,Slice.B6,Slice.C6,Slice.alone,Slice.doubles,Slice.miss,total_cons,
    total_append,Slice.piece T.digits T.rest p d l j,j]
  simp only [qty,j]
  rw [b] at g
  exact g
theorem dialLift (T:Slice cs) {v:Quad} (D:Aligned cs T.i a v.a v.b v.c (remote T.i T.j))
    (m:Sundial.valid (v.app T.rest)=true)
    (L:T.doubles.length=(H false v).length) (A:T.alone.length=(tail false v).length+7)
    (U:T.miss.length=3) (p:(H false v).Nodup) (r:H false v⊆T.doubles)
    (q:(tail false v).Nodup) (s:tail false v⊆T.alone) :False:=by
  obtain ⟨X,g⟩:=prepend p r
  have l:=g.length_eq
  rw [L,List.length_append] at l
  have eq:X=[]:=List.length_eq_zero_iff.mp (by omega)
  rw [eq,List.append_nil] at g
  obtain ⟨Y,b⟩:=prepend q s
  have yl:=b.length_eq
  rw [A,List.length_append] at yl
  have aa:T.A6.Perm (H false (v.app T.rest)):=g.map T.rest
  have bb:T.B6.Perm (tail false (v.app T.rest)++Y.map T.rest):=by
    have v':=b.map T.rest;rw [List.map_append] at v';exact v'
  have F:=D.B.F
  have fit:=middle ((T.proj F.shape.1 F.cover).reorder aa) bb
  have pay:=Tariff.sameOrder (addTax T D) (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
    ((aa.append bb).append_right T.C6)))))
  have u:Sundial.Risk (v.app T.rest):=⟨allApart _ (fun _ o=>D.notXY ⟨o.1,o.2.1⟩),allApart _ (fun _ o=>D.notXZ ⟨o.1,o.2.1⟩),
    m,Y.map T.rest,T.C6,(by rw [List.length_map];omega),by rw [Slice.C6,List.length_map,U],
    fit,pay,restGood _ _,restGood _ _,restGood _ _,restGood _ _⟩
  exact Sundial.forbidden u
#print axioms dialLift
theorem dialGate (T:Slice cs)(D:Aligned cs T.i a x y z (remote T.i T.j))
    (f:digit y T.k≠digit z T.k)
    (sum:group cs T.i T.a+group cs T.j T.b+group cs T.k T.c=13)
    (t:twice cs T.i T.j T.k T.a T.b T.c=2)
    (mw:w∈cs)(yw:y≠w)
    (tx:T.digits x=1)(ty:T.digits y=2)(tz:T.digits z=1)(tw:T.digits w=2) : False:=by
  have mx:=D.B.mx;have my:=D.B.my;have mz:=D.B.mz;have xz:=D.B.xz
  have p:=D.thinCount (seven T.ij)
  have b:=rawCap (x:=y) (y:=z) T (folds (remote T.i T.j) y z) (fun _ l k=>⟨⟨l.1,l.2.1⟩,k⟩)
  have q:=allHits T y z
  obtain ⟨L,r,c,hc,o⟩:=absent D.B.F D.B.size T.ij
  have w0:digit y L=digit z L:=by
    have i:=disjoint_imp o x mx D.B.ax
    have j:=disjoint_imp o y my D.B.ay
    have k:=disjoint_imp o z mz D.B.az
    have v:=D.notXY r;have s:=D.notXZ r
    have xx:=val x L;have yy:=val y L;have zz:=val z L;omega
  have nk:L≠T.k:=by intro e;rw [e] at w0;exact f w0
  have m:=haveSame T (x:=y) (y:=z) ⟨L,⟨r.1,r.2,nk⟩,w0⟩
  have ok:Sundial.valid ((⟨x,y,z,w⟩:Quad).app T.rest)=true:=by
    rw [Sundial.valid,decide_eq_true_eq];dsimp [Quad.app];omega
  have a:=lengths T D.B.F.shape
  apply dialLift T (v:=⟨x,y,z,w⟩) D ok
  · change T.doubles.length=2;omega
  · change T.alone.length=2+7;omega
  · change T.miss.length=3;omega
  · simp [H,yw]
  · change [y,w]⊆T.doubles
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [Slice.doubles, *]
  · simp [tail,xz]
  · change [x,z]⊆T.alone
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [Slice.alone, *]
#print axioms dialGate
end Arc
namespace Arc
namespace Aligned
variable (D:Aligned cs I a x y z (remote I J)) (ij:I≠J)
include D
theorem spread (r:remote I J K)(u:digit y K≠digit z K):Spread cs I a K:=by
  have i:=D.notXY r;have j:=D.notXZ r
  have q:=val x K;have h:=val y K;have g:=val z K
  refine ⟨r.1,?_⟩
  intro c hc
  rw [D.B.piece]
  unfold on; split <;>split <;>split <;> omega
theorem stand (r:remote I J K)(u:digit y K≠digit z K):Stand cs x y z K:=by
  have h:=D.score K r _ (val y K) (D.notXY r)
  have j:=D.score K r _ (val z K) (D.notXZ r)
  rw [(D.spread r u).every _ (val y K)] at h
  rw [(D.spread r u).every _ (val z K)] at j
  exact ⟨D.notXY r,D.notXZ r,u,(D.A K r).size,by omega,by omega⟩
include ij
theorem centered (r:remote I J K)(u:digit y K≠digit z K) (hb:b<3)(g:group cs J b=5)(o:overlap cs I J a b=0)
    (e:overlap cs J K b (digit y K)=1):False:=by
  have P:=D.stand r u
  have t:=Seven.dis3 (K:=K) (c:=digit y K) o
  let T:Slice cs:=⟨I,J,K,a,b,digit y K,ij,r.1,r.2,D.B.good,hb,val _ _,t⟩
  obtain ⟨w,mw,bw,kw⟩:=witness e
  have xb:=disjoint_imp o x D.B.mx D.B.ax
  have yb:=disjoint_imp o y D.B.my D.B.ay
  have zb:=disjoint_imp o z D.B.mz D.B.az
  have iw:digit w I≠a:=fun eq=>disjoint_imp o _ mw eq bw
  have yw:y≠w:=fun e=>yb (e ▸ bw)
  have sz:group cs I a+group cs J b+group cs K (digit y K)=13:=by rw [D.B.size,g,P.gy]
  have eq:twice cs I J K a b (digit y K)=2:=by
    have m:=(D.spread r u).every _ (val y K)
    rw [twice,o,e,m]
  apply dialGate T D u sz eq mw yw <;>
    simp [Slice.digits,CrossBridge.tally,T,on,D.B.ax,D.B.ay,D.B.az,xb,yb,zb,P.xy,Ne.symm P.yz,bw,kw,iw]
theorem emptyFive (hb:b<3)(g:group cs J b=5)(o:overlap cs I J a b=0):False:=by
  obtain ⟨k,r,u⟩:=D.different (seven ij)
  have F:=D.B.F
  have s:=D.B.size
  have B:=Seven.balanced F.shape F.cover ij D.B.good hb o (by omega)
  have w:=D.B.wheel (D.spread r u)
  have l:=D.stand r u
  have tx:=B k _ r.1 r.2 w.first
  have ty:=B k _ r.1 r.2 w.second
  have tz:=B k _ r.1 r.2 w.third
  have sum:overlap cs J k b (digit x k)+overlap cs J k b (digit y k)+overlap cs J k b (digit z k)=5:=by
    rw [overlap,overlap,overlap,←total_add,←total_add,←g,group]
    apply total_eq;intro u _
    have h:=val u k;have t:=w.first;have q:=w.second;have p:=w.third
    have l:=w.ab;have f:=w.ac;have d:=w.bc
    unfold on;split <;>split <;>split <;>split <;>first|decide|omega
  have i:=(D.spread r u).every _ w.first
  have j:=(D.spread r u).every _ w.second
  have k':=(D.spread r u).every _ w.third
  have a:=l.gx;have b':=l.gy;have c:=l.gz
  dsimp only [twice] at tx ty tz
  by_cases v:overlap cs J k b (digit y k)=1
  · exact D.centered ij r u hb g o v
  exact D.flip.centered ij r (Ne.symm u) hb g o (by omega)
#print axioms emptyFive
end Aligned
theorem otherFive (F:Facts cs) (ij:I≠J) (g:group cs I a=3) (j:group cs J b=5) (hb:b<3)
    (o:overlap cs I J a b=0):
    ∃K,remote I J K ∧ ∃c<3,overlap cs I K a c=0 ∧ group cs K c=5:=by
  by_cases e:∃K,remote I J K ∧ ∃c<3,overlap cs I K a c=0 ∧ group cs K c=5
  · exact e
  obtain ⟨x,y,z,T⟩:=unpack F g
  have w:=Seven.balanced F.shape F.cover ij T.good hb o (by omega)
  have d:Bright cs I a (remote I J):=by
    intro K r
    refine ⟨r.1,?_⟩
    intro c hc
    have p:=w K c r.1 r.2 hc
    refine ⟨p.2.2.1,?_⟩
    intro m
    have k:=(K3.Bridge.fullCross cs F.shape F.cover).2.1 I K a c (Ne.symm r.1) T.good hc m
    have n:group cs K c≠5:=fun v=>e ⟨K,r,c,hc,m,v⟩
    omega
  rcases d.alignment T (Nat.le_of_eq (seven ij).symm) with q|q|q <;>
    exact False.elim (q.emptyFive ij hb j o)
#print axioms otherFive
end Arc
namespace Arc
theorem Pair.impossible (D:Pair cs I J a b):False:=by
  obtain ⟨u,v,t⟩:=Tangent.wheel D.hb
  obtain ⟨x,y,z,B⟩:=unpack D.F D.A
  have s:=firstSum (cs:=cs) t J
  rw [D.F.shape.2.2,D.B] at s
  have l:=overlapSum B J t
  rw [D.equal] at l
  have ou:overlap cs I J a u=0:=by omega
  have ov:overlap cs I J a v=0:=by omega
  have a0:=(K3.Bridge.fullCross cs D.F.shape D.F.cover).2.1 I J a u D.ij D.ha t.second ou
  have a1:=(K3.Bridge.fullCross cs D.F.shape D.F.cover).2.1 I J a v D.ij D.ha t.third ov
  have g:=D.A
  have h:∃c<3,group cs J c=5 ∧ overlap cs I J a c=0:=by
    by_cases r:group cs J u=5
    · exact ⟨u,t.second,r,ou⟩
    exact ⟨v,t.third,by omega,ov⟩
  obtain ⟨c,hc,m,e⟩:=h
  obtain ⟨K,r,d,hd,n,p⟩:=otherFive D.F D.ij D.A m hc e
  have z0:=D.gap r hd n;omega
theorem uniqueColumn (sh:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3):
    ∀J,J≠I→∀b<3,4≤group cs J b:=by
  obtain ⟨_,_,_,B⟩:=unpack ⟨sh,cov⟩ g
  intro J j b hb
  have low:=B.F.low J b hb
  by_cases q:group cs J b=3
  · exact False.elim ((Pair.mk B.F (Ne.symm j) B.good hb g q).impossible)
  omega
theorem twoFives (sh:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3):
    ∃J K:Col,J≠I ∧ K≠I ∧ K≠J ∧ ∃b<3,∃c<3,
      overlap cs I J a b=0 ∧ overlap cs I K a c=0 ∧ group cs J b=5 ∧ group cs K c=5:=by
  obtain ⟨J,j,b,hb,h⟩:=mustInteract sh cov g
  have p:=uniqueColumn sh cov g J j b hb
  have e:group cs J b=5 ∧ overlap cs I J a b=0:=by omega
  obtain ⟨K,r,c,hc,n,t⟩:=otherFive ⟨sh,cov⟩ (Ne.symm j) g e.1 hb e.2
  exact ⟨J,K,j,r.1,r.2,b,hb,c,hc,e.2,n,e.1,t⟩
#print axioms uniqueColumn
#print axioms twoFives
#check uniqueColumn
#check twoFives
end Arc
end K3.Fair.Ridge
