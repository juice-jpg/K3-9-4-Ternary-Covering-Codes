import FanCourt
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fan
set_option maxHeartbeats 24000000
open K3.Double K3.Fair.Pivot K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Crown
variable (D:Crown cs I J a x y z)
include D
theorem centered (r:remote I J K) (hb:b<3)(g:group cs J b=5)(o:overlap cs I J a b=0)
    (e:overlap cs J K b (digit y K)=1):False:=by
  have P:=D.shape K r
  have t:=Seven.dis3 (K:=K) (c:=digit y K) o
  let T:Slice cs:=⟨I,J,K,a,b,digit y K,D.ij,r.1,r.2,D.core.good,hb,val _ _,t⟩
  obtain ⟨w,mw,bw,kw⟩:=witness e
  have xb:=disjoint_imp o x D.core.mx D.core.ax
  have yb:=disjoint_imp o y D.core.my D.core.ay
  have zb:=disjoint_imp o z D.core.mz D.core.az
  have iw:digit w I≠a:=fun eq=>disjoint_imp o _ mw eq bw
  have yw:y≠w:=fun e=>yb (e ▸ bw)
  have ok:∀L,T.out L→Stand cs x y z L:=fun l u=>D.shape _ ⟨u.1,u.2.1⟩
  have sz:group cs I a+group cs J b+group cs K (digit y K)=13:=by rw [D.core.size,g,P.gy]
  have eq:twice cs I J K a b (digit y K)=2:=by
    have m:=(D.spread r).every _ (val y K)
    rw [twice,o,e,m]
  apply gate2 D.core.F T ok sz eq D.core.mx D.core.my D.core.mz mw yw D.core.xz <;>
    simp [Slice.digits,CrossBridge.tally,T,on,D.core.ax,D.core.ay,D.core.az,xb,yb,zb,P.xy,Ne.symm P.yz,bw,kw,iw]
theorem emptyFive (hb:b<3)(g:group cs J b=5)(o:overlap cs I J a b=0):False:=by
  obtain ⟨k,r⟩:=pick D.ij
  have F:=D.core.F
  have s:=D.core.size
  have B:=Seven.balanced F.shape F.cover D.ij D.core.good hb o (by omega)
  have w:=D.core.wheel (D.spread r)
  have l:=D.shape _ r
  have tx:=B k _ r.1 r.2 w.first
  have ty:=B k _ r.1 r.2 w.second
  have tz:=B k _ r.1 r.2 w.third
  have sum:overlap cs J k b (digit x k)+overlap cs J k b (digit y k)+overlap cs J k b (digit z k)=5:=by
    rw [overlap,overlap,overlap,←total_add,←total_add,←g,group]
    apply total_eq;intro u _
    have h:=val u k;have t:=w.first;have q:=w.second;have p:=w.third
    have l:=w.ab;have f:=w.ac;have d:=w.bc
    unfold on;split <;>split <;>split <;>split <;>first|decide|omega
  have i:=(D.spread r).every _ w.first
  have j:=(D.spread r).every _ w.second
  have k':=(D.spread r).every _ w.third
  have a:=l.gx;have b':=l.gy;have c:=l.gz
  dsimp only [twice] at tx ty tz
  by_cases v:overlap cs J k b (digit y k)=1
  · exact D.centered r hb g o v
  exact D.flip.centered r hb g o (by omega)
#print axioms emptyFive
def Solo (I J:Col)(y w:Nat)(K:Col):Prop:=
  remote I J K ∧ digit y K=digit w K ∧ ∀L,remote I J L→digit y L=digit w L→L=K
omit D in
theorem uniqueSolo (I J:Col)(y w:Nat):many (Solo I J y w)≤1:=
  single (fun i _ u p=>p.2.2 i u.1 u.2.1)
theorem inside (r:remote I J K) (A:Arrow cs I a J b x):
    NoTriple cs I J K a b (digit y K):=by
  intro w m
  by_cases e:digit w I=a
  · by_cases v:digit w J=b
    · rw [A.unique m e v];exact .inr (.inr (D.shape _ r).xy)
    exact .inr (.inl v)
  exact .inl e
theorem singleEdge (r:remote I J K) (A:Arrow cs I a J b x)
    (e:prod cs (part I a J b) (part I a K (digit y K))=1):
    ∃w∈cs,part I a J b w=1 ∧ Solo I J y w K:=by
  have cap:=D.inside r A
  rw [p_over cap] at e
  obtain ⟨w,mw,bw,kw⟩:=witness e
  have P:=D.shape K r
  have iw:digit w I≠a:=by
    intro t
    have u:=A.unique mw t bw
    rw [u] at kw;exact P.xy kw
  have aw:part I a J b w=1:=(part_hit _ _ _ _ _).mpr ⟨iw,bw⟩
  refine ⟨w,mw,aw,r,kw.symm,?_⟩
  intro L p eq
  by_cases a':L=K
  · exact a'
  let T:Slice cs:=⟨I,J,K,a,b,digit y K,D.ij,r.1,r.2,D.core.good,A.good,val _ _,cap⟩
  have z0:digit y J≠b:=fun q=>D.core.xy (A.unique D.core.my D.core.ay q).symm
  have z1:digit z J≠b:=fun q=>D.core.xz (A.unique D.core.mz D.core.az q).symm
  have sum:group cs I a+group cs J b+group cs K (digit y K)=12:=by rw [D.core.size,A.size,P.gy]
  have sz:twice cs I J K a b (digit y K)=3:=by rw [twice,A.count,(D.spread r).every _ (val _ _),e]
  have xw:x≠w:=fun h=>iw (h ▸ D.core.ax)
  have yw:y≠w:=fun h=>iw (h ▸ D.core.ay)
  have g:∀U,T.out U→Stand cs x y z U:=fun l u=>D.shape _ ⟨u.1,u.2.1⟩
  apply False.elim
  apply gate3 D.core.F T g ⟨L,⟨p.1,p.2,a'⟩,eq⟩ sum sz D.core.mx D.core.my D.core.mz mw D.core.xy xw yw <;>
    simp [T,Slice.digits,CrossBridge.tally,on,A.ax,D.core.ay,D.core.az,A.bx,z0,z1,P.xy,Ne.symm P.yz,iw,bw,kw]
theorem member (r:remote I J K) (A:Arrow cs I a J b x):
    ∃w∈cs,part I a J b w=1 ∧ (Solo I J y w K ∨ Solo I J z w K):=by
  have P:=D.shape K r
  have H:=D.spread r
  have E:=D.core
  have aa:=A.lower E.F E.size r.1 r.2 (val y K) P.xy (H.every _ (val y K))
  have b':=A.lower E.F E.size r.1 r.2 (val z K) P.xz (H.every _ (val z K))
  rw [P.gy] at aa
  rw [P.gz] at b'
  have q:=Spread.sumProd (K:=K) A (E.wheel H)
  by_cases s:prod cs (part I a J b) (part I a K (digit y K))=1
  · obtain ⟨w,m,u,v⟩:=D.singleEdge r A s
    exact ⟨w,m,u,.inl v⟩
  obtain ⟨w,m,u,v⟩:=D.flip.singleEdge r A (by omega)
  exact ⟨w,m,u,.inr v⟩
theorem reject (A:Arrow cs I a J b x):False:=by
  let f:=fun i w=>(tag (Solo I J y w i)+tag (Solo I J z w i))*part I a J b w
  have s:many (remote I J)*1≤total cs (fun w=>2*part I a J b w):=by
    apply stitch f
    · intro i h
      obtain ⟨w,m,g,v⟩:=D.member h A
      apply Nat.le_trans _ (term_le_total m (f i))
      unfold f;rw [g,Nat.mul_one]
      rcases v with t|t<;>rw [goodTag t]<;>omega
    intro w _
    have bound:total cols (fun i=>tag (remote I J i)*f i w)≤total cols (fun i=>f i w):=by
      apply total_le;intro i _
      exact Nat.le_trans (Nat.mul_le_mul_right _ (smallTag _)) (Nat.le_of_eq (Nat.one_mul _))
    apply Nat.le_trans bound
    unfold f
    rw [total_mul,total_add]
    apply Nat.mul_le_mul_right
    have u:=uniqueSolo I J y w;have v:=uniqueSolo I J z w
    unfold many at u v;omega
  rw [seven D.ij,total_lmul,A.width] at s;omega
theorem noArrow (A:Arrow cs I a J b w):False:=by
  by_cases h:w=x
  · subst w;exact D.reject A
  exact D.wrong A h
#print axioms noArrow
end Crown
end K3.Fair.Fan
