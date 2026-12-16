import RidgeFork
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Pivoted
variable (E:Pivoted cs I J a x y z u v)
include E
theorem spoke (h:route I a x u K):K≠J:=by intro e;subst K;exact E.P.nv h
theorem maskSum:total cs (fun w=>1-on w I a-mark u w)=10:=by
  have t:total cs (fun w=>1-on w I a-mark u w)+group cs I a+total cs (mark u)=14:=by
    rw [group,←total_add,←total_add,total_eq _ _ (fun _=>1) (by
      intro w _
      by_cases s:w=u
      · subst w;have m:digit u I≠a:=E.P.lv;simp [mark,on,m]
      have b:=Pivot.bound w I a
      simp [mark,s];omega),total_const,E.D.B.F.shape.2.2]
  rw [E.D.B.size,one E.P.mv E.D.B.F.shape.2.1] at t;omega
theorem coverAll :degree I a x u=5 ∧
    ∀w∈cs,loose I a w→w≠u→∃K,shared I a x u w K:=by
  let P:=route I a x u
  let f:=fun w K=>Fan.tag (P K)*(wing I a x K w-mark u w)
  let g:=fun w=>total cols (f w)
  let r:=fun w=>1-on w I a-mark u w
  have eq:total cs g=degree I a x u*2:=by
    unfold g
    rw [total_swap cs cols f,degree,many,←total_mul]
    apply total_eq;intro k _
    by_cases t:P k
    · have l:total cs (fun w=>wing I a x k w-mark u w)+total cs (mark u)=total cs (wing I a x k):=by
        rw [←total_add]
        apply total_eq;intro w _
        by_cases s:w=u
        · subst w;simp [mark,t.2]
        simp [mark,s]
      rw [one E.P.mv E.D.B.F.shape.2.1,E.D.light.each _ t.1] at l
      have t0:=goodTag t
      simp only [P] at t0
      simp only [f,P,t0,Nat.one_mul];omega
    have v:=badTag t
    simp only [P] at v
    simp only [f,P]
    simp [v,total_const]
  have cap:∀w∈cs,g w≤r w:=by
    intro w m
    by_cases e:w=u
    · subst w
      have y:g u=0:=by
        unfold g;rw [total_eq _ _ (fun _=>0) (by
          intro k _
          have h:wing I a x k u≤1:=part_le _ _ _ _ _
          simp [f,mark,Nat.sub_eq_zero_of_le h]),total_const,Nat.mul_zero]
      rw [y];omega
    by_cases j:digit w I=a
    · simp [g,f,wing,part,on,j,total_const]
    have c:r w=1:=by simp [r,on,j,mark,e]
    rw [c]
    unfold g f
    apply atMostOne
    · intro i _
      have t:wing I a x i w≤1:=part_le _ _ _ _ _;omega
    intro i j a b t s
    simp [mark,e] at t s
    by_cases l:i=j
    · exact l
    exact False.elim (e (E.D.light.common E.D.B.F.shape.2.1 a.1 b.1 l m E.P.mv t a.2 s b.2))
  have v:=total_le cs g r cap
  have sr:total cs r=10:=E.maskSum
  have n:=E.deg
  have k:degree I a x u=5:=by omega
  refine ⟨k,?_⟩
  intro w m e l
  have d:digit w I≠a:=e
  have q:=flat cap (by omega) w m
  have h:g w=1:=by rw [q];simp [r,on,d,mark,l]
  by_cases p:∃K,shared I a x u w K
  · exact p
  have z:g w=0:=by
    unfold g
    rw [total_eq _ _ (fun _=>0) (by
      intro K _
      by_cases t:P K
      · have u:wing I a x K w≠1:=fun g=>p ⟨K,t,t.1,g⟩
        have b:wing I a x K w≤1:=part_le _ _ _ _ _
        simp [f,show wing I a x K w=0 by omega]
      simp [f,badTag t]),total_const,Nat.mul_zero]
  omega
end Pivoted
def shadow (I J:Col)(a x u:Nat)(K:Col):=remote I J K ∧ ¬route I a x u K
namespace Pivoted
variable (E:Pivoted cs I J a x y z u v)
include E
theorem weight :many (shadow I J a x u)=2:=by
  have h:many (shadow I J a x u)+degree I a x u=many (remote I J):=by
    rw [degree,many,many,many,←total_add]
    apply total_eq;intro L _
    by_cases k:route I a x u L
    · have t:remote I J L:=⟨k.1,E.spoke k⟩
      simp [shadow,k,t,Fan.tag]
    by_cases g:remote I J L
    · rw [goodTag (P:=shadow I J a x u L) ⟨g,k⟩,badTag k,goodTag g]
    rw [badTag (P:=shadow I J a x u L) (fun h=>g h.1),badTag k,badTag g]
  rw [seven (Ne.symm E.P.j),E.coverAll.1] at h;omega
theorem touch (m:w∈cs) (r:route I a x w J):
    ∃L,shared I a x u w L:=by
  have q:=((part_hit _ _ _ _ _).mp r.2).1
  exact E.coverAll.2 w m q (fun p=>E.P.nv (p ▸ r))
theorem miss:∃w∈cs,route I a x w J ∧ ∀L,shadow I J a x u L → ¬route I a x w L:=by
  let Q:=shadow I J a x u
  let pay:=fun w K=>Fan.tag (Q K)*(wing I a x J w*wing I a x K w)
  have e:total cs (fun w=>total cols (pay w))≤many Q:=by
    rw [total_swap cs cols pay,many]
    apply total_le;intro i _
    by_cases b:Q i
    · have r:=E.D.light.rare J i E.P.j b.1.1 (Ne.symm b.1.2)
      simp only [pay,goodTag b,Nat.one_mul];exact r
    simp [pay,badTag b,total_const]
  by_cases h:∃w∈cs,route I a x w J ∧ ∀L,shadow I J a x u L → ¬route I a x w L
  · exact h
  have q:total cs (wing I a x J)≤total cs (fun w=>total cols (pay w)):=by
    apply total_le;intro w m
    by_cases a':wing I a x J w=1
    · have t:∃l,Q l ∧ route I a x w l:=by
        by_cases s:∃l,Q l ∧ route I a x w l
        · exact s
        exact False.elim (h ⟨w,m,⟨E.P.j,a'⟩,fun l p r=>s ⟨l,p,r⟩⟩)
      obtain ⟨l,p,d⟩:=t
      apply Nat.le_trans _ (term_le_total (present l).1 (pay w))
      simp [pay,goodTag p,a',d.2]
    have l:wing I a x J w≤1:=part_le _ _ _ _ _
    omega
  rw [E.D.light.each J E.P.j] at q
  have b:many Q=2:=E.weight;omega
theorem second (m:w∈cs):∃s∈cs,s≠w ∧ route I a x s J:=by
  by_cases q:∃s∈cs,s≠w ∧ route I a x s J
  · exact q
  have t:total cs (wing I a x J)≤total cs (mark w):=by
    apply total_le;intro i r
    have b:wing I a x J i≤1:=part_le _ _ _ _ _
    by_cases e:i=w
    · rw [mark,if_pos e];exact b
    have d:wing I a x J i≠1:=fun s=>q ⟨i,r,e,E.P.j,s⟩
    omega
  rw [E.D.light.each J E.P.j,one m E.D.B.F.shape.2.1] at t;omega
structure Target (I J K L:Col)(a x u w:Nat) :Prop where
  endJ:route I a x w J
  uK:route I a x u K
  uL:route I a x u L
  endL:route I a x w L
  nz:K≠L
  safe:∀p,remote I J p→route I a x w p→p=L
theorem target:∃w∈cs,∃K L,Target I J K L a x u w ∧ prod cs (wing I a x J) (wing I a x K)≥1:=by
  obtain ⟨w,m,j,q⟩:=E.miss
  obtain ⟨L,t,l⟩:=E.touch m j
  obtain ⟨r,n,b,g⟩:=E.second m
  obtain ⟨K,h,k⟩:=E.touch n g
  have u0:w≠u:=fun t=>E.P.nv (t ▸ j)
  have kl:K≠L:=by
    intro eq
    subst L
    exact b (E.D.light.common E.D.B.F.shape.2.1 E.P.j h.1 (Ne.symm (E.spoke h)) n m g.2 j.2 k.2 l.2)
  refine ⟨w,m,K,L,⟨j,h,t,l,kl,?_⟩,?_⟩
  · intro p e s
    by_cases ep:p=L
    · exact ep
    by_cases r0:route I a x u p
    · exact False.elim (u0 (E.D.light.common E.D.B.F.shape.2.1 e.1 t.1 ep m E.P.mv s.2 r0.2 l.2 t.2))
    exact False.elim (q _ ⟨e,r0⟩ s)
  have s:=term_le_total n (fun i=>wing I a x J i*wing I a x K i)
  rw [g.2,k.2] at s;exact s
end Pivoted
#print axioms Pivoted.target
end K3.Fair.Ridge
