import RidgePoll
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
def route (I:Col)(a x w:Nat)(K:Col) := K≠I ∧ wing I a x K w=1
def loose (I:Col)(a:Nat)(v:Nat):=digit v I≠a
noncomputable def degree (I:Col)(a x v:Nat):=many (route I a x v)
def shared (I:Col)(a x u v:Nat)(K:Col):=route I a x u K ∧ route I a x v K
structure Fork (cs:List Nat)(I:Col)(a x:Nat)(J:Col)(v w:Nat):Prop where
  j:J≠I
  mv:v∈cs
  mw:w∈cs
  lv:loose I a v
  lw:loose I a w
  vw:v≠w
  nv:¬route I a x v J
  nw:¬route I a x w J
  cut:∀K,remote I J K→route I a x v K ∨ route I a x w K
theorem Fork.flip (p:Fork cs I a x J v w):Fork cs I a x J w v:=
  ⟨p.j,p.mw,p.mv,p.lw,p.lv,Ne.symm p.vw,p.nw,p.nv,fun _ h=>(p.cut _ h).symm⟩
theorem union (P Q:Col→Prop):many (fun i=>P i ∨ Q i)≤many P+many Q:=subadd (fun _ h=>h)
theorem except (I J K:Col)(P:Col→Prop) (u:∀L,remote I J L→L≠K→P L):6≤many P:=by
  have m:=subadd (P:=fun L=>L≠I) (Q:=fun L=>L=J ∨ L=K) (R:=P) (by
    intro L h
    by_cases g:L=J
    · exact .inl (.inl g)
    by_cases f:L=K
    · exact .inl (.inr f)
    exact .inr (u L ⟨h,g⟩ f))
  have r:=union (fun L=>L=J) (fun L=>L=K)
  have p:=single (P:=fun L=>L=J) (fun _ _ a b=>a.trans b.symm)
  have q:=single (P:=fun L=>L=K) (fun _ _ a b=>a.trans b.symm)
  rw [eight] at m
  omega
namespace Layer
variable (D:Layer cs I a x y z)
include D
theorem flip:Layer cs I a x z y:=⟨D.B.flip,D.A,D.dry,D.score⟩
theorem light:Sparse cs (fun K=>K≠I) (wing I a x):=
  ⟨fun _ _ _ _=>part_le _ _ _ _ _,fun _ p=>(D.A _ p).width,
    fun _ _ h u e=>rare D.B D.dry (D.A _ h) (D.A _ u) (Ne.symm e)⟩
theorem edge (m:v∈cs)(n:w∈cs)(t:v≠w):
    many (shared I a x v w)≤1:=by
  apply single
  intro i j e f
  by_cases h:i=j
  · exact h
  exact False.elim (t (D.light.common D.B.F.shape.2.1 e.1.1 f.1.1 h m n e.1.2 e.2.2 f.1.2 f.2.2))
theorem high (A:Fork cs I a x J u v)(B:Fork cs I a x K u w)(jk:J≠K):
    5≤degree I a x u:=by
  have h:v≠w:=by
    intro e;subst w
    rcases B.cut J ⟨A.j,jk⟩ with r|r
    · exact A.nv r
    exact A.nw r
  have p:=except I J K (fun L=>route I a x u L ∨ shared I a x v w L) (by
    intro l h k
    rcases A.cut l h with p|p
    · exact .inl p
    rcases B.cut l ⟨h.1,k⟩ with q|q
    · exact .inl q
    exact .inr ⟨p,q⟩)
  have r:=union (route I a x u) (shared I a x v w)
  have m:=D.edge A.mw B.mw h
  unfold degree;omega
theorem joint (A:Fork cs I a x J u v)(B:Fork cs I a x K w r):
    u=w ∨ u=r ∨ v=w ∨ v=r:=by
  by_cases uw:u=w
  · exact .inl uw
  by_cases ur:u=r
  · exact .inr (.inl ur)
  by_cases vw:v=w
  · exact .inr (.inr (.inl vw))
  by_cases vr:v=r
  · exact .inr (.inr (.inr vr))
  have e:=D.edge A.mv B.mv uw;have f:=D.edge A.mv B.mw ur
  have g:=D.edge A.mw B.mv vw;have h:=D.edge A.mw B.mw vr
  have p:=except I J K (fun L=>
      (shared I a x u w L ∨ shared I a x u r L) ∨ (shared I a x v w L ∨ shared I a x v r L)) (by
    intro L j k
    rcases A.cut L j with z|z <;>rcases B.cut L ⟨j.1,k⟩ with y|y <;>unfold shared<;>simp [z,y])
  have b:=union (shared I a x u w) (shared I a x u r)
  have c:=union (shared I a x v w) (shared I a x v r)
  have q:=union (fun l=>shared I a x u w l ∨ shared I a x u r l)
    (fun l=>shared I a x v w l ∨ shared I a x v r l)
  omega
theorem sameHigh (m:u∈cs)(n:v∈cs)(g:5≤degree I a x u)(h:5≤degree I a x v):u=v:=by
  by_cases s:u=v
  · exact s
  have e:=D.edge m n s
  have sum:degree I a x u+degree I a x v≤many (fun K=>K≠I)+many (shared I a x u v):=by
    rw [degree,degree,many,many,many,many,←total_add,←total_add]
    apply total_le;intro K _
    by_cases a0:K=I
    · simp [Fan.tag,shared,route,a0]
    by_cases l:route I a x u K <;>by_cases j:route I a x v K <;>simp [Fan.tag,l,j,shared,a0]
  rw [eight] at sum
  omega
end Layer
theorem alloc (n:cs.Nodup)(s:total cs S=2)(c:∀w∈cs,S w≤1):
    ∃v∈cs,∃w∈cs,v≠w ∧ S v=1 ∧ S w=1 ∧ ∀t∈cs,S t=1→ t=v ∨ t=w:=by
  obtain ⟨v,m,p⟩:=witnesses (show 0<total cs S by omega)
  have h:S v=1:=by have u:=c _ m;omega
  by_cases e:∃w∈cs,w≠v ∧ S w=1
  · obtain ⟨w,n,d,f⟩:=e
    refine ⟨v,m,w,n,Ne.symm d,h,f,?_⟩
    intro t l g
    by_cases u:t=v
    · exact .inl u
    by_cases q:t=w
    · exact .inr q
    have a:=List.perm_cons_erase m
    have b:=List.perm_cons_erase ((List.mem_erase_of_ne d).mpr n)
    have j: t∈(cs.erase v).erase w:=(List.mem_erase_of_ne q).mpr ((List.mem_erase_of_ne u).mpr l)
    have r:=term_le_total j S
    have k:=total_perm (a.trans (List.Perm.cons v b)) S
    rw [total_cons,total_cons] at k;omega
  have q:=List.perm_cons_erase m
  have u:=total_perm q S
  rw [total_cons] at u
  obtain ⟨w,r,b⟩:=witnesses (show 0<total (cs.erase v) S by omega)
  have d:=List.nodup_cons.mp (q.nodup_iff.mp n)
  have g:=List.mem_of_mem_erase r
  have l:=c w g
  exact False.elim (e ⟨w,g,(by intro z;subst w;exact d.1 r),by omega⟩)
namespace Layer
variable (D:Layer cs I a x y z)
include D
theorem notXY (j:J≠I):digit x J≠digit y J:=by
  intro e
  exact D.B.xy (((D.A J j).unique D.B.my D.B.ay e.symm).symm)
theorem notXZ (j:J≠I):digit x J≠digit z J:=D.flip.notXY j
theorem quota (j:J≠I)(k:K≠I)(d:K≠J)(h:c<3)(e:digit x K≠c):
    1≤prod cs (wing I a x J) (part I a K c):=by
  have v:=seen (D.A _ j) D.B k d h e (D.dry _ k _ h).1
  rw [D.score _ k _ h e] at v
  unfold wing;omega
theorem groupY (j:J≠I) (m:digit y J=digit z J):
    group cs J (digit y J)=4 ∧ overlap cs I J a (digit y J)=2:=by
  have e:=D.score _ j _ (val y J) (D.notXY j)
  have t:overlap cs I J a (digit y J)=2:=by
    rw [D.B.piece];simp [on,m.symm,D.notXY j]
  omega
theorem fork (j:J≠I)(m:digit y J=digit z J):∃v w,Fork cs I a x J v w:=by
  have g:=D.groupY j m
  have v:total cs (part I a J (digit y J))=2:=by
    have h:=part_split cs I J a (digit y J);omega
  obtain ⟨u,n,w,p,d,h,k,t⟩:=alloc D.B.F.shape.2.1 v (fun _ _=>part_le _ _ _ _ _)
  obtain ⟨a0,b0⟩:=(part_hit _ _ _ _ _).mp h
  obtain ⟨a1,b1⟩:=(part_hit _ _ _ _ _).mp k
  have off (r:Nat)(q:digit r J=digit y J):¬route I a x r J:=by
    intro e
    exact D.notXY j (((part_hit _ _ _ _ _).mp e.2).2.symm.trans q)
  refine ⟨u,w,j,n,p,a0,a1,d,off _ b0,off _ b1,?_⟩
  intro L l
  have fl:=D.quota l.1 j (Ne.symm l.2) (val y J) (D.notXY j)
  obtain ⟨r,r0,z⟩:=witnesses (f:=fun r=>wing I a x L r*part I a J (digit y J) r) fl
  have g:=unitOf (part_le _ _ _ _ _) (part_le _ _ _ _ _) z
  rcases t r r0 g.2 with rfl|rfl
  · exact .inl ⟨l.1,g.1⟩
  exact .inr ⟨l.1,g.1⟩
theorem find (j:J≠I)(k:K≠I)(d:J≠K)
    (u:digit y J=digit z J)(v:digit y K=digit z K):
    ∃r t,Fork cs I a x J r t ∧ 5≤degree I a x r:=by
  obtain ⟨v1,v2,h⟩:=D.fork j u
  obtain ⟨w1,w2,g⟩:=D.fork k v
  rcases D.joint h g with rfl|rfl|rfl|rfl
  · exact ⟨_,_,h,D.high h g d⟩
  · exact ⟨_,_,h,D.high h g.flip d⟩
  · exact ⟨_,_,h.flip,D.high h.flip g d⟩
  exact ⟨_,_,h.flip,D.high h.flip g.flip d⟩
end Layer
structure Pivoted (cs:List Nat)(I J:Col)(a x y z u v:Nat) :Prop where
  D:Layer cs I a x y z
  P:Fork cs I a x J u v
  deg:5≤degree I a x u
  merge:digit y J=digit z J
  other:∃L,remote I J L ∧ digit y L=digit z L
theorem Layer.gather (D:Layer cs I a x y z):∃J u v,Pivoted cs I J a x y z u v:=by
  obtain ⟨J,K,j,k,d,b,hb,c,hc,e,f,_,_⟩:=Fan.twoMissing D.B.F.shape D.B.F.cover D.B.size
  have bad (L:Col)(l:L≠I)(t:Nat)(h:t<3)(o:overlap cs I L a t=0):digit y L=digit z L:=by
    have a:=disjoint_imp o x D.B.mx D.B.ax
    have b:=disjoint_imp o y D.B.my D.B.ay
    have c:=disjoint_imp o z D.B.mz D.B.az
    have e:=D.notXY l;have f:=D.notXZ l
    have xx:=val x L;have yy:=val y L;have zz:=val z L;omega
  have p:=bad J j b hb e;have q:=bad K k c hc f
  obtain ⟨r,w,fk,deg⟩:=D.find j k (Ne.symm d) p q
  exact ⟨J,r,w,D,fk,deg,p,K,⟨k,d⟩,q⟩
namespace Pivoted
variable (E:Pivoted cs I J a x y z u v)
include E
theorem separate (h:route I a x u K):digit y K≠digit z K:=by
  intro b
  obtain ⟨r,s,t⟩:=E.D.fork h.1 b
  have jk:J≠K:=by intro e;subst K;exact E.P.nv h
  rcases E.D.joint E.P t with d|d|d|d
  · rw [d] at h;exact t.nv h
  · rw [d] at h;exact t.nw h
  · subst r
    exact E.P.vw (E.D.sameHigh E.P.mv E.P.mw E.deg (E.D.high E.P.flip t jk))
  · subst s
    exact E.P.vw (E.D.sameHigh E.P.mv E.P.mw E.deg (E.D.high E.P.flip t.flip jk))
end Pivoted
end K3.Fair.Ridge
