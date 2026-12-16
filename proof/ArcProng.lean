import ArcGate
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
def markAt (P:Col→Prop)(I:Col)(a x u:Nat)(K:Col):=P K ∧ wing I a x K u=1
def matched (P:Col→Prop)(I:Col)(a x u v:Nat)(K:Col):=markAt P I a x u K ∧ markAt P I a x v K
def folds (P:Col→Prop)(y z:Nat)(K:Col):=P K ∧ digit y K=digit z K
structure Prong (cs:List Nat)(P:Col→Prop)(I:Col)(a x:Nat)(J:Col)(v w:Nat):Prop where
  j:P J
  mv:v∈cs
  mw:w∈cs
  vw:v≠w
  nv:¬markAt P I a x v J
  nw:¬markAt P I a x w J
  cut:∀K,P K→K≠J→markAt P I a x v K ∨ markAt P I a x w K
theorem Prong.flip (p:Prong cs P I a x J v w):Prong cs P I a x J w v:=
  ⟨p.j,p.mw,p.mv,Ne.symm p.vw,p.nw,p.nv,fun _ h e=>(p.cut _ h e).symm⟩
theorem still (n:many P=7)(J K:Col)(Q:Col→Prop) (u:∀L,P L→L≠J→L≠K→Q L):5≤many Q:=by
  have m:=subadd (P:=P) (Q:=fun L=>L=J ∨ L=K) (R:=Q) (by
    intro L h
    by_cases g:L=J
    · exact .inl (.inl g)
    by_cases f:L=K
    · exact .inl (.inr f)
    exact .inr (u L h g f))
  have r:=union (fun L=>L=J) (fun L=>L=K)
  have p:=single (P:=fun L=>L=J) (fun _ _ a b=>a.trans b.symm)
  have q:=single (P:=fun L=>L=K) (fun _ _ a b=>a.trans b.symm)
  omega
namespace Aligned
variable (D:Aligned cs I a x y z P)
include D
theorem flip:Aligned cs I a x z y P:=⟨D.B.flip,D.sky,D.A,D.score,D.uniq⟩
theorem light:Sparse cs P (wing I a x):=
  ⟨fun _ _ _ _=>part_le _ _ _ _ _,fun _ p=>(D.A _ p).width,
    fun _ _ h u e=>rare D.B D.sky (D.A _ h) (D.A _ u) (Ne.symm e) u⟩
theorem edge (m:v∈cs)(n:w∈cs)(t:v≠w):
    many (matched P I a x v w)≤1:=by
  apply single
  intro i j e f
  by_cases h:i=j
  · exact h
  exact False.elim (t (D.light.common D.B.F.shape.2.1 e.1.1 f.1.1 h m n e.1.2 e.2.2 f.1.2 f.2.2))

theorem high (n:many P=7) (A:Prong cs P I a x J u v)(B:Prong cs P I a x K u w)(jk:J≠K):
    4≤many (markAt P I a x u):=by
  have h:v≠w:=by
    intro e;subst w
    rcases B.cut J A.j jk with r|r
    · exact A.nv r
    exact A.nw r
  have p:=still n J K (fun L=>markAt P I a x u L ∨ matched P I a x v w L) (by
    intro l h j k
    rcases A.cut l h j with p|p
    · exact .inl p
    rcases B.cut l h k with q|q
    · exact .inl q
    exact .inr ⟨p,q⟩)
  have r:=union (markAt P I a x u) (matched P I a x v w)
  have m:=D.edge A.mw B.mw h
  omega
theorem joint (n:many P=7) (A:Prong cs P I a x J u v)(B:Prong cs P I a x K w r):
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
  have p:=still n J K (fun L=>
      (matched P I a x u w L ∨ matched P I a x u r L) ∨ (matched P I a x v w L ∨ matched P I a x v r L)) (by
    intro L h j k
    rcases A.cut L h j with z|z <;>rcases B.cut L h k with y|y <;>unfold matched<;>simp [z,y])
  have b:=union (matched P I a x u w) (matched P I a x u r)
  have c:=union (matched P I a x v w) (matched P I a x v r)
  have q:=union (fun l=>matched P I a x u w l ∨ matched P I a x u r l)
    (fun l=>matched P I a x v w l ∨ matched P I a x v r l)
  omega

theorem notXY (j:P J):digit x J≠digit y J:=by
  intro e
  exact D.B.xy (((D.A J j).unique D.B.my D.B.ay e.symm).symm)
theorem notXZ (j:P J):digit x J≠digit z J:=D.flip.notXY j
theorem quota (j:P J)(k:P K)(d:K≠J)(h:c<3)(e:digit x K≠c):
    1≤prod cs (wing I a x J) (part I a K c):=by
  have v:=seen (D.A _ j) D.B (D.sky _ k).1 d h e ((D.sky _ k).2 _ h).1
  rw [D.score _ k _ h e] at v
  unfold wing;omega
theorem groupY (j:P J) (m:digit y J=digit z J):
    group cs J (digit y J)=4 ∧ overlap cs I J a (digit y J)=2:=by
  have e:=D.score _ j _ (val y J) (D.notXY j)
  have t:overlap cs I J a (digit y J)=2:=by
    rw [D.B.piece];simp [on,m.symm,D.notXY j]
  omega
theorem fork (j:P J)(m:digit y J=digit z J):∃v w,Prong cs P I a x J v w:=by
  have g:=D.groupY j m
  have v:total cs (part I a J (digit y J))=2:=by
    have h:=part_split cs I J a (digit y J);omega
  obtain ⟨u,n,w,p,d,h,k,t⟩:=alloc D.B.F.shape.2.1 v (fun _ _=>part_le _ _ _ _ _)
  obtain ⟨_,b0⟩:=(part_hit _ _ _ _ _).mp h
  obtain ⟨_,b1⟩:=(part_hit _ _ _ _ _).mp k
  have off (r:Nat)(q:digit r J=digit y J):¬markAt P I a x r J:=by
    intro e
    exact D.notXY j (((part_hit _ _ _ _ _).mp e.2).2.symm.trans q)
  refine ⟨u,w,j,n,p,d,off _ b0,off _ b1,?_⟩
  intro L l e
  have fl:=D.quota l j (Ne.symm e) (val y J) (D.notXY j)
  obtain ⟨r,r0,z⟩:=witnesses (f:=fun r=>wing I a x L r*part I a J (digit y J) r) fl
  have g:=unitOf (part_le _ _ _ _ _) (part_le _ _ _ _ _) z
  rcases t r r0 g.2 with rfl|rfl
  · exact .inl ⟨l,g.1⟩
  exact .inr ⟨l,g.1⟩

theorem thinWhen (g:4≤many (markAt P I a x u))(m:u∈cs)(d:markAt P I a x u K):
    digit y K≠digit z K:=by
  intro e
  obtain ⟨r,s,c⟩:=D.fork d.1 e
  have ur:u≠r:=by intro b;subst r;exact c.nv d
  have us:u≠s:=by intro b;subst s;exact c.nw d
  have h:=subadd (P:=markAt P I a x u) (Q:=fun i=>i=K)
    (R:=fun i=>matched P I a x u r i ∨ matched P I a x u s i) (by
      intro i h
      by_cases v:i=K
      · exact .inl v
      rcases c.cut i h.1 v with p|p
      · exact .inr (.inl ⟨h,p⟩)
      exact .inr (.inr ⟨h,p⟩))
  have k:=single (P:=fun i=>i=K) (fun _ _ a b=>a.trans b.symm)
  have p:=union (matched P I a x u r) (matched P I a x u s)
  have o:=D.edge m c.mv ur;have z0:=D.edge m c.mw us
  omega
theorem thinCount (n:many P=7) : many (folds P y z)≤3:=by
  by_cases b:2≤many (folds P y z)
  · obtain ⟨J,K,p,q,r⟩:=two b
    obtain ⟨u,v,t⟩:=D.fork p.1 p.2
    obtain ⟨w,j,o⟩:=D.fork q.1 q.2
    have d:∃u∈cs,4≤many (markAt P I a x u):=by
      rcases D.joint n t o with rfl|rfl|rfl|rfl
      · exact ⟨_,t.mv,D.high n t o r⟩
      · exact ⟨_,t.mv,D.high n t o.flip r⟩
      · exact ⟨_,t.mw,D.high n t.flip o r⟩
      exact ⟨_,t.mw,D.high n t.flip o.flip r⟩
    obtain ⟨w,m,k⟩:=d
    have bound:many (folds P y z)+many (markAt P I a x w)≤many P:=by
      rw [many,many,many,←total_add]
      apply total_le;intro i _
      by_cases a:markAt P I a x w i
      · have f:¬folds P y z i:=fun e=>D.thinWhen k m a e.2
        rw [goodTag a,badTag f,goodTag a.1];decide
      rw [badTag a,Nat.add_zero]
      by_cases h:folds P y z i
      · rw [goodTag h,goodTag h.1];decide
      rw [badTag h];omega
    omega
  omega
theorem different (n:many P=7):∃K,P K ∧ digit y K≠digit z K:=by
  by_cases h:∃K,P K ∧ digit y K≠digit z K
  · exact h
  have b:=D.thinCount n
  have t:=fewer (P:=P) (Q:=folds P y z) (fun i m=>⟨m,by
    by_cases e:digit y i=digit z i
    · exact e
    exact False.elim (h ⟨i,m,e⟩)⟩)
  omega
#print axioms thinCount
end Aligned
end Arc
end K3.Fair.Ridge
