import FanFinish
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
def Dry (cs:List Nat) (I:Col)(a:Nat):Prop:=
  ∀K,K≠I→∀b<3,4≤group cs K b ∧ (overlap cs I K a b=0→6≤group cs K b)
def wing (I:Col)(a:Nat)(x:Nat)(K:Col):=part I a K (digit x K)
structure Layer (cs:List Nat)(I:Col)(a x y z:Nat):Prop where
  B:Trio cs I a x y z
  A:∀K,K≠I→Arrow cs I a K (digit x K) x
  dry:Dry cs I a
  score:∀K,K≠I→∀ c<3,digit x K≠c→group cs K c+overlap cs I K a c=6
theorem eight (I:Col):many (fun K=>K≠I)=8:=by
  have m:total cols (fun K=>Fan.tag (K≠I)+(if K=I then 1 else 0))=9:=by
    rw [total_eq _ _ (fun _=>1) (by
      intro K _;by_cases h:K=I<;>simp [h,Fan.tag]),total_const];rfl
  rw [total_add] at m
  have u:total cols (fun i=>if i=I then 1 else 0)=1:=(present I).2
  unfold many;dsimp only;omega
theorem seen (A:Arrow cs I a J b x)(B:Trio cs I a x y z) (k:K≠I)(j:K≠J)
    (hc:c<3)(off:digit x K≠c)(n:4≤group cs K c):
    7≤group cs K c+overlap cs I K a c+prod cs (part I a J b) (part I a K c):=by
  have m:NoTriple cs I J K a b c:=by
    intro w p;by_cases i:digit w I=a
    · by_cases v:digit w J=b
      · rw [A.unique p i v];exact .inr (.inr off)
      exact .inr (.inl v)
    exact .inl i
  have g:=B.debt A.diff k j A.good hc m
  have e:=A.count;have q:=A.size
  dsimp only at g;omega
theorem overlapSum (B:Trio cs I a x y z)(K:Col)(t:Tangent.Wheel b c d):
    overlap cs I K a b+overlap cs I K a c+overlap cs I K a d=3:=by
  have e:=t.first;have f:=t.second;have g:=t.third
  have l:=t.ab;have n:=t.ac;have u:=t.bc
  have m (w:Nat):on w K b+on w K c+on w K d=1:=by
    have q:=val w K
    unfold on;split<;>split<;>split<;>omega
  rw [B.piece,B.piece,B.piece]
  have sx:=m x;have sy:=m y;have sz:=m z;omega
theorem rare (B:Trio cs I a x y z)(dr:Dry cs I a)
    (A:Arrow cs I a J b x)(Z:Arrow cs I a K c x)(k:K≠J):
    prod cs (part I a J b) (part I a K c)≤1:=by
  obtain ⟨v,w,p⟩:=Tangent.wheel Z.good
  have sk:=Ne.symm Z.diff
  have b0:=seen A B sk k p.second (by rw [Z.bx];exact p.ab) (dr _ sk _ p.second).1
  have b1:=seen A B sk k p.third (by rw [Z.bx];exact p.ac) (dr _ sk _ p.third).1
  have b2:=Spread.sumProd (K:=K) A p
  have sum:=firstSum (cs:=cs) p K
  have t:=overlapSum B K p
  have e:=Z.count
  rw [B.F.shape.2.2,Z.size] at sum;omega
theorem charge (B:Trio cs I a x y z)(dr:Dry cs I a)(k:K≠I)(h:b<3):
    5≤group cs K b+overlap cs I K a b ∧
    (group cs K b+overlap cs I K a b=5→∃w∈[x,y,z],Arrow cs I a K b w):=by
  have d:=dr K k b h
  refine ⟨by omega,?_⟩
  intro s
  have t:overlap cs I K a b=1:=by omega
  obtain ⟨w,m,i,j⟩:=witness t
  exact ⟨w,by simpa using B.only m i,Ne.symm k,by omega,t,m,i,j⟩
theorem select (B:Trio cs I a x y z)(dr:Dry cs I a) (K:Col)(k:K≠I):
    ∃b,∃w∈[x,y,z],Arrow cs I a K b w:=by
  have s:=sum_groups cs K
  rw [B.F.shape.2.2] at s
  have t:=split_overlaps cs I K a
  rw [B.size] at t
  have u:=charge B dr k (b:=0) (by decide);have v:=charge B dr k (b:=1) (by decide)
  have w:=charge B dr k (b:=2) (by decide)
  by_cases l:group cs K 0+overlap cs I K a 0=5
  · exact ⟨0,u.2 l⟩
  by_cases m:group cs K 1+overlap cs I K a 1=5
  · exact ⟨1,v.2 m⟩
  exact ⟨2,w.2 (by omega)⟩
def picks (I:Col)(f:Col→Nat)(x:Nat)(K:Col):=K≠I ∧ digit x K=f K
structure Poll (cs:List Nat)(I:Col)(a x y z:Nat)(f:Col→Nat):Prop where
  B:Trio cs I a x y z
  dry:Dry cs I a
  each:∀K,K≠I→∃w∈[x,y,z],Arrow cs I a K (f K) w
variable {f:Col→Nat}
namespace Poll
variable (D:Poll cs I a x y z f)
include D
theorem swap:Poll cs I a y x z f:=by
  refine ⟨D.B.swap,D.dry,?_⟩
  intro k u;obtain ⟨w,h,p⟩:=D.each _ u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  exact ⟨w,by simp;omega,p⟩
theorem flip:Poll cs I a x z y f:=by
  refine ⟨D.B.flip,D.dry,?_⟩
  intro k u;obtain ⟨w,h,p⟩:=D.each _ u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  exact ⟨w,by simp;omega,p⟩
theorem arrow (p:picks I f x K):Arrow cs I a K (digit x K) x:=by
  obtain ⟨w,_,u⟩:=D.each _ p.1
  rw [p.2]
  exact ⟨u.diff,u.size,u.count,D.B.mx,D.B.ax,p.2⟩
theorem family :Sparse cs (picks I f x) (wing I a x):=by
  exact ⟨fun _ _ _ _=>part_le _ _ _ _ _,fun _ t=>(D.arrow t).width,
    fun _ _ s t h=>rare D.B D.dry (D.arrow s) (D.arrow t) (Ne.symm h)⟩
theorem cover (K:Col)(k:K≠I):picks I f x K ∨ picks I f y K ∨ picks I f z K:=by
  obtain ⟨w,m,q⟩:=D.each _ k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact .inl ⟨k,q.bx⟩
  · exact .inr (.inl ⟨k,q.bx⟩)
  exact .inr (.inr ⟨k,q.bx⟩)
theorem mass:8≤many (picks I f x)+many (picks I f y)+many (picks I f z):=by
  have q:=subadd (P:=fun K=>K≠I) (Q:=picks I f x)
       (R:=fun K=>picks I f y K ∨ picks I f z K) D.cover
  have p:=subadd (P:=fun K=>picks I f y K ∨ picks I f z K)
       (Q:=picks I f y) (R:=picks I f z) (fun _ r=>r)
  rw [eight] at q;omega
theorem oppose (t:picks I f y J)(u:picks I f x K):
    2≤prod cs (wing I a y J) (wing I a x K):=by
  have d:K≠J:=by
    intro r;subst K
    exact D.B.xy ((D.swap.arrow t).unique D.B.mx D.B.ax (u.2.trans t.2.symm))
  exact (D.swap.arrow t).different (D.arrow u) (Ne.symm D.B.xy) D.B.F D.B.size d
theorem majority (t:3≤many (picks I f x)):8≤many (picks I f x):=by
  have n:=D.B.F.shape.2.1
  have h:=D.family.large D.swap.family n t (fun _ _=>D.oppose)
  have p:=D.family.large D.flip.swap.family n t (fun _ _=>D.flip.oppose)
  have z:=D.mass
  have ei:4≤many (picks I f x):=by omega
  have a:=h.2 ei;have b:=p.2 ei;omega
omit D in
theorem win (t:8≤many (picks I f x))(k:K≠I):picks I f x K:=by
  by_cases b:picks I f x K
  · exact b
  have l:=fewer (P:=picks I f x) (Q:=remote I K) (by
    intro L h
    by_cases p:L=K
    · subst L;exact False.elim (b h)
    exact ⟨h.1,p⟩)
  rw [seven (Ne.symm k)] at l;omega
theorem forbid (m:8≤many (picks I f x)) (U:Arrow cs I a K b w) (e:w≠x) : False:=by
  let P:=fun L=>picks I f x L ∧ K≠L
  have h:=D.family.restrict (Q:=P) (fun _ u=>u.1)
  have v:=h.three D.B.F.shape.2.1 (fun _ _=>part_le _ _ _ _ _) U.width
    (fun l u=>U.different (D.arrow u.1) e D.B.F D.B.size (Ne.symm u.2))
  have b:=subadd (P:=picks I f x) (Q:=P) (R:=fun L=>K=L) (by
    intro i p;by_cases q:K=i
    · exact .inr q
    exact .inl ⟨p,q⟩)
  have n:=single (P:=fun L=>K=L) (fun _ _ e f=>e.symm.trans f)
  omega
theorem layer (m:3≤many (picks I f x)):Layer cs I a x y z:=by
  have t:=D.majority m
  refine ⟨D.B,fun _ k=>D.arrow (win t k),D.dry,?_⟩
  intro K k c hc o
  have v:=D.arrow (win t k)
  obtain ⟨d,e,h⟩:=Tangent.wheel (val x K)
  have bound (u:Nat)(hu:u<3)(l:digit x K≠u):6≤group cs K u+overlap cs I K a u:=by
    have e:=charge D.B D.dry k hu
    by_cases f:group cs K u+overlap cs I K a u=5
    · obtain ⟨w,_,r⟩:=e.2 f
      exact False.elim (D.forbid t r (by intro i;subst w;exact l r.bx))
    omega
  have l:=bound d h.second h.ab
  have r:=bound e h.third h.ac
  have g:=overlapSum D.B K h
  have p:=firstSum (cs:=cs) h K
  rw [v.size,D.B.F.shape.2.2] at p
  rw [v.count] at g
  have a0:=h.first;have a1:=h.second;have a2:=h.third;have b0:=h.ab;have b1:=h.ac;have b2:=h.bc
  rcases (show c=d ∨ c=e by omega) with rfl|rfl <;>omega
end Poll
theorem alignment (B:Trio cs I a x y z)(dr:Dry cs I a):
    Layer cs I a x y z ∨ Layer cs I a y x z ∨ Layer cs I a z x y:=by
  have s:∀K:Col,∃b,K≠I→∃w∈[x,y,z],Arrow cs I a K b w:=by
    intro K
    by_cases p:K=I
    · exact ⟨0,fun k=>False.elim (k p)⟩
    obtain ⟨b,h⟩:=select B dr K p
    exact ⟨b,fun _=>h⟩
  let f:=fun k=>Classical.choose (s k)
  have T:Poll cs I a x y z f:=⟨B,dr,fun k=>Classical.choose_spec (s k)⟩
  have n:=T.mass
  by_cases p:3≤many (picks I f x)
  · exact .inl (T.layer p)
  by_cases q:3≤many (picks I f y)
  · exact .inr (.inl (T.swap.layer q))
  exact .inr (.inr (T.flip.swap.layer (by omega)))
#print axioms alignment
end K3.Fair.Ridge
