import FanOpen
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fan
set_option maxHeartbeats 24000000
open K3.Double K3.Fair.Pivot K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
noncomputable def tag (P:Prop):Nat:=by classical exact if P then 1 else 0
theorem goodTag {P:Prop}(p:P):tag P=1:=by simp [tag,p]
theorem badTag {P:Prop}(p:¬P):tag P=0:=by simp [tag,p]
theorem smallTag (P:Prop):tag P≤1:=by unfold tag;split<;>decide
noncomputable def many (P:Col→Prop):=total cols (fun i=>tag (P i))
variable {P Q R:Col→Prop}
theorem get (n:0<many P):∃i,P i:=by
  by_cases u:∃i,P i
  · exact u
  have t:many P=0:=by
    rw [many,total_eq _ _ (fun _=>0) (by
      intro y _;exact badTag (fun h=>u ⟨y,h⟩)),total_const,Nat.mul_zero]
  omega
theorem single (h:∀i j,P i→P j→i=j):many P≤1:=by
  by_cases k:0<many P
  · obtain ⟨i,v⟩:=get k
    apply Nat.le_trans _ (Nat.le_of_eq (present i).2)
    apply total_le;intro j _
    by_cases n:P j
    · rw [if_pos (h j i n v),goodTag n];decide
    rw [badTag n];exact Nat.zero_le _
  omega
theorem two (h:2≤many P):∃i j,P i ∧ P j ∧ i≠j:=by
  by_cases u:∃i j,P i ∧ P j ∧ i≠j
  · exact u
  have m:=single (P:=P) (by intro i j a b;by_cases e:i=j;exact e;exact False.elim (u ⟨i,j,a,b,e⟩))
  omega
theorem fewer (h:∀i,P i→Q i):many P≤many Q:=by
  apply total_le
  intro i _
  by_cases k:P i
  · rw [goodTag k,goodTag (h i k)];decide
  rw [badTag k];exact Nat.zero_le _
theorem subadd (h:∀i,P i→Q i ∨ R i):many P≤many Q+many R:=by
  rw [many,many,many,←total_add]
  apply total_le;intro i _
  by_cases k:P i
  · rw [goodTag k]
    rcases h i k with t|t
    · rw [goodTag t];omega
    · rw [goodTag t];omega
  rw [badTag k];exact Nat.zero_le _
def remote (I J K:Col):Prop:=K≠I ∧ K≠J
theorem seven (ij:I≠J):many (remote I J)=7:=by
  have t:total cols (fun i=>tag (remote I J i)+(if i=I then 1 else 0)+(if i=J then 1 else 0))=9:=by
    rw [total_eq _ _ (fun _=>1) (by
      intro i _
      by_cases a:i=I
      · subst i;simp [tag,remote,ij]
      by_cases b:i=J
      · subst i;simp [tag,remote,a]
      simp [tag,remote,a,b]),total_const];rfl
  rw [total_add,total_add] at t
  have e:total cols (fun i=>if i=I then 1 else 0)=1:=(present I).2
  have f:total cols (fun i=>if i=J then 1 else 0)=1:=(present J).2
  unfold many;omega
theorem pick (ij:I≠J):∃K,remote I J K:=get (by rw [seven ij];decide)
theorem witnesses {f:Nat→Nat} (g:0<total cs f):∃u∈cs,0<f u:=by
  by_cases e:∃u∈cs,0<f u
  · exact e
  have v:total cs f=0:=by
    rw [total_eq _ _ (fun _=>0) (by
      intro w m
      change f w=0
      have s:¬0<f w:=fun p=>e ⟨w,m,p⟩;omega),total_const,Nat.mul_zero]
  omega
theorem disperse (n:cs.Nodup)(u:total cs S≤1)(h:x∈cs)(k:y∈cs)(a:0<S x)(b:0<S y):x=y:=by
  by_cases e:x=y
  · exact e
  have r:=total_le cs (fun v=>mark x v+mark y v) S (by
    intro v _
    by_cases s:v=x
    · subst v;simp [mark,e];omega
    by_cases t:v=y
    · subst v;simp [mark,s];omega
    simp [mark,s,t])
  rw [total_add,one h n,one k n] at r
  omega
def dyad (U:Nat→Nat) (i j:Nat):=if i=j then 0 else U i*U j
theorem pairTally (n:cs.Nodup)(h:∀u∈cs,S u≤1):
    total cs (fun i=>total cs (dyad S i))+total cs S=total cs S*total cs S:=by
  rw [←total_add,←total_mul]
  apply total_eq;intro i m
  have e:=dot m n S
  rw [←e,←total_add,←total_lmul]
  apply total_eq;intro j _
  rw [e]
  by_cases r:i=j
  · subst j;have u:=h i m;rcases (show S i=0 ∨ S i=1 by omega) with v|v <;>simp [dyad,mark,v]
  simp [dyad,mark,r,Ne.symm r]
variable {A B:Col→Nat→Nat}
structure Sparse (cs:List Nat)(P:Col→Prop)(A:Col→Nat→Nat) :Prop where
  thin:∀i,P i→∀w∈cs,A i w≤1
  each:∀i,P i→total cs (A i)=3
  rare:∀i j,P i→P j→i≠j→prod cs (A i) (A j)≤1
theorem mul01 (e:a≤1)(d:b≤1):a*b≤1:=by
  have g:=Nat.mul_le_mul e d;exact g
theorem distribute (P:Col→Prop) (f:Col→Nat)(n:Nat) (h:∀i,P i→n≤f i):
    many P*n≤total cols (fun i=>tag (P i)*f i):=by
  rw [many,←total_mul]
  apply total_le;intro i _
  by_cases k:P i
  · exact Nat.mul_le_mul_left _ (h i k)
  simp [badTag k]
theorem stitch (f:Col→Nat→Nat) (P:Col→Prop) (R:Nat→Nat) (n:Nat)
    (h:∀i,P i→n≤total cs (f i))
    (u:∀w∈cs,total cols (fun i=>tag (P i)*f i w)≤R w):many P*n≤total cs R:=by
  have b:=distribute P (fun i=>total cs (f i)) n h
  apply Nat.le_trans b
  rw [total_eq cols _ (fun i=>total cs (fun w=>tag (P i)*f i w)) (by
        intro i _;dsimp only;rw [total_lmul]),total_swap]
  apply total_le;exact u
theorem atMostOne (P:Col→Prop) (f:Col→Nat) (a:∀i,P i→f i≤1)
    (u:∀i j,P i→P j→f i=1→f j=1→i=j):total cols (fun i=>tag (P i)*f i)≤1:=by
  apply Nat.le_trans _ (single (P:=fun i=>P i ∧ f i=1) (by
    intro i j m n;exact u i j m.1 n.1 m.2 n.2))
  apply total_le;intro i _
  by_cases t:P i
  · have b:=a i t
    by_cases l:f i=1
    · rw [goodTag (show P i ∧ f i=1 from ⟨t,l⟩),goodTag t,l];decide
    simp [show f i=0 by omega]
  simp [badTag t]
theorem Sparse.common (D:Sparse cs P A)(n:cs.Nodup)
    (p:P I)(q:P J)(l:I≠J)(m:x∈cs)(r:y∈cs)
    (ax:A I x=1)(ay:A I y=1)(bx:A J x=1)(by':A J y=1):x=y:=by
  exact disperse (S:=fun w=>A I w*A J w) n (D.rare _ _ p q l) m r (by simp [ax,bx]) (by simp [ay,by'])
theorem unitOf (u:a≤1)(v:b≤1)(e:0<a*b):a=1 ∧ b=1:=by
  by_cases i:a=0
  · simp [i] at e
  by_cases j:b=0
  · simp [j] at e
  omega
theorem Sparse.three (D:Sparse cs P A)(n:cs.Nodup)(thin:∀w∈cs,S w≤1)
    (g:total cs S=3)(cross:∀i,P i→2≤prod cs S (A i)):many P≤3:=by
  let T:=fun i w=>S w*A i w
  have t:∀i,P i→∀w∈cs,T i w≤1:=fun i p w m=>mul01 (thin w m) (D.thin i p w m)
  have rhs:=pairTally n thin
  rw [g] at rhs
  have r:many P*2≤total cs (fun w=>total cs (dyad S w)):=by
    apply stitch (fun i w=>total cs (dyad (T i) w))
    · intro i p
      have b:=pairTally n (t i p)
      have x:2≤total cs (T i):=cross i p
      have y:=Nat.mul_le_mul_right (total cs (T i)) x
      rw [←b] at y
      omega
    intro w m
    rw [total_eq cols _ (fun i=>total cs (fun v=>tag (P i)*dyad (T i) w v)) (by
      intro i _;dsimp only;rw [total_lmul]),total_swap]
    apply total_le;intro v e
    by_cases a:w=v
    · simp [dyad,a,total_const]
    by_cases u:S w=1
    · by_cases h:S v=1
      · simp only [dyad,if_neg a,T,u,h,Nat.one_mul]
        apply atMostOne
        · intro i l;exact mul01 (D.thin _ l w m) (D.thin _ l v e)
        · intro i j l k x y
          by_cases s:i=j
          · exact s
          have b:=unitOf (D.thin _ l _ m) (D.thin _ l _ e) (show 0<A i w*A i v by omega)
          have c:=unitOf (D.thin _ k _ m) (D.thin _ k _ e) (show 0<A j w*A j v by omega)
          exact False.elim (a (D.common n l k s m e b.1 b.2 c.1 c.2))
      have v0:=thin v e
      simp [dyad,T,show S v=0 by omega,total_const]
    have w0:=thin w m
    simp [dyad,T,show S w=0 by omega,total_const]
  omega
theorem Sparse.twoBound (D:Sparse cs P A)(E:Sparse cs Q B)(n:cs.Nodup)
    (h:2≤many Q) (cross:∀i j,Q i→P j→2≤prod cs (B i) (A j)):many P≤2:=by
  by_cases r:0<many P
  · obtain ⟨i,j,pi,pj,ne⟩:=two h
    let T:=fun w=>B i w*B j w
    let V:=fun w=>B i w*(1-B j w)
    have low (l:Col)(pl:P l):1≤prod cs T (A l):=by
      have a:=cross i l pi pl
      have b:=cross j l pj pl
      have v:prod cs (B i) (A l)+prod cs (B j) (A l)≤total cs (A l)+prod cs T (A l):=by
        rw [prod,prod,prod,←total_add,←total_add]
        apply total_le;intro w m
        have z:=E.thin i pi w m;have t:=E.thin j pj w m
        rcases (show B i w=0 ∨ B i w=1 by omega) with x|x <;>
          rcases (show B j w=0 ∨ B j w=1 by omega) with y|y <;> simp [T,x,y] <;>omega
      rw [D.each l pl] at v;omega
    have hi:total cs T≤1:=E.rare _ _ pi pj ne
    have fixed (l:Col)(pl:P l) :∀w∈cs,T w=T w*A l w:=by
      have a:∀w∈cs,T w*A l w≤T w:=by
        intro w m;have z:=D.thin l pl w m
        exact Nat.le_trans (Nat.mul_le_mul_left (T w) z) (Nat.le_of_eq (Nat.mul_one _))
      have b:1≤total cs (fun w=>T w*A l w):=low _ pl
      have c:=total_le _ _ _ a
      exact fun w m=>(flat a (by omega) _ m).symm
    obtain ⟨o,po⟩:=get r
    have t:1≤total cs T:=by
      have m:=low o po
      rw [prod,total_eq _ _ T (fun w u=>(fixed o po w u).symm)] at m;exact m
    obtain ⟨x,m,gx⟩:=witnesses t
    have tx:T x=1:=by have b:=term_le_total m T;omega
    have bx:=unitOf (E.thin i pi _ m) (E.thin j pj _ m) gx
    have ax (l:Col)(pl:P l):A l x=1:=by
      have v:=fixed l pl x m;rw [tx,Nat.one_mul] at v;exact v.symm
    have sum:total cs V+total cs T=3:=by
      rw [←total_add,←E.each i pi]
      apply total_eq;intro v u
      have c:=E.thin j pj v u
      rcases (show B j v=0 ∨ B j v=1 by omega) with e|e<;>simp [V,T,e]
    have cap:many P*1≤total cs V:=by
      apply stitch (fun l w=>V w*A l w)
      · intro l pl
        have c:=cross i l pi pl
        have d:prod cs (B i) (A l)≤total cs (fun w=>V w*A l w)+total cs T:=by
          rw [prod,←total_add]
          apply total_le;intro v e
          have b:=E.thin j pj v e
          rcases (show B j v=0 ∨ B j v=1 by omega) with u|u
          · simp [T,V,u]
          have z:=D.thin l pl v e
          simp [T,V,u]
          exact Nat.le_trans (Nat.mul_le_mul_left (B i v) z) (Nat.le_of_eq (Nat.mul_one _))
        omega
      intro w mw
      have z:=E.thin i pi w mw
      have w1:V w≤1:=mul01 z (Nat.sub_le 1 _)
      rcases (show V w=0 ∨ V w=1 by omega) with d|d
      · simp [d,total_const]
      simp only [d,Nat.one_mul]
      apply atMostOne _ _ (fun _ e=>D.thin _ e _ mw)
      intro u v pu pv h1 h2
      by_cases e:u=v
      · exact e
      have r:=D.common n pu pv e m mw (ax u pu) h1 (ax v pv) h2
      rw [←r] at d
      simp [V,bx.2] at d
    omega
  omega
theorem Sparse.large (D:Sparse cs P A)(E:Sparse cs Q B)(n:cs.Nodup)
    (h:3≤many P) (cross:∀i j,Q i→P j→2≤prod cs (B i) (A j)):
    many Q≤1 ∧ (4≤many P→many Q=0):=by
  constructor
  · by_cases u:2≤many Q
    · have t:=D.twoBound E n u cross;omega
    omega
  intro a
  by_cases g:0<many Q
  · obtain ⟨i,p⟩:=get g
    have t:=D.three n (E.thin _ p) (E.each _ p) (fun j r=>cross i j p r)
    omega
  omega
#print axioms Sparse.large
end K3.Fair.Fan
