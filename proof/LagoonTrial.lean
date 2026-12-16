import LagoonBill
import CoveFinish
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Lagoon
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
def pinned (n x:Nat) (M:List Nat) := ∀i<n,hits M i (byPlace x i) ≤ 1
theorem Live.pin (B:Live x M L): pinned 7 x M:=by
  intro i hi
  have s:=Cove.hits_total M i
  have l:=Cove.hits_total L i
  rw [B.m] at s
  rw [B.l] at l
  have t:=B.rich i hi (byPlace x i) (Nat.mod_lt _ (by decide))
  rw [show qty i (byPlace x i) x=1 from if_pos rfl] at t
  have p (j:Nat)(hj:j<3)(h:byPlace x i≠j):7≤2*hits M i j+hits L i j:=
    B.depth i hi j hj (if_neg h)
  have q:=Nat.mod_lt (x /3^i) (by decide:0<3)
  change byPlace x i<3 at q
  rcases (show byPlace x i=0∨byPlace x i=1∨byPlace x i=2 by omega) with h|h|h
  · rw [h] at t ⊢;have a:=p 1 (by decide) (by omega);have b:=p 2 (by decide) (by omega);omega
  · rw [h] at t ⊢;have a:=p 0 (by decide) (by omega);have b:=p 2 (by decide) (by omega);omega
  · rw [h] at t ⊢;have a:=p 0 (by decide) (by omega);have b:=p 1 (by decide) (by omega);omega
def zed (x y:Nat):=7-dist 7 x y
theorem score (hx:x<3^7)(hy:y<3^7) :
   zed x y = total (List.range 7) (fun i=>qty i (byPlace x i) y):=by
  have e:=Ridge.hits hy hx
  rw [OldTwelve.Rich.symm 7 y x] at e
  have h:total (List.range 7) (fun i=>qty i (byPlace x i) y)=total (List.range 7)
      (fun i=>Fan.tag (byPlace y i=byPlace x i)):=by
    apply total_eq;intro i _
    by_cases t:byPlace y i=byPlace x i
    · rw [Fan.goodTag t];exact if_pos t
    rw [Fan.badTag t];exact if_neg t
  unfold zed;omega
theorem Live.seven (B:Live x M L):total M (zed x) ≤ 7:=by
  rw [total_eq M _ _ (fun y m=>score B.high (B.mid _ m)),
    total_swap M _ (fun y i=>qty i (byPlace x i) y)]
  have h:=total_le (List.range 7) (fun i=>hits M i (byPlace x i)) (fun _=>1)
       (fun i m=>B.pin _ (List.mem_range.mp m))
  rw [total_const,List.length_range] at h
  exact h
def enough (a b c:Nat):=a+b+c+2*max a (max b c)≤7 ∨ a+b=0 ∨ b+c=0 ∨ a+c=0
instance (a b c:Nat):Decidable (enough a b c):=by unfold enough;infer_instance
def qualify (v:Quad):=enough (zed v.a v.b) (zed v.a v.c) (zed v.a v.d)
instance (v:Quad):Decidable (qualify v):=by unfold qualify;infer_instance
def Possible (v:Quad):=∃M L,Live v.a (small v++M) L
theorem Possible.good (h:Possible v):GoodQ 2187 v:=by
  obtain ⟨M,L,B⟩:=h
  refine ⟨B.high,B.mid _ ?_,B.mid _ ?_,B.mid _ ?_⟩ <;>simp [small]
theorem Possible.pin (h:Possible v):pinned 7 v.a (small v):=by
  obtain ⟨_,_,B⟩:=h
  intro i hi
  have p:=B.pin _ hi
  unfold hits at *
  rw [total_append] at p
  omega
theorem Possible.image (h:Possible v)(I:Iso 7 f) : Possible (v.app f):=by
  obtain ⟨M,L,B⟩:=h
  have t:=B.image I
  rw [List.map_append] at t
  exact ⟨_,_,t⟩
theorem cons {k:Nat} (m:M.length=k+1):∃a xs,M=a::xs ∧ xs.length=k:=by
  cases M with
  | nil=>simp at m
  | cons a xs=>exact ⟨a,xs,rfl,Nat.succ.inj m⟩
theorem Live.choose (B:Live x M L):∃v:Quad, Possible v ∧ qualify v:=by
  let le:=fun a b=>decide (zed x a ≤ zed x b)
  have t:=List.sorted_mergeSort (le:=le)
    (by intro a b c; simp only [le,decide_eq_true_eq];omega)
    (by intro a b; simp only [le,Bool.or_eq_true,decide_eq_true_eq];omega) M
  have e:=List.mergeSort_perm M le
  have l:=e.length_eq.trans B.m
  obtain ⟨b,U,u,lu⟩:=cons l
  obtain ⟨c,V,v,lv⟩:=cons lu
  obtain ⟨d,X,w,lw⟩:=cons lv
  obtain ⟨p,Y,z,lz⟩:=cons lw
  obtain ⟨q,Z,g,lg⟩:=cons lz
  rw [u,v,w,z,g,List.length_eq_zero_iff.mp lg] at e t
  have b' := B.rearrange e.symm
  refine ⟨⟨x,b,c,d⟩,⟨[p,q],L,b'⟩,?_⟩
  have i:=b'.seven
  simp only [total_cons,total_nil] at i
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,le,decide_eq_true_eq] at t
  have h₁:=t.1 d (.inr (.inl rfl))
  have h₂:=t.2.1 d (.inl rfl)
  have h₃:=t.2.2.1 p (.inl rfl)
  have h₄:=t.2.2.1 q (.inr rfl)
  change enough (zed x b) (zed x c) (zed x d)
  left;omega
theorem early (a b c:Nat):min a (min b c)=min b (min a c):=by rw [←Nat.min_assoc,Nat.min_comm a b,Nat.min_assoc]
theorem late (a b c:Nat):max a (max b c)=max b (max a c):=by rw [←Nat.max_assoc,Nat.max_comm a b,Nat.max_assoc]
def sort3 (a b c:Nat) : Nat×Nat×Nat :=
 let first:=min a (min b c)
 let last:=max a (max b c)
 (first,a+b+c-first-last,last)
def shape (a b c u v w:Nat):=sort3 (8*a+u) (8*b+v) (8*c+w)
def stamp (v:Quad) :=shape (zed v.a v.b) (zed v.a v.c) (zed v.a v.d)
    (dist 7 v.c v.d) (dist 7 v.b v.d) (dist 7 v.b v.c)
def order (a b u t:Nat):=a<b ∨ a=b ∧ t≤u
instance (a b u t:Nat):Decidable (order a b u t):=by unfold order;infer_instance
def aligned (v:Quad):=
 order (zed v.a v.b) (zed v.a v.c) (dist 7 v.c v.d) (dist 7 v.b v.d) ∧
 order (zed v.a v.c) (zed v.a v.d) (dist 7 v.b v.d) (dist 7 v.b v.c)
instance (v:Quad):Decidable (aligned v):=by unfold aligned;infer_instance
theorem orderTotal (a b u v:Nat):order a b u v ∨ order b a v u:=by unfold order;omega
theorem orderTrans (p:order a b u k)(q:order b c k r):order a c u r:=by
  unfold order at *;omega
structure Trial (v:Quad) (s:Nat×Nat×Nat):Prop where
 poss:Possible v
 choice:qualify v
 form:stamp v=s
namespace Trial
variable {S:Nat×Nat×Nat}
theorem image (t:Trial v S)(I:Iso 7 f) : Trial (v.app f) S:=by
  obtain ⟨a,b,c,d⟩:=t.poss.good
  have h:∀x y,x<2187→y<2187→zed (f x) (f y)=zed x y:=by
    intro x y hx hy;rw [zed,zed,I.dists _ _ hx hy]
  refine ⟨t.poss.image I,?_,?_⟩
  · simp only [qualify,Quad.app,h _ _ a b,h _ _ a c,h _ _ a d];exact t.choice
  simp only [stamp,Quad.app,h _ _ a b,h _ _ a c,h _ _ a d,
    I.dists _ _ c d,I.dists _ _ b d,I.dists _ _ b c]
  exact t.form
theorem swap (t:Trial ⟨x,a,b,c⟩ S):Trial ⟨x,b,a,c⟩ S:=by
  obtain ⟨M,L,B⟩:=t.poss
  refine ⟨⟨M,L,B.rearrange (.swap _ _ _)⟩,?_,?_⟩
  · simpa only [qualify,enough,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.max_comm,late,Nat.max_assoc,or_comm,or_left_comm,or_assoc] using t.choice
  rw [←t.form]
  simp [stamp,shape,sort3,OldTwelve.Rich.symm 7 b a,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,
    Nat.min_comm,Nat.min_assoc,early,Nat.max_comm,Nat.max_assoc,late]
theorem flip (t:Trial ⟨x,a,b,c⟩ S):Trial ⟨x,a,c,b⟩ S:=by
  obtain ⟨M,L,B⟩:=t.poss
  refine ⟨⟨M,L,B.rearrange (.cons _ (.swap _ _ _))⟩,?_,?_⟩
  · simpa only [qualify,enough,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.max_comm,late,Nat.max_assoc,or_comm,or_left_comm,or_assoc] using t.choice
  rw [←t.form]
  simp [stamp,shape,sort3,OldTwelve.Rich.symm 7 c b,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm,
    Nat.min_comm,Nat.min_assoc,early,Nat.max_comm,Nat.max_assoc,late]
theorem arrange (t:Trial v S):∃w:Quad,Trial w S ∧ aligned w:=by
  obtain ⟨x,a,b,c⟩:=v
  have ab:=orderTotal (zed x a) (zed x b) (dist 7 b c) (dist 7 a c)
  have ac:=orderTotal (zed x a) (zed x c) (dist 7 b c) (dist 7 a b)
  have bc:=orderTotal (zed x b) (zed x c) (dist 7 a c) (dist 7 a b)
  rcases ab with e|e
  · rcases bc with u|u
    · exact ⟨_,t,e,u⟩
    rcases ac with j|j
    · exact ⟨_,t.flip,by simp only [aligned,OldTwelve.Rich.symm 7 c b];exact ⟨j,u⟩⟩
    exact ⟨_,t.flip.swap,by simp only [aligned,OldTwelve.Rich.symm 7 c b,OldTwelve.Rich.symm 7 c a];exact ⟨j,e⟩⟩
  rcases ac with j|j
  · exact ⟨_,t.swap,by simp only [aligned,OldTwelve.Rich.symm 7 b a];exact ⟨e,j⟩⟩
  rcases bc with u|u
  · exact ⟨_,t.swap.flip,by simp only [aligned,OldTwelve.Rich.symm 7 b a,OldTwelve.Rich.symm 7 c a];exact ⟨u,j⟩⟩
  exact ⟨_,t.swap.flip.swap,by simp only [aligned,OldTwelve.Rich.symm 7 b a,OldTwelve.Rich.symm 7 c a,OldTwelve.Rich.symm 7 c b];exact ⟨u,e⟩⟩
theorem ordered (t:Trial v S)(I:Iso 7 f)(h:aligned v):aligned (v.app f):=by
  obtain ⟨a,b,c,d⟩:=t.poss.good
  simp only [aligned,zed,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ a d,
    I.dists _ _ c d,I.dists _ _ b d,I.dists _ _ b c]
  exact h
end Trial
end K3.Fair.Lagoon
