import FairLink
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
theorem backward (I:Iso n f) (hi:i<n) (ha:a<3) :
    ∃j<n, ∃b<3, ∀x<3^n, qty i a (f x)=qty j b x := by
  cases n with
  | zero=>omega
  | succ n=>
    obtain ⟨g,J,t⟩:=One.liftPlace (n:=n) (show i≤n by omega)
    obtain ⟨b,c,w⟩:=Tangent.wheel ha
    have r:0<3^n:=Nat.pow_pos (by decide)
    have IJ:=I.seq J
    obtain ⟨u,U,u0⟩:=IJ.onto _ (dbnd ha r)
    obtain ⟨v,V,v0⟩:=IJ.onto _ (dbnd w.second r)
    have uv:dist (n+1) u v=1 := by
      rw [←IJ.dists _ _ U V,u0,v0,dstep _ _ r r,if_neg w.ab,OldTwelve.Rich.same]
    obtain ⟨j,hj,d,hd,h⟩:=axis U V uv
    refine ⟨j,hj,d,hd,?_⟩
    intro x hx
    rw [←h _ hx,Close,←IJ.dists _ _ U hx,←IJ.dists _ _ V hx,u0,v0]
    have e:=t _ (I.valid _ hx)
    obtain ⟨p,y,_,k,q⟩:=split1 (IJ.valid _ hx)
    change (g ∘ f) x /3^n=byPlace (f x) i at e
    rw [q,(dig_parts p k).1] at e
    rw [qty,←e,q,dstep _ _ r k,dstep _ _ r k]
    have ne:=w.ab
    split <;> split <;> split <;> split <;> omega

theorem recall (g:Good n cs) (h:∀x<3^n,qty i a (f x)=qty j b x) :
    total (cs.map f) (qty i a)=total cs (qty j b):=by
  simp only [total,List.map_map,Function.comp_def]
  apply congrArg List.sum;apply List.map_inj_left.mpr
  intro x m;exact h _ (g _ m)

structure Zone (n a b:Nat) (M U:List Nat) : Prop where
  full : Enough n ([a,b]++M++U)
  diff : ∀ i<n,byPlace a i≠byPlace b i
  extra : ∀ i<n,∀ d<3,byPlace a i≠d→byPlace b i≠d→
    5≤total (M++U) (qty i d) ∧ 4≤total M (qty i d)
theorem Zone.shift (e:Zone n a b M U) (ha:a<3^n) (hb:b<3^n)
    (gm:Good n M) (gu:Good n U) (I:Iso n f) : Zone n (f a) (f b) (M.map f) (U.map f) := by
  have g:Good n [a,b] := by
    intro x m;simp at m;rcases m with rfl|rfl <;> assumption
  constructor
  · have t:=image (One.append (One.append g gm) gu) e.full I
    simp only [List.map_append] at t;exact t
  · intro i hi r
    obtain ⟨j,hj,d,hd,u⟩:=backward I hi (show byPlace (f a) i<3 from Nat.mod_lt _ (by decide))
    have h:=u a ha;have k:=u b hb;have l:=e.diff j hj
    rw [qty,if_pos rfl,qty] at h
    rw [qty,if_pos r.symm,qty] at k
    split at h <;> split at k <;> omega
  intro i hi d hd u v
  obtain ⟨j,hj,t,ht,l⟩:=backward I hi hd
  have h:=l a ha;have k:=l b hb
  rw [qty,if_neg u,qty] at h
  rw [qty,if_neg v,qty] at k
  rw [←List.map_append,recall (One.append gm gu) l,recall gm l]
  exact e.extra j hj t ht (by split at h <;> omega) (by split at k <;> omega)
#print axioms Zone.shift
def hits (cs:List Nat) (i a:Nat):=total cs (qty i a)
def toll (cs:List Nat) (s i:Nat):=total cs (fun x=>T s i (byPlace x i))
theorem price (cs:List Nat) (s i:Nat) :
    toll cs s i=hits cs i 0*T s i 0 +hits cs i 1*T s i 1+hits cs i 2*T s i 2 := by
  unfold toll hits
  rw [←total_mul,←total_mul,←total_mul,←total_add,←total_add]
  apply total_eq;intro x _
  have b:byPlace x i<3:=Nat.mod_lt _ (by decide)
  rcases (show byPlace x i=0 ∨ byPlace x i=1 ∨ byPlace x i=2 by omega) with u|u|u<;>
     simp [qty,u]
def checkDues (n s t:Nat) := (List.range n).all (fun i=>
      T s i 0==T t i 0 && T s i 1==T t i 1 && T t i 2≤T s i 2)
def surcharge (n t:Nat) := total (List.range n) (fun i=>T t i 2)
def Far (n a b:Nat) := ∀i<n, byPlace a i≠2 ∧ byPlace b i≠2
theorem Zone.priced (B:Zone n a b M U) (A:Far n a b) (hi:i<n) (e:checkDues n s t=true) :
    4*(T s i 0+T s i 1+T s i 2)+T t i 2 ≤ toll ([a,b]++M) s i+toll U t i := by
  obtain ⟨⟨l,r⟩,u⟩:=(show (T s i 0=T t i 0 ∧ T s i 1=T t i 1)∧T t i 2≤T s i 2 from by
    have p:=List.all_eq_true.mp e i (List.mem_range.mpr hi)
    simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using p)
  have sup (j:Nat) (hj:j<3):4*T s i j≤ hits ([a,b]++M) i j*T s i j+hits U i j*T s i j := by
    rw [←Nat.add_mul,hits,hits,←total_append];exact Nat.mul_le_mul_right _ (B.full i hi j hj)
  have h0:=sup 0 (by decide);have h1:=sup 1 (by decide)
  obtain ⟨v,w⟩:=B.extra i hi 2 (by decide) (A i hi).1 (A i hi).2
  have p:4≤hits ([a,b]++M) i 2:=by rw [hits,total_append];omega
  have q:5≤hits ([a,b]++M) i 2+hits U i 2:=by
    rw [hits,hits,total_append];rw [total_append] at v;omega
  have h2: 4*T s i 2 + T t i 2≤hits ([a,b]++M) i 2*T s i 2 + hits U i 2*T t i 2 := by
    by_cases b0:5≤hits ([a,b]++M) i 2
    · have d:=Nat.mul_le_mul_right (T s i 2) b0;omega
    have d:=Nat.mul_le_mul_right (T s i 2) p
    have x:=Nat.mul_le_mul_right (T t i 2) (show 1≤hits U i 2 by omega)
    omega
  rw [price,price,←l,←r]
  omega

theorem tollSum (g:Good n cs) (s:Nat) :
    total cs (duty s n)=total (List.range n) (toll cs s) := by
  rw [total_eq cs _ _ (fun x m=>dutyForm s n x (g x m))]
  rw [total_swap _ _ (fun x i=>T s i (byPlace x i))];rfl
theorem Zone.aggregate (B:Zone n a b M U) (A:Far n a b) (g:Good n ([a,b]++M))
    (h:Good n U) (e:checkDues n s t=true):
    4*load s n+surcharge n t≤total ([a,b]++M) (duty s n)+total U (duty t n):=by
  rw [tollSum g,tollSum h,load,surcharge,←total_lmul,←total_add,←total_add]
  apply total_le;intro i m
  exact B.priced A (List.mem_range.mp m) e
#print axioms Zone.aggregate
end K3.Fair
