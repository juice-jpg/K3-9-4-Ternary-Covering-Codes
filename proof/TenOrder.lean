import TenMask
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.TenGraph
open K3.Double
variable {i j : Col} {a b c d : Nat} {xs ys : List Nat}

def rest (xs : List Nat) (i : Col) (a b : Nat) : List Nat :=
  xs.filter fun x => decide (digit x i ≠ a ∧ digit x i ≠ b)

def arrange (i : Col) (a b : Nat) (f : List Nat → List Nat) (xs : List Nat) :=
  f (fiber xs i a) ++ (f (fiber xs i b) ++ f (rest xs i a b))

def sort3 (i : Col) (a b : Nat) (xs : List Nat) := arrange i a b id xs

theorem sort3_perm (h : a ≠ b) (xs : List Nat) (i : Col) :
    (sort3 i a b xs).Perm xs := by
  let P (x : Nat) := decide (digit x i=a)
  let Q (x : Nat) := decide (digit x i=b)
  let t := xs.filter fun x => !P x
  have bmem : t.filter Q = fiber xs i b := by
    unfold t fiber
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases d : digit x i=b
    · simp [P,Q,d,h.symm]
    · simp [P,Q,d]
  have rmem : (t.filter fun x => !Q x) = rest xs i a b := by
    unfold t rest
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    simp [P,Q,Bool.and_comm]
  have hp := List.filter_append_perm Q t
  rw [bmem,rmem] at hp
  exact (hp.append_left (fiber xs i a)).trans (List.filter_append_perm P xs)

theorem arrange_perm (h : a≠b) (f : List Nat → List Nat) (hf : ∀ l, (f l).Perm l)
    (xs : List Nat) (i : Col) : (arrange i a b f xs).Perm xs := by
  exact ((hf _).append ((hf _).append (hf _))).trans (sort3_perm h xs i)

theorem fmem {x : Nat} (hx : x ∈ fiber xs i a) : digit x i=a :=
  of_decide_eq_true (List.mem_filter.mp hx).2

theorem rmem {x : Nat} (hx : x ∈ rest xs i a b) :
    digit x i≠a ∧ digit x i≠b := of_decide_eq_true (List.mem_filter.mp hx).2

theorem arrange_mask (h : a≠b) (f : List Nat → List Nat) (hf : ∀ l, (f l).Perm l)
    (xs : List Nat) (i : Col) :
    mask i a (arrange i a b f xs) = 2^(group xs i a)-1 ∧
    mask i b (arrange i a b f xs) = 2^(group xs i a)*(2^(group xs i b)-1) := by
  have t := hf (fiber xs i a)
  have u := hf (fiber xs i b)
  have v := hf (rest xs i a b)
  have left : ∀ x ∈ f (fiber xs i a), digit x i=a := fun _ m => fmem (t.subset m)
  have right : ∀ x ∈ f (fiber xs i b), digit x i=b := fun _ m => fmem (u.subset m)
  have L : ∀ x ∈ f (fiber xs i a), digit x i≠b := fun x m => (left x m) ▸ h
  have R : ∀ x ∈ f (fiber xs i b), digit x i≠a := fun x m => (right x m) ▸ h.symm
  have W : ∀ x ∈ f (rest xs i a b), digit x i≠a := fun _ m => (rmem (v.subset m)).1
  have Z : ∀ x ∈ f (rest xs i a b), digit x i≠b := fun _ m => (rmem (v.subset m)).2
  simp only [arrange,mask_append,all_one left,all_one right,all_zero L,all_zero R,
    all_zero W,all_zero Z,t.length_eq,u.length_eq,fiber_group,
    Nat.zero_add,Nat.mul_zero,Nat.add_zero,and_self]

theorem sort3_mask (h : a ≠ b) (xs : List Nat) (i : Col) :
    mask i a (sort3 i a b xs) = 2^(group xs i a)-1 ∧
    mask i b (sort3 i a b xs) = 2^(group xs i a)*(2^(group xs i b)-1) :=
  arrange_mask h id (fun _ => List.Perm.refl _) xs i

theorem group_split (xs : List Nat) (i j : Col) (a b v : Nat) (ab : a≠b) :
    overlap xs i j a v + (overlap xs i j b v + group (rest xs i a b) j v) =
    group xs j v := by
  have p := total_perm (sort3_perm ab xs i) (fun x => on x j v)
  unfold sort3 arrange at p
  rw [total_append,total_append] at p
  rw [← fiber_pair,← fiber_pair]
  exact p
end K3.TenGraph
namespace K3.TenGraph
open K3.Double
variable {i j : Col} {a b c d t : Nat} {xs ys : List Nat}

structure Short (xs : List Nat) (i : Col) (a b : Nat) : Prop where
  va : a<3
  vb : b<3
  ne : a≠b
  ga : group xs i a=3
  gb : group xs i b=3

def V (ys : List Nat) (i : Col) (a b : Nat) : Vertex := (mask i a ys,mask i b ys)
def target (t : Nat) := if t=1 then even else extra

theorem canonical (A : Short xs i a b) (B : Short xs j c d)
    (ac : overlap xs i j a c=1) (ad : overlap xs i j a d=t)
    (bc : overlap xs i j b c=1) (bd : overlap xs i j b d=1)
    (small : t=1 ∨ t=2) :
    ∃ ys, ys.Perm xs ∧ V ys i a b=base ∧ V ys j c d=target t := by
  let f := sort3 j c d
  have fp (l : List Nat) : (f l).Perm l := sort3_perm B.ne l j
  let ys := arrange i a b f xs
  have T := arrange_mask A.ne f fp xs i
  rw [A.ga,A.gb] at T
  refine ⟨ys,arrange_perm A.ne f fp xs i,?_,?_⟩
  · unfold V ys
    rw [T.1,T.2]
    rfl
  · have sc := group_split xs i j a b c A.ne
    have sd := group_split xs i j a b d A.ne
    rw [ac,bc,B.ga] at sc
    rw [ad,bd,B.gb] at sd
    have u : group (rest xs i a b) j c=1 := by omega
    have v : group (rest xs i a b) j d=2-t := by omega
    have X := sort3_mask B.ne (fiber xs i a) j
    have Y := sort3_mask B.ne (fiber xs i b) j
    have Z := sort3_mask B.ne (rest xs i a b) j
    rw [fiber_pair,fiber_pair,ac,ad] at X
    rw [fiber_pair,fiber_pair,bc,bd] at Y
    rw [u,v] at Z
    unfold V ys arrange f
    simp only [mask_append,X.1,X.2,Y.1,Y.2,Z.1,Z.2,
      (sort3_perm B.ne _ j).length_eq,fiber_group,A.ga,A.gb]
    rcases small with rfl|rfl <;> rfl

theorem Short.rev (A : Short xs i a b) : Short xs i b a :=
  ⟨A.vb,A.va,A.ne.symm,A.gb,A.ga⟩

theorem Short.okPerm (A : Short xs i a b) (len : xs.length=10) (p : ys.Perm xs) :
    ok (V ys i a b) := by
  have yl := p.length_eq.trans len
  have aa : group ys i a=3 := (total_perm p _).trans A.ga
  have bb : group ys i b=3 := (total_perm p _).trans A.gb
  have bound (z : Nat) : mask i z ys < 1024 := by
    have b := mask_lt i z ys
    rw [yl] at b
    exact b
  refine ⟨bound a,bound b,?_,?_,cross_disjoint i a b A.ne ys⟩
  · exact (yl ▸ mask_pop i a ys : pop 10 (mask i a ys)=group ys i a).trans aa
  · exact (yl ▸ mask_pop i b ys : pop 10 (mask i b ys)=group ys i b).trans bb

theorem adjacent (p : ys.Perm xs)
   (h1 : 0<overlap xs i j a c) (h2 : 0<overlap xs i j a d)
   (h3 : 0<overlap xs i j b c) (h4 : 0<overlap xs i j b d) :
   adj (V ys i a b) (V ys j c d)=true := by
  simp only [adj,V,Bool.and_eq_true,cross_pos]
  have q (u v : Nat) : overlap ys i j u v=overlap xs i j u v := total_perm p _
  simp only [q]
  exact ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
#print axioms canonical
end K3.TenGraph
