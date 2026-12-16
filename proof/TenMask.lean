import TenPaint
import TenForces
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.TenGraph
theorem paint_bound {B : Vertex} {p : Painting} (hp : check B p=true)
    (xs : List Vertex) (good : ∀ x ∈ xs, ok x)
    (ha : ∀ x ∈ xs, adj base x=true) (hb : ∀ x ∈ xs, adj B x=true)
    (pair : xs.Pairwise (fun x y => adj x y = true)) : xs.length ≤ p.length := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at hp
  have label : ∀ x, ∃ r, x ∈ xs → r ∈ List.range p.length ∧ x ∈ p.getD r [] := by
    intro x
    by_cases h : x ∈ xs
    · obtain ⟨x₁,x₂,y₁,y₂,xy⟩ := good x h
      have A := ha x h
      have D := hb x h
      simp only [adj,Bool.and_eq_true] at A D
      have u : x.1 ∈ eligible B := by
        simp only [eligible,tripleMasks,List.mem_filter,List.mem_range,beq_iff_eq,Bool.and_eq_true]
        exact ⟨⟨x₁,y₁⟩,⟨⟨A.1.1.1,A.1.2⟩,D.1.1.1⟩,D.1.2⟩
      have v : x.2 ∈ eligible B := by
        simp only [eligible,tripleMasks,List.mem_filter,List.mem_range,beq_iff_eq,Bool.and_eq_true]
        exact ⟨⟨x₂,y₂⟩,⟨⟨A.1.1.2,A.2⟩,D.1.1.2⟩,D.2⟩
      have hx := hp.1 x.1 u x.2 v
      rw [xy,Bool.false_or] at hx
      obtain ⟨r,rp,mem⟩ := List.any_eq_true.mp hx
      exact ⟨r,fun _ => ⟨rp,List.contains_iff_mem.mp mem⟩⟩
    · exact ⟨0,fun ht => False.elim (h ht)⟩
  let f (x : Vertex) := Classical.choose (label x)
  have hf (x : Vertex) (hx : x ∈ xs) : f x ∈ List.range p.length ∧ x ∈ p.getD (f x) [] :=
    Classical.choose_spec (label x) hx
  have nd : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine pair.imp_of_mem ?_
    intro x y hx hy hadj h
    have hy' := (hf y hy).2
    rw [← h] at hy'
    have bad := hp.2 (f x) (hf x hx).1 x (hf x hx).2 y hy'
    simp [hadj] at bad
  have sub : xs.map f ⊆ List.range p.length := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    exact (hf x hx).1
  simpa using count_subset nd sub
#print axioms paint_bound
end K3.TenGraph
namespace K3.TenGraph
variable {i j : Col} {a b : Nat} {xs : List Nat}

def mask (i : Col) (a : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => on x i a + 2*mask i a xs

theorem one (x : Nat) (i : Col) (a : Nat) : on x i a=0 ∨ on x i a=1 := by
  unfold on; split <;> simp

theorem bin_and (a b m n : Nat) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    ((a+2*m) &&& (b+2*n)) = a*b + 2*(m &&& n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have p : a*b ≤ 1 := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
  cases i with
  | zero =>
    rw [Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,
      show (a+2*m)%2=a by omega, show (b+2*n)%2=b by omega,
      show (a*b + 2*(m &&& n))%2=a*b by omega]
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
      show (a+2*m)/2=m by omega, show (b+2*n)/2=n by omega,
      show (a*b + 2*(m &&& n))/2=(m &&& n) by omega,Nat.testBit_and]

theorem mask_lt (i : Col) (a : Nat) (xs : List Nat) : mask i a xs < 2^xs.length := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [List.length_cons,Nat.pow_succ,mask]
    have h := one x i a
    omega

theorem mask_pop (i : Col) (a : Nat) (xs : List Nat) :
    pop xs.length (mask i a xs)=group xs i a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := one x i a
    rw [List.length_cons,mask,pop,show (on x i a+2*mask i a xs)%2=on x i a by omega,
        show (on x i a+2*mask i a xs)/2=mask i a xs by omega,ih]
    simp [group,total]

theorem mask_zero (i j : Col) (a b : Nat) (xs : List Nat) :
    ((mask i a xs) &&& (mask j b xs))=0 ↔ overlap xs i j a b=0 := by
  induction xs with
  | nil => simp [mask,overlap,total]
  | cons x xs ih =>
    have o : overlap (x::xs) i j a b = on x i a*on x j b + overlap xs i j a b := by
      simp [overlap,total]
    rw [mask,mask,bin_and _ _ _ _ (one x i a) (one x j b),o]
    omega

theorem cross_pos (i j : Col) (a b : Nat) (xs : List Nat) :
    cross (mask i a xs) (mask j b xs)=true ↔ 0 < overlap xs i j a b := by
  simp only [cross,bne_iff_ne,ne_eq,mask_zero]
  omega

theorem cross_disjoint (i : Col) (a b : Nat) (h : a≠b) (xs : List Nat) :
    cross (mask i a xs) (mask i b xs)=false := by
  have no : overlap xs i i a b=0 := by
    unfold overlap
    rw [total_eq xs _ (fun _ => 0) (by
      intro x _
      by_cases w : digit x i = a
      · simp [on,w,h]
      · simp [on,w]), total_const, Nat.mul_zero]
  simp [cross,(mask_zero i i a b xs).mpr no]

theorem mask_append (i : Col) (a : Nat) (xs ys : List Nat) :
    mask i a (xs++ys) = mask i a xs + 2^xs.length * mask i a ys := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [List.cons_append,mask,mask,ih,List.length_cons,Nat.pow_succ,Nat.mul_add,
      Nat.mul_comm (2^xs.length) 2,Nat.mul_assoc 2 (2^xs.length),Nat.add_assoc]

theorem all_one (h : ∀ x ∈ xs, digit x i = a) : mask i a xs=2^xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have pos : 0 < (2:Nat)^xs.length := Nat.pow_pos (by decide)
    have t := ih (by intros y hy; exact h y (by simp [hy]))
    rw [mask,t,List.length_cons,Nat.pow_succ,on,if_pos (h x (by simp))]
    omega
theorem all_zero (h : ∀ x ∈ xs, digit x i ≠ a) : mask i a xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (by intros y hy; exact h y (by simp [hy]))
    rw [mask,t,on,if_neg (h x (by simp))]

#print axioms mask_zero
end K3.TenGraph
