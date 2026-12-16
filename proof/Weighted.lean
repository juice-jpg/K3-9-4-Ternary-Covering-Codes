import Hamming
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum
variable {α β : Type}

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem total_const (xs : List α) (a : Nat) : total xs (fun _ => a) = xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [total_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_mul (xs : List α) (f : α → Nat) (a : Nat) :
    total xs (fun x => f x*a) = total xs f * a := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih,Nat.add_mul]

theorem total_lmul (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => a*f x) = a * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih,Nat.mul_add]

theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih =>
    simp only [total_cons, ih]
    rw [total_add]

theorem total_le (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem total_eq (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_le _ _ _ fun x hx => Nat.le_of_eq (h x hx))
    (total_le _ _ _ fun x hx => Nat.le_of_eq (h x hx).symm)

theorem term_le_total {x : α} {xs : List α} (hx : x ∈ xs) (f : α → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl|k
    · omega
    · have := ih k
      omega

/- Type-independent integer inspection rule. A demand can be a point, a
   column quota, or any further linear inequality. All weights are natural. -/
theorem weighted_lower (F : List α) (C : List β) (w demand : α → Nat) (gain : β → α → Nat)
    (h : ∀ x ∈ F, demand x ≤ total C (fun c => gain c x)) :
    total F (fun x => w x*demand x) ≤
    total C (fun c => total F (fun x => w x*gain c x)) := by
  rw [total_swap C F (fun c x => w x*gain c x)]
  apply total_le
  intro x hx
  rw [total_lmul]
  exact Nat.mul_le_mul_left _ (h x hx)

theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem two_pool_cap (A B : List β) (value : β → Nat) (u v : Nat)
    (hu : ∀ c ∈ A, value c ≤ u) (hv : ∀ c ∈ B, value c ≤ v) :
    total (A++B) value ≤ A.length * u + B.length * v := by
  have x := total_le A value (fun _ => u) hu
  have y := total_le B value (fun _ => v) hv
  rw [total_const] at x y
  rw [total_append]
  exact Nat.add_le_add x y

theorem weighted_leaf (F : List α) (A B : List β) (w demand : α → Nat)
    (gain : β → α → Nat) (u v : Nat)
    (hu : ∀ c ∈ A, total F (fun x => w x*gain c x) ≤ u)
    (hv : ∀ c ∈ B, total F (fun x => w x*gain c x) ≤ v)
    (cut : A.length*u + B.length*v < total F (fun x => w x*demand x)) :
    ¬(∀ x ∈ F, demand x ≤ total (A++B) (fun c => gain c x)) := by
  intro h
  exact Nat.not_lt_of_ge (Nat.le_trans (weighted_lower _ _ w _ _ h)
    (two_pool_cap _ _ _ _ _ hu hv)) cut

#print axioms weighted_leaf
end K3
