import Weighted
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Charges
abbrev T := Fin 3
abbrev Row (n : Nat) := Fin n
def inds (n : Nat) := List.finRange n
def same (a b : T) : Nat := if a=b then 1 else 0
def count {n : Nat} (f : Row n → T) (a : T) := total (inds n) (fun i => same (f i) a)
def ordered {n : Nat} (i j : Row n) : Nat := if i.val < j.val then 1 else 0
def edge {n : Nat} (f : Row n → T) (i j : Row n) := ordered i j * same (f i) (f j)
def pairs {n : Nat} (f : Row n → T) := total (inds n) (fun i => total (inds n) (edge f i))
theorem length_inds (n : Nat) : (inds n).length = n := by simp [inds]
theorem count_all {n : Nat} (f : Row n → T) :
    count f 0 + count f 1 + count f 2 = n := by
  have eq : ∀ x : T, same x 0 + same x 1 + same x 2=1 := by decide +kernel
  unfold count
  rw [←total_add,←total_add,total_eq _ _ (fun _ => 1) (fun i _ => eq (f i)),
     total_const,length_inds,Nat.mul_one]
theorem square_eq {n : Nat} (f : Row n → T) :
    total (inds n) (fun i => total (inds n) (fun j => same (f i) (f j))) =
      count f 0 * count f 0 + count f 1 * count f 1 + count f 2 * count f 2 := by
  have partition : ∀ x y : T, same x y =
      same x 0 * same y 0 + same x 1 * same y 1 + same x 2 * same y 2 := by decide +kernel
  have single (i : Row n) : total (inds n) (fun j => same (f i) (f j)) =
      same (f i) 0 * count f 0 + same (f i) 1 * count f 1 + same (f i) 2 * count f 2 := by
    rw [total_eq _ _ _ (fun j _ => partition (f i) (f j))]
    simp only [total_add,total_lmul,count]
  rw [total_eq _ _ _ (fun i _ => single i)]
  simp only [total_add,total_mul,count]
theorem twice_pairs {n : Nat} (f : Row n → T)
    (diag : ∀ i : Row n, total (inds n) (fun j => if i=j then 1 else 0) = 1) :
    2*pairs f + n = count f 0 * count f 0 + count f 1 * count f 1 + count f 2 * count f 2 := by
  have bit (i j : Row n) : same (f i) (f j) =
      edge f i j + edge f j i + (if i=j then 1 else 0) := by
    by_cases e : i=j
    · subst j;simp [edge,ordered,same]
    by_cases less : i.val < j.val
    · simp [edge,ordered,less,show ¬j.val<i.val by omega,e]
    · have neq : i.val≠j.val := fun h => e (Fin.ext h)
      have z : j.val<i.val := by omega
      simp [edge,ordered,less,z,e,same,eq_comm]
  have row (i : Row n) : total (inds n) (fun j => same (f i) (f j)) =
      total (inds n) (edge f i) + total (inds n) (fun j => edge f j i) + 1 := by
    rw [total_eq _ _ _ (fun j _ => bit i j),total_add,total_add,diag]
  rw [←square_eq,total_eq _ _ _ (fun i _ => row i),total_add,total_add,total_const,length_inds,
    total_swap _ _ (fun i j => edge f j i)]
  rw [Nat.two_mul,Nat.mul_one]
  rfl

def b (m : Nat) {n : Nat} (i : Row n) := if m.testBit i.val then 1 else 0
def pop (n m : Nat) := total (inds n) (b m)
def masks (n k : Nat) := (List.range (2^n)).filter (fun m => pop n m == k)
def tax {n : Nat} (f : Row n → T) (anchor m : Nat) :=
   total (inds n) (fun i => total (inds n) (fun j => edge f i j * (b m i * b m j))) +
   anchor * total (inds n) (fun i => same (f i) 0 * b m i)
def Regular (n k r d : Nat) : Prop :=
  (∀ i : Row n, total (masks n k) (fun m => b m i) = r) ∧
  (∀ i j : Row n, i≠j → total (masks n k) (fun m => b m i * b m j) = d)
theorem average {n k r d : Nat} (f : Row n → T) (a : Nat) (reg : Regular n k r d) :
    total (masks n k) (tax f a) = pairs f * d + a * (count f 0 * r) := by
  have pair (i j : Row n) :
      total (masks n k) (fun m => edge f i j * (b m i * b m j)) = edge f i j * d := by
    rw [total_lmul]
    by_cases e : i=j
    · subst j;simp [edge,ordered]
    · rw [reg.2 i j e]
  have one (i : Row n) :
      total (masks n k) (fun m => same (f i) 0 * b m i) = same (f i) 0 * r := by
    rw [total_lmul,reg.1]
  have row (i : Row n) :
      total (masks n k) (fun m => total (inds n) (fun j => edge f i j * (b m i * b m j))) =
      total (inds n) (edge f i) * d := by
    rw [total_swap,total_eq _ _ _ (fun j _ => pair i j),total_mul]
  unfold tax
  rw [total_add,total_lmul,total_swap,total_swap (masks n k) (inds n)
    (fun m i => same (f i) 0 * b m i)]
  rw [total_eq _ _ _ (fun i _ => row i),total_mul,total_eq (inds n) _ _ (fun i _ => one i),total_mul]
  rfl


def Enough15 (x u : Nat) := 7 ≤ 2*x+u
def Enough16 (x u : Nat) := 6 ≤ 2*x+u
theorem small_sq (x : Nat) (hx : x ≤ 6) :
  (x=0 ∧ x*x=0) ∨ (x=1 ∧ x*x=1) ∨ (x=2 ∧ x*x=4) ∨
  (x=3 ∧ x*x=9) ∨ (x=4 ∧ x*x=16) ∨ (x=5 ∧ x*x=25) ∨ (x=6 ∧ x*x=36) := by
  rcases (show x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 by omega)
    with h|h|h|h|h|h|h <;> rw [h] <;> decide
theorem cap15 {x y z u v w : Nat} (high : x+y+z=8) (low : u+v+w=6)
    (a : Enough15 x u) (b : Enough15 y v) (c : Enough15 z w) :
    x*x+y*y+z*z ≤ 26 := by
  unfold Enough15 at a b c
  have p := small_sq x (by omega)
  have q := small_sq y (by omega)
  have t := small_sq z (by omega)
  omega
theorem cap16 {x y z u v w : Nat} (high : x+y+z=6) (low : u+v+w=7)
    (a : 3≤x+u) (b : Enough16 y v) (c : Enough16 z w) :
    5*x+x*x+y*y+z*z ≤ 33 := by
  unfold Enough16 at b c
  have p := small_sq x (by omega)
  have q := small_sq y (by omega)
  have t := small_sq z (by omega)
  omega
def pattern {n : Nat} (f : Row 7 → Row n → T) (a m : Nat) :=
   total (inds 7) (fun k => tax (f k) a m)
theorem cheap {n k p q a : Nat} (f : Row 7 → Row n → T)
    (bound : ∀ c, total (masks n k) (tax (f c) a) ≤ p)
    (strict : 7 * p < (masks n k).length * (q+1)) :
    ∃ m, pop n m=k ∧ pattern f a m ≤ q := by
  apply Classical.byContradiction
  intro bad
  have gt (m : Nat) (hm : m ∈ masks n k) : q+1 ≤ pattern f a m := by
    have h : pop n m=k := by simpa using (List.mem_filter.mp hm).2
    have ne : ¬pattern f a m ≤ q := fun z => bad ⟨m,h,z⟩
    omega
  have floor := total_le _ (fun _ => q+1) _ gt
  rw [total_const] at floor
  have ceil := total_le (inds 7) (fun c => total (masks n k) (tax (f c) a))
     (fun _ => p) (fun c _ => bound c)
  rw [total_const,length_inds,total_swap] at ceil
  exact Nat.not_lt_of_ge (Nat.le_trans floor ceil) strict


theorem reg8 : Regular 8 4 35 15 := by unfold Regular;decide +kernel
theorem reg6 : Regular 6 3 10 4 := by unfold Regular;decide +kernel
def quota15 (f : Row 8 → T) :=
    ∃ u v w, u+v+w=6 ∧ Enough15 (count f 0) u ∧ Enough15 (count f 1) v ∧ Enough15 (count f 2) w
def quota16 (f : Row 6 → T) :=
    ∃ u v w, u+v+w=7 ∧ 3≤count f 0+u ∧ Enough16 (count f 1) v ∧ Enough16 (count f 2) w
theorem early15 (f : Row 7 → Row 8 → T) (quota : ∀ c, quota15 (f c)) :
    ∃ m, pop 8 m=4 ∧ pattern f 0 m ≤ 13 := by
  have diag : ∀ i : Row 8, total (inds 8) (fun j => if i=j then 1 else 0) = 1 := by decide +kernel
  apply cheap (p:=135) f
  · intro c
    obtain ⟨u,v,w,low,x,y,z⟩ := quota c
    have b := cap15 (count_all (f c)) low x y z
    have eq := twice_pairs (f c) diag
    rw [average (f c) 0 reg8]
    omega
  · decide +kernel
theorem early16 (f : Row 7 → Row 6 → T) (quota : ∀ c, quota16 (f c)) :
    ∃ m, pop 6 m=3 ∧ pattern f 1 m ≤ 18 := by
  have diag : ∀ i : Row 6, total (inds 6) (fun j => if i=j then 1 else 0) = 1 := by decide +kernel
  apply cheap (p:=54) f
  · intro c
    obtain ⟨u,v,w,low,x,y,z⟩ := quota c
    have b := cap16 (count_all (f c)) low x y z
    have eq := twice_pairs (f c) diag
    rw [average (f c) 1 reg6]
    omega
  · decide +kernel
#check early15
#check early16
#print axioms early15
#print axioms early16
end K3.Charges
