import Weighted
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

abbrev Col := Fin 9
def cols : List Col := List.finRange 9
def digit (c : Nat) (i : Col) := (c/3^i.val)%3
def on (c : Nat) (i : Col) (a : Nat) : Nat := if digit c i = a then 1 else 0
def group (cs : List Nat) (i : Col) (a : Nat) := total cs (fun c => on c i a)
def overlap (cs : List Nat) (i j : Col) (a b : Nat) :=
  total cs (fun c => on c i a * on c j b)
def degree (s : Col → Nat) (c : Nat) := total cols (fun i => on c i (s i))
def Four (cs : List Nat) (s : Col → Nat) : Prop :=
  ∀ i, s i < 3 ∧ group cs i (s i) = 4
def Linked (cs : List Nat) (s : Col → Nat) : Prop :=
  ∀ i j, i ≠ j → 2 ≤ overlap cs i j (s i) (s j)
def MinGroup (cs : List Nat) (m : Nat) : Prop :=
  ∀ (i : Col) (a : Nat), a<3 → m ≤ group cs i a

theorem sum_groups (cs : List Nat) (i : Col) :
    group cs i 0 + group cs i 1 + group cs i 2 = cs.length := by
  have h (c : Nat) : on c i 0 + on c i 1 + on c i 2 = 1 := by
    have k : digit c i < 3 := Nat.mod_lt _ (by decide)
    rcases (show digit c i=0 ∨ digit c i=1 ∨ digit c i=2 by omega) with e|e|e <;> simp [on,e]
  unfold group
  rw [← total_add, ← total_add, total_eq _ _ (fun _ => 1) (fun c _ => h c), total_const, Nat.mul_one]

theorem choose_four {cs : List Nat} (hk : cs.length=14)
    (hm : MinGroup cs 4) : ∃ s : Col → Nat, Four cs s := by
  have each (i : Col) : ∃ a : Nat, a<3 ∧ group cs i a = 4 := by
    have s := sum_groups cs i
    have p := hm i 0 (by decide)
    have q := hm i 1 (by decide)
    have r := hm i 2 (by decide)
    rcases (show group cs i 0=4 ∨ group cs i 1=4 ∨ group cs i 2=4 by omega) with h|h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  exact ⟨fun i => Classical.choose (each i),fun i => Classical.choose_spec (each i)⟩

theorem sum_degrees {cs : List Nat} {s : Col → Nat} (hf : Four cs s) :
    total cs (degree s) = 36 := by
  unfold degree
  rw [total_swap cs cols (fun c i => on c i (s i))]
  change total cols (fun i => group cs i (s i)) = 36
  rw [total_eq _ _ (fun _ => 4) (fun i _ => (hf i).2),total_const]
  rfl

theorem overlap_self (cs : List Nat) (i : Col) (a : Nat) :
    overlap cs i i a a = group cs i a := by
  unfold overlap group
  apply total_eq
  intro c _
  unfold on
  split <;> decide

theorem sum_squares (cs : List Nat) (s : Col → Nat) :
    total cs (fun c => degree s c * degree s c) =
    total cols (fun i => total cols (fun j => overlap cs i j (s i) (s j))) := by
  have rows (c : Nat) :
      degree s c * degree s c =
      total cols (fun i => total cols (fun j => on c i (s i) * on c j (s j))) := by
    simp only [degree,total_lmul,total_mul]
  rw [total_eq _ _ _ (fun c _ => rows c)]
  rw [total_swap cs cols (fun c i => total cols (fun j => on c i (s i) * on c j (s j)))]
  apply total_eq
  intro i _
  exact total_swap cs cols (fun c j => on c i (s i) * on c j (s j))

theorem squares_min {cs : List Nat} {s : Col → Nat} (hf : Four cs s) (hl : Linked cs s) :
    180 ≤ total cs (fun c => degree s c * degree s c) := by
  have base : ∀ i : Col, total cols (fun j => if i=j then 4 else 2) = 20 := by decide +kernel
  rw [sum_squares]
  change total cols (fun _ => 20) ≤ _
  apply total_le
  intro i _
  rw [← base i]
  apply total_le
  intro j _
  split
  · next e =>
    subst j
    rw [overlap_self,(hf i).2]
    exact Nat.le_refl _
  · next e => exact hl _ _ e

theorem squares_max (cs : List Nat) (f : Nat → Nat) (small : ∀ c ∈ cs, f c ≤ 5) :
    total cs (fun c => f c * f c) ≤ 5 * total cs f ∧
    (total cs (fun c => f c * f c) = 5 * total cs f → total cs f % 5 = 0) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨b,e⟩ := ih (fun y hy => small y (List.mem_cons_of_mem _ hy))
    have k := small c (by simp)
    have single : f c * f c ≤ 5 * f c ∧ (f c * f c = 5 * f c → f c % 5 = 0) := by
      rcases (show f c=0 ∨ f c=1 ∨ f c=2 ∨ f c=3 ∨ f c=4 ∨ f c=5 by omega) with h|h|h|h|h|h <;>
        rw [h] <;> decide
    simp only [total_cons]
    omega

theorem high_row {cs : List Nat} {s : Col → Nat} (hf : Four cs s) (hl : Linked cs s) :
    ∃ c ∈ cs, 6 ≤ degree s c ∧ degree s c ≤ 9 := by
  have cap (c : Nat) : degree s c ≤ 9 := by
    have upper : degree s c ≤ total cols (fun _ => 1) := by
      apply total_le
      intro i _
      unfold on
      split <;> decide
    exact upper
  apply Classical.byContradiction
  intro no
  have small (c : Nat) (h : c ∈ cs) : degree s c ≤ 5 := by
    have bad : ¬ 6 ≤ degree s c := fun k => no ⟨c,h,k,cap c⟩
    omega
  have a := sum_degrees hf
  have b := squares_min hf hl
  have h := squares_max _ _ small
  omega

#print axioms high_row
#print axioms choose_four
end K3
