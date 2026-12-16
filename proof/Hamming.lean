import Std

/-!
Ternary Hamming balls by proved bitsets. Codewords are base-three numerals,
including leading zeroes, in [0, 3^n). No native decision procedure is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace K3

def dist : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, c, x =>
      dist n (c % 3^n) (x % 3^n) + (if c / 3^n = x / 3^n then 0 else 1)

def Good (n : Nat) (cs : List Nat) : Prop := ∀ c ∈ cs, c < 3^n
def Hit (n r : Nat) (cs : List Nat) (x : Nat) : Prop := ∃ c ∈ cs, dist n c x ≤ r
def Covers (n r : Nat) (cs : List Nat) : Prop := ∀ x < 3^n, Hit n r cs x
def LeastRadius (n r : Nat) (cs : List Nat) : Prop :=
  Covers n r cs ∧ ∀ q < r, ¬ Covers n q cs
def LowerBound (n r bound : Nat) : Prop :=
  ∀ cs : List Nat, Good n cs → Covers n r cs → bound ≤ cs.length
def UpperBound (n r bound : Nat) : Prop :=
  ∃ cs : List Nat, Good n cs ∧ Covers n r cs ∧ cs.length ≤ bound

def join3 (m : Nat) (f : Nat → Nat) : Nat :=
  (f 0 % 2^m) ||| ((f 1 % 2^m) <<< m) ||| (f 2 <<< (m+m))

theorem test_join3 (m : Nat) (f : Nat → Nat) (x : Nat) (hx : x < m*3) :
    (join3 m f).testBit x = (f (x/m)).testBit (x%m) := by
  unfold join3
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : x < m
  · have h₂ : ¬ x ≥ m+m := by omega
    simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, h, show ¬x ≥ m by omega, h₂]
  by_cases k : x < m+m
  · have hd : x/m = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have sm : x-m < m := by omega
    have hm : x%m = x-m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt sm]
    simp [hd,hm,h,sm,show x ≥ m by omega,show ¬x ≥ m+m by omega]
  · have hd : x/m = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hm : x%m = x-(m+m) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
      omega
    simp [hd,hm,h,show ¬x-m < m by omega,show x ≥ m+m by omega]

def ball : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | n+1, r, c =>
    let a := c / 3^n
    let b := c % 3^n
    let y := ball n r b
    let z := match r with | 0 => 0 | q+1 => ball n q b
    join3 (3^n) (fun i => if a = i then y else z)

theorem test_ball (n r c x : Nat) (hx : x < 3^n) :
    (ball n r c).testBit x = true ↔ dist n c x ≤ r := by
  induction n generalizing r c x with
  | zero =>
    simp only [Nat.pow_zero] at hx
    have : x=0 := by omega
    simp [this,ball,dist]
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    have h : x%3^n < 3^n := Nat.mod_lt _ (by omega)
    rw [ball.eq_def, dist]
    dsimp only
    rw [test_join3 _ _ _ hx]
    by_cases ha : c / 3^n = x / 3^n
    · simp only [ha,if_true,Nat.add_zero]
      exact ih _ _ _ h
    · simp only [ha,if_false]
      cases r with
      | zero =>
        simp
      | succ q =>
        simp only [Nat.succ_le_succ_iff]
        exact ih _ _ _ h

def balls (n r : Nat) : List Nat → Nat
  | [] => 0
  | c::cs => ball n r c ||| balls n r cs

def marks : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| marks xs

theorem test_balls (n r : Nat) (cs : List Nat) (x : Nat) (hx : x < 3^n) :
    (balls n r cs).testBit x = true ↔ Hit n r cs x := by
  induction cs with
  | nil => simp [Hit,balls]
  | cons c cs ih =>
    rw [balls, Nat.testBit_or, Bool.or_eq_true, test_ball _ _ _ _ hx, ih]
    simp [Hit]

theorem test_marks (xs : List Nat) (x : Nat) :
    (marks xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [marks]
  | cons y ys ih =>
    rw [marks, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, ih]
    simp [eq_comm]

def full (n : Nat) : Nat := 2^(3^n)-1

theorem exact_misses {n r : Nat} {cs miss : List Nat}
    (all : balls n r cs ||| marks miss = full n)
    (apart : balls n r cs &&& marks miss = 0) :
    ∀ x < 3^n, (¬Hit n r cs x ↔ x ∈ miss) := by
  intro x hx
  have h : (full n).testBit x = true := by
    simp [full, Nat.testBit_two_pow_sub_one, hx]
  rw [← all, Nat.testBit_or, Bool.or_eq_true, test_balls _ _ _ _ hx, test_marks] at h
  have k : ¬ (balls n r cs &&& marks miss).testBit x = true := by simp [apart]
  rw [Nat.testBit_and, Bool.and_eq_true, test_balls _ _ _ _ hx, test_marks] at k
  exact ⟨fun v => h.resolve_left v, fun v h' => k ⟨h',v⟩⟩

theorem cover_of_full {n r : Nat} {cs : List Nat}
    (h : balls n r cs = full n) : Covers n r cs := by
  intro x hx
  rw [← test_balls _ _ _ _ hx, h]
  simp [full,Nat.testBit_two_pow_sub_one,hx]

theorem radius_of_witness {n r : Nat} {cs : List Nat} (h : Covers n (r+1) cs)
    (x : Nat) (hx : x < 3^n) (miss : ¬ Hit n r cs x) : LeastRadius n (r+1) cs := by
  refine ⟨h, ?_⟩
  intro q hq hc
  obtain ⟨c,mem,hc⟩ := hc x hx
  exact miss ⟨c,mem,by omega⟩

end K3
