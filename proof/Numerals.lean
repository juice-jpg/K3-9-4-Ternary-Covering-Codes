import Hamming
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => (x / 3^n) :: decode n (x % 3^n)

def encode : List Nat → Nat
  | [] => 0
  | a::w => a * 3^w.length + encode w

def ternary (w : List Nat) : Prop := ∀ a ∈ w, a < 3

def mismatch : List Nat → List Nat → Nat
  | a::u, b::v => mismatch u v + if a=b then 0 else 1
  | _, _ => 0

theorem encode_bound (w : List Nat) (hw : ternary w) : encode w < 3^w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha : a ≤ 2 := Nat.le_of_lt_succ (hw a (by simp))
    have hx := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have bound := Nat.mul_le_mul_right (3^w.length) ha
    rw [encode, List.length_cons, Nat.pow_succ]
    omega

theorem decode_encode (w : List Nat) (hw : ternary w) : decode w.length (encode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hp : ternary w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hx := encode_bound w hp
    rw [encode, List.length_cons, decode, Nat.add_comm (a*3^w.length) (encode w),
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, ih hp]

theorem len_decode (n x : Nat) : (decode n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [decode, ih]

theorem decode_ternary (n x : Nat) (hx : x < 3^n) : ternary (decode n x) := by
  induction n generalizing x with
  | zero => simp [decode,ternary]
  | succ n ih =>
    intro a ha
    rw [decode] at ha
    rcases List.mem_cons.mp ha with rfl|hp
    · rw [Nat.pow_succ] at hx
      exact Nat.div_lt_of_lt_mul hx
    · exact ih _ (Nat.mod_lt x (Nat.pow_pos (by decide))) a hp

theorem encode_decode (n x : Nat) (hx : x < 3^n) : encode (decode n x) = x := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at hx; simp [decode,encode];omega
  | succ n ih =>
    rw [decode, encode, len_decode, ih _ (Nat.mod_lt x (Nat.pow_pos (by decide))),Nat.mul_comm]
    exact Nat.div_add_mod _ _

theorem dist_is_hamming (n c x : Nat) :
    dist n c x = mismatch (decode n c) (decode n x) := by
  induction n generalizing c x with
  | zero => rfl
  | succ n ih => rw [dist,decode,decode,mismatch,ih]

theorem hamming_on_words (u v : List Nat) (hu : ternary u) (hv : ternary v)
    (h : u.length = v.length) :
    dist u.length (encode u) (encode v) = mismatch u v := by
  rw [dist_is_hamming,decode_encode u hu,h, decode_encode v hv]

#print axioms hamming_on_words
#print axioms encode_decode
end K3
