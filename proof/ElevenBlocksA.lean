import ElevenWord
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldEleven
set_option maxHeartbeats 8000000

theorem noBleed (xs : List Nat) (g : Nat → Nat) (n : Nat) (pos : 0<n)
    (size : xs.length ≤ 729) (tiny : ∀ t ∈ xs, g t % n * 729 < n) :
    total xs g / n = total xs (fun t => g t/n) := by
  let rem := fun t => g t % n
  have small : total xs rem < n := by
    apply Nat.lt_of_mul_lt_mul_right (a:=729)
    rw [←total_mul]
    have u : total xs (fun x => rem x * 729) ≤ total xs (fun _ => n-1) :=
      total_le _ _ _ (fun t m => Nat.le_sub_one_of_lt (tiny t m))
    rw [total_const] at u
    have v := Nat.mul_le_mul_right (n-1) size
    omega
  have eq : total xs g = total xs rem+n*total xs (fun t => g t/n) := by
    rw [←total_lmul,←total_add]
    apply total_eq
    intro t _
    rw [Nat.add_comm]
    exact (Nat.div_add_mod _ _).symm
  rw [eq,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add]

theorem modTotal (xs : List Nat) (g : Nat → Nat) (n : Nat) :
    total xs g % n = total xs (fun t => g t % n) % n := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [total_cons,total_cons,Nat.add_mod,ih,
      Nat.add_mod (g t%n) (total ts (fun t => g t % n)),Nat.mod_mod]

theorem bound (n a b : Nat) : dist n a b ≤ n := by
  induction n generalizing a b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [dist]
    have u := ih (a%3^n) (b%3^n)
    split <;> omega

theorem one (i j k t z : Nat) (a : i≤6) (b : j≤6) (c : k≤6) (d : t≤6) (e : z≤6) :
    let y := kernel * monom (code i j k t)
    y % scale z *729 < scale z ∧
    partWord y z = if t=z then weight i j k else 0 := by
  have step := List.all_eq_true.mp clean t (List.mem_range.mpr (by omega))
  unfold each at step
  have f := List.all_eq_true.mp step i (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp f j (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp g k (List.mem_range.mpr (by omega))
  have out := List.all_eq_true.mp h z (List.mem_range.mpr (by omega))
  simpa only [tested,Bool.and_eq_true,decide_eq_true_eq] using out

def fee (a b c t : Nat) := weight (dist 6 a t) (dist 6 b t) (dist 6 c t)
def due (a b c : Nat) := total (List.range 729) (fee a b c)
def benefit (a b c y r : Nat) :=
  total (List.range 729) fun t => if dist 6 y t ≤ r then fee a b c t else 0
def contrib (a b c d t z : Nat) :=
  if dist 6 d t=z then fee a b c t else 0

theorem maxFee (i j k : Nat) : weight i j k ≤ 12 := by
  dsimp only [weight]
  repeat' first | omega | split

theorem atDegree (a b c d z : Nat) (hz : z ≤ 6) :
    partWord (kernel * entries 6 a b c d) z =
        total (List.range 729) (fun t => contrib a b c d t z) := by
  let f := fun t => kernel * monom (code (dist 6 a t) (dist 6 b t) (dist 6 c t) (dist 6 d t))
  have cleaned (t : Nat) : f t % scale z *729 < scale z ∧
       (f t / scale z) % radix = contrib a b c d t z := by
    have g := one _ _ _ _ _ (bound 6 a t) (bound 6 b t) (bound 6 c t) (bound 6 d t) hz
    simpa only [partWord,Nat.shiftRight_eq_div_pow,scale,contrib,f,fee] using g
  have sz : (List.range 729).length ≤ 729 := by simp
  have no := noBleed (List.range 729) f (scale z) (Nat.pow_pos (by decide)) sz
    (fun t _ => (cleaned t).1)
  have start : kernel * entries 6 a b c d = total (List.range 729) f := (total_lmul _ _ _).symm
  have change : total (List.range 729) (fun t => f t / scale z % radix) =
      total (List.range 729) (fun t => contrib a b c d t z) :=
    total_eq _ _ _ fun t _ => (cleaned t).2
  have lim : total (List.range 729) (fun t => contrib a b c d t z) < radix := by
    have x : total (List.range 729) (fun t => contrib a b c d t z) ≤ total (List.range 729) (fun _ => 12) := by
      apply total_le
      intro t _
      dsimp only [contrib,fee]
      split
      · exact maxFee _ _ _
      · decide
    rw [total_const,List.length_range] at x
    unfold radix;omega
  rw [start,partWord,Nat.shiftRight_eq_div_pow]
  change total (List.range 729) f / scale z % radix = _
  rw [no,modTotal,change,Nat.mod_eq_of_lt lim]
#print axioms atDegree
end K3.OldEleven


namespace K3.OldEleven
theorem valueCost (a b c d : Nat) :
    allValue (kernel * entries 6 a b c d) = due a b c ∧
    mediumValue (kernel * entries 6 a b c d) = benefit a b c d 2 ∧
    lightValue (kernel * entries 6 a b c d) = benefit a b c d 1 := by
  simp only [allValue,mediumValue,lightValue,atDegree a b c d 0 (by decide),
    atDegree a b c d 1 (by decide),atDegree a b c d 2 (by decide),atDegree a b c d 3 (by decide),
    atDegree a b c d 4 (by decide),atDegree a b c d 5 (by decide),atDegree a b c d 6 (by decide),
    ←total_add,due,benefit]
  refine ⟨total_eq _ _ _ ?_,total_eq _ _ _ ?_, total_eq _ _ _ ?_⟩
  all_goals
    intro t _
    have x := bound 6 d t
    have e : dist 6 d t=0 ∨ dist 6 d t=1 ∨ dist 6 d t=2 ∨ dist 6 d t=3 ∨
        dist 6 d t=4 ∨ dist 6 d t=5 ∨ dist 6 d t=6 := by omega
    rcases e with v|v|v|v|v|v|v <;> simp [contrib,v]
#print axioms valueCost
end K3.OldEleven


namespace K3.OldEleven
theorem peel {n q x p : Nat} {xs : List Nat}
    (here : go q n (x::xs) (p*x) = true) (tail : go q (n+1) xs p =true) :
    go q (n+1) (x::xs) p =true := by
  rw [go] at tail ⊢
  apply List.all_eq_true.mpr
  intro i hi
  cases i with
  | zero => simpa only [List.drop_zero,List.getD_cons_zero] using here
  | succ j =>
    have m := List.mem_range.mpr (show j<xs.length by simpa using List.mem_range.mp hi)
    simpa only [List.drop_succ_cons,List.getD_cons_succ] using List.all_eq_true.mp tail j m
end K3.OldEleven

namespace K3.OldEleven
set_option maxHeartbeats 20000000
theorem pre1 : go 1 6 (pool 1) 1=true := by decide +kernel
theorem pre2 : go 2 6 (pool 2) 1=true := by decide +kernel
theorem part0 : go 3 3 ((pool 3).drop 0) (((1 * factor 0 0 0 0) * factor 0 0 0 0) * factor 0 0 0 0) = true := by decide +kernel
theorem part1 : go 3 3 ((pool 3).drop 1) (((1 * factor 0 0 0 0) * factor 0 0 0 0) * factor 0 0 0 1) = true := by decide +kernel
theorem part2 : go 3 3 ((pool 3).drop 2) (((1 * factor 0 0 0 0) * factor 0 0 0 0) * factor 0 1 1 0) = true := by decide +kernel
theorem part3 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 0) * factor 0 0 0 0) = true := by decide +kernel
theorem part4 : go 3 4 ((pool 3).drop 2) ((1 * factor 0 0 0 0) * factor 0 0 0 0) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=((1 * factor 0 0 0 0) * factor 0 0 0 0)) part2 part3
theorem part5 : go 3 4 ((pool 3).drop 1) ((1 * factor 0 0 0 0) * factor 0 0 0 0) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 0 0 1) (xs:=(pool 3).drop 2) (p:=((1 * factor 0 0 0 0) * factor 0 0 0 0)) part1 part4
theorem part6 : go 3 4 ((pool 3).drop 0) ((1 * factor 0 0 0 0) * factor 0 0 0 0) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 0 0 0) (xs:=(pool 3).drop 1) (p:=((1 * factor 0 0 0 0) * factor 0 0 0 0)) part0 part5
theorem part7 : go 3 3 ((pool 3).drop 1) (((1 * factor 0 0 0 0) * factor 0 0 0 1) * factor 0 0 0 1) = true := by decide +kernel
theorem part8 : go 3 3 ((pool 3).drop 2) (((1 * factor 0 0 0 0) * factor 0 0 0 1) * factor 0 1 1 0) = true := by decide +kernel
theorem part9 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 0) * factor 0 0 0 1) = true := by decide +kernel
theorem part10 : go 3 4 ((pool 3).drop 2) ((1 * factor 0 0 0 0) * factor 0 0 0 1) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=((1 * factor 0 0 0 0) * factor 0 0 0 1)) part8 part9
theorem part11 : go 3 4 ((pool 3).drop 1) ((1 * factor 0 0 0 0) * factor 0 0 0 1) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 0 0 1) (xs:=(pool 3).drop 2) (p:=((1 * factor 0 0 0 0) * factor 0 0 0 1)) part7 part10
theorem part12 : go 3 3 ((pool 3).drop 2) (((1 * factor 0 0 0 0) * factor 0 1 1 0) * factor 0 1 1 0) = true := by decide +kernel
theorem part13 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 0) * factor 0 1 1 0) = true := by decide +kernel
theorem part14 : go 3 4 ((pool 3).drop 2) ((1 * factor 0 0 0 0) * factor 0 1 1 0) = true :=
  peel (n:=3) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=((1 * factor 0 0 0 0) * factor 0 1 1 0)) part12 part13
theorem part15 : go 3 4 ((pool 3).drop 3) ((1 * factor 0 0 0 0) * factor 0 1 1 1) = true := by decide +kernel
theorem part16 : go 3 4 ((pool 3).drop 4) ((1 * factor 0 0 0 0) * factor 0 1 1 2) = true := by decide +kernel
theorem part17 : go 3 4 ((pool 3).drop 5) ((1 * factor 0 0 0 0) * factor 0 0 1 0) = true := by decide +kernel
theorem part18 : go 3 5 ((pool 3).drop 6) (1 * factor 0 0 0 0) = true := by decide +kernel
theorem part19 : go 3 5 ((pool 3).drop 5) (1 * factor 0 0 0 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 1 0) (xs:=(pool 3).drop 6) (p:=(1 * factor 0 0 0 0)) part17 part18
theorem part20 : go 3 5 ((pool 3).drop 4) (1 * factor 0 0 0 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 2) (xs:=(pool 3).drop 5) (p:=(1 * factor 0 0 0 0)) part16 part19
theorem part21 : go 3 5 ((pool 3).drop 3) (1 * factor 0 0 0 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 1) (xs:=(pool 3).drop 4) (p:=(1 * factor 0 0 0 0)) part15 part20
theorem part22 : go 3 5 ((pool 3).drop 2) (1 * factor 0 0 0 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 1 1 0) (xs:=(pool 3).drop 3) (p:=(1 * factor 0 0 0 0)) part14 part21
theorem part23 : go 3 5 ((pool 3).drop 1) (1 * factor 0 0 0 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 0 1) (xs:=(pool 3).drop 2) (p:=(1 * factor 0 0 0 0)) part11 part22
theorem part24 : go 3 5 ((pool 3).drop 0) (1 * factor 0 0 0 0) = true :=
  peel (n:=4) (q:=3) (x:=factor 0 0 0 0) (xs:=(pool 3).drop 1) (p:=(1 * factor 0 0 0 0)) part6 part23
#print axioms part24
end K3.OldEleven
