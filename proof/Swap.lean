import Groups
import Numerals
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

def byPlace (x i : Nat) := x / 3^i % 3
theorem places (n x : Nat) (hx : x < 3^n) :
    decode n x = (List.range n).reverse.map (byPlace x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have low : x % 3^n < 3^n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have high : x/3^n < 3 := Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    rw [decode,ih _ low,List.range_succ,List.reverse_append]
    rw [show [n].reverse = [n] from rfl,List.singleton_append,List.map_cons]
    rw [show byPlace x n = x/3^n from Nat.mod_eq_of_lt high]
    apply congrArg (List.cons _)
    · apply List.map_inj_left.mpr
      intro a ha
      have k : a < n := List.mem_range.mp (List.mem_reverse.mp ha)
      have d : 3^a * 3 ∣ 3^n := by rw [← Nat.pow_succ];exact Nat.pow_dvd_pow 3 k
      unfold byPlace
      rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x d, Nat.mod_mul_right_div_self]

def descending : List Col := cols.reverse
theorem allCols : ∀ i : Col, i ∈ descending := by decide +kernel
theorem decode9 (x : Nat) (hx : x < 3^9) : decode 9 x = descending.map (digit x) := by
  rw [places _ _ hx]
  rfl

def rename (f : Col → Col) (x : Nat) := encode (descending.map (fun i => digit x (f i)))
theorem renamed_valid (f : Col → Col) (x : Nat) :
    ternary (descending.map (fun i => digit x (f i))) := by
  intro a h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Nat.mod_lt _ (by decide)

theorem renamed_bound (f : Col → Col) (x : Nat) : rename f x < 3^9 := by
  have h := encode_bound _ (renamed_valid f x)
  rw [List.length_map] at h
  exact h

theorem digit_rename (f : Col → Col) (x : Nat) (i : Col) :
    digit (rename f x) i = digit x (f i) := by
  have g := decode_encode _ (renamed_valid f x)
  rw [List.length_map] at g
  change decode 9 (rename f x) = _ at g
  rw [decode9 _ (renamed_bound f x)] at g
  exact List.map_inj_left.mp g i (allCols i)

theorem mismatch_places (l : List Col) (u v : Col → Nat) :
    mismatch (l.map u) (l.map v) = total l (fun i => if u i=v i then 0 else 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,mismatch,ih,total_cons,Nat.add_comm]

theorem total_perm {α : Type} {l r : List α} (h : l.Perm r) (g : α → Nat) :
    total l g = total r g := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b s => simp only [total_cons];omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

def exch (i j k : Col) := if k=i then j else if k=j then i else k
theorem exchTwice : ∀ i j k : Col, exch i j (exch i j k)=k := by decide +kernel
theorem exchPerm : ∀ i j : Col, (descending.map (exch i j)).Perm descending := by
  decide +kernel

theorem swapped_back (i j : Col) (x : Nat) (hx : x < 3^9) :
    rename (exch i j) (rename (exch i j) x) = x := by
  have e (k : Col) : digit (rename (exch i j) x) (exch i j k) = digit x k := by
    rw [digit_rename,exchTwice]
  change encode (descending.map (fun k => digit (rename (exch i j) x) (exch i j k))) = x
  simp only [e]
  rw [← decode9 _ hx,encode_decode _ _ hx]

theorem swapped_dist (i j : Col) (x y : Nat) (hx : x<3^9) (hy : y<3^9) :
    dist 9 (rename (exch i j) x) (rename (exch i j) y) = dist 9 x y := by
  rw [dist_is_hamming,dist_is_hamming,decode9 _ (renamed_bound _ _),decode9 _ (renamed_bound _ _),
      decode9 _ hx,decode9 _ hy,mismatch_places,mismatch_places]
  simp only [digit_rename]
  have k := total_perm (exchPerm i j) (fun a => if digit x a=digit y a then 0 else 1)
  simpa only [total,List.map_map,Function.comp_def] using k

theorem cover_swap {cs : List Nat} {r : Nat} (hg : Good 9 cs) (hc : Covers 9 r cs)
    (i j : Col) : Covers 9 r (cs.map (rename (exch i j))) := by
  intro x hx
  obtain ⟨c,mem,h⟩ := hc _ (renamed_bound (exch i j) x)
  refine ⟨_,List.mem_map_of_mem mem,?_⟩
  have k := swapped_dist i j _ _ (hg c mem) (renamed_bound (exch i j) x)
  rw [swapped_back _ _ _ hx] at k
  rwa [k]

#print axioms cover_swap
end K3
