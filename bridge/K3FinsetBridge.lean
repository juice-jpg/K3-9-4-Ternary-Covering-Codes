import Numerals
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-!
A transfer lemma for ternary covering codes. A code is enumerated only
once: the *domain* is converted by surjectivity of the numeral map,
and the *centres* by mapping the same function over the finset's list.
-/

set_option autoImplicit false

namespace K3.FinsetBridge

variable {n : ℕ}

def digits (w : Fin n → Fin 3) : List ℕ :=
  List.ofFn fun i => (w i).val

theorem digits_ternary (w : Fin n → Fin 3) : ternary (digits w) := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact (w i).isLt

theorem digits_length (w : Fin n → Fin 3) : (digits w).length = n :=
  List.length_ofFn

def numeral (w : Fin n → Fin 3) : ℕ := encode (digits w)

theorem numeral_lt (w : Fin n → Fin 3) : numeral w < 3 ^ n := by
  simpa only [digits_length] using encode_bound _ (digits_ternary w)

theorem realize (l : List ℕ) (hl : ternary l) (hlen : l.length = n) :
    ∃ w : Fin n → Fin 3, digits w = l := by
  subst n
  refine ⟨fun i => ⟨l.get i, hl _ (l.get_mem i)⟩, ?_⟩
  exact List.ofFn_get l

theorem onto (x : ℕ) (hx : x < 3 ^ n) : ∃ w : Fin n → Fin 3, numeral w = x := by
  obtain ⟨w, hw⟩ := realize _ (decode_ternary n x hx) (len_decode n x)
  exact ⟨w, by rw [numeral, hw, encode_decode n x hx]⟩

theorem mismatch_eq (u v : Fin n → Fin 3) :
    mismatch (digits u) (digits v) = hammingDist u v := by
  induction n with
  | zero => simp [digits, mismatch, hammingDist]
  | succ n ih =>
    have h := ih (fun i => u i.succ) (fun i => v i.succ)
    unfold digits at h ⊢
    rw [List.ofFn_succ, List.ofFn_succ, mismatch, h]
    simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ]
    by_cases e : u 0 = v 0
    · simp [e]
    · have ne : (u 0).val ≠ (v 0).val := fun eq => e (Fin.ext eq)
      simp [e, ne, Nat.add_comm]

theorem dist_eq (u v : Fin n → Fin 3) :
    K3.dist n (numeral u) (numeral v) = hammingDist u v := by
  have h := hamming_on_words _ _ (digits_ternary u) (digits_ternary v)
    ((digits_length u).trans (digits_length v).symm)
  rw [digits_length, mismatch_eq] at h
  exact h

theorem transfer {r k : ℕ} (lower : K3.LowerBound n r k) :
    ∀ C : Finset (Fin n → Fin 3),
      (∀ x : Fin n → Fin 3, ∃ c ∈ C, hammingDist x c ≤ r) → k ≤ C.card := by
  intro C covers
  have good : Good n (C.toList.map numeral) := by
    intro c hc
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hc
    exact numeral_lt w
  have all : Covers n r (C.toList.map numeral) := by
    intro x hx
    obtain ⟨w, rfl⟩ := onto x hx
    obtain ⟨c, hc, hd⟩ := covers w
    refine ⟨numeral c, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩, ?_⟩
    rw [dist_eq, hammingDist_comm]
    exact hd
  simpa only [List.length_map, Finset.length_toList] using lower _ good all

#print axioms transfer

end K3.FinsetBridge
