import Hamming
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

/- Per-centre capacity t means distance strictly less than t.  Thus 0 is
   an exhausted ball and 5 is a radius-four ball. -/
abbrev Mixed := List (Nat × Nat)

def mixedCover (n : Nat) (bs : Mixed) : Prop :=
  ∀ x < 3^n, ∃ b ∈ bs, dist n b.1 x < b.2

def capVol : Nat → Nat → Nat
  | 0, t => if 0 < t then 1 else 0
  | n+1,t => capVol n t + 2 * capVol n (t-1)

def mass (n : Nat) (bs : Mixed) := (bs.map fun p => capVol n p.2).sum

def trim (n a : Nat) (bs : Mixed) : Mixed :=
  bs.map fun p => (p.1 % 3^n, if p.1 / 3^n = a then p.2 else p.2 - 1)

def Proper (n : Nat) (bs : Mixed) : Prop := ∀ b ∈ bs, b.1 < 3^n
def Caps (lo hi : Nat) (bs : Mixed) : Prop := ∀ b ∈ bs, lo ≤ b.2 ∧ b.2 ≤ hi

theorem proper_trim (n a : Nat) (bs : Mixed) : Proper n (trim n a bs) := by
  intro p hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem caps_trim {l h : Nat} {bs : Mixed} (hr : Caps l h bs) (n a : Nat) :
    Caps (l-1) h (trim n a bs) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := hr q hq
  dsimp only
  split <;> omega

theorem cover_trim {n : Nat} {bs : Mixed} (hc : mixedCover (n+1) bs)
    (a : Nat) (ha : a < 3) : mixedCover n (trim n a bs) := by
  intro x hx
  have lim : a * 3^n + x < 3^(n+1) := by
    rw [Nat.pow_succ]
    have bound := Nat.mul_le_mul_right (3^n) (show a ≤ 2 by omega)
    omega
  obtain ⟨b,hb,k⟩ := hc _ lim
  rw [dist, Nat.add_comm (a*3^n) x, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hx, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at k
  refine ⟨_, List.mem_map_of_mem hb, ?_⟩
  dsimp only
  split <;> split at k <;> omega

theorem mass_parts {n : Nat} {bs : Mixed} (h : Proper (n+1) bs) :
    mass (n+1) bs = mass n (trim n 0 bs) + mass n (trim n 1 bs) + mass n (trim n 2 bs) := by
  induction bs with
  | nil => simp [mass,trim]
  | cons b bs ih =>
    have hx := h b (by simp)
    rw [Nat.pow_succ] at hx
    have k : b.1 / 3^n < 3 := Nat.div_lt_of_lt_mul hx
    have ir := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [mass,trim,List.map_cons,List.sum_cons, capVol] at ir ⊢
    have dd : ∀ v : Nat, v < 3 → v=0 ∨ v=1 ∨ v=2 := by omega
    rcases dd _ k with d|d|d <;> simp [d] at ir ⊢ <;> omega

theorem positive_mass {n : Nat} {bs : Mixed} {b : Nat × Nat}
    (hb : b ∈ bs) : capVol n b.2 ≤ mass n bs := by
  induction bs with
  | nil => simp at hb
  | cons z bs ih =>
    have : mass n (z :: bs) = capVol n z.2 + mass n bs := by simp [mass]
    rw [this]
    rcases List.mem_cons.mp hb with rfl|h
    · omega
    · have := ih h
      omega

theorem volume_bound (n : Nat) (bs : Mixed) (hp : Proper n bs)
    (hc : mixedCover n bs) : 3^n ≤ mass n bs := by
  induction n generalizing bs with
  | zero =>
    obtain ⟨b,hb,k⟩ := hc 0 (by decide)
    have h := positive_mass (n:=0) hb
    simp [dist] at k
    simpa [capVol,k] using h
  | succ n ih =>
    have g (a : Nat) (ha : a < 3) := ih (trim n a bs) (proper_trim n a bs) (cover_trim hc a ha)
    rw [mass_parts hp,Nat.pow_succ]
    have w := g 0 (by decide)
    have y := g 1 (by decide)
    have z := g 2 (by decide)
    omega

theorem congruence (n m k : Nat) (bs : Mixed)
    (h : ∀ b ∈ bs, capVol n b.2 % m = k % m) :
    mass n bs % m = (k * bs.length) % m := by
  induction bs with
  | nil => simp [mass]
  | cons b bs ih =>
    have e : mass n (b :: bs) = capVol n b.2 + mass n bs := by simp [mass]
    rw [e,List.length_cons,Nat.mul_succ,Nat.add_comm (k*bs.length),Nat.add_mod,Nat.add_mod k]
    rw [h b (by simp), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem step_bound {n l h s : Nat} {bs : Mixed}
    (hp : Proper (n+1) bs) (hc : mixedCover (n+1) bs)
    (hh : Caps l h bs) (size : bs.length = 8)
    (ih : ∀ ts : Mixed, Proper n ts → mixedCover n ts → Caps (l-1) h ts →
        ts.length = 8 → s ≤ mass n ts) :
    3*s ≤ mass (n+1) bs := by
  have f (a : Nat) (ha : a<3) : s ≤ mass n (trim n a bs) :=
    ih _ (proper_trim n a bs) (cover_trim hc a ha) (caps_trim hh _ _) (by simp [trim,size])
  have x := f 0 (by decide)
  have y := f 1 (by decide)
  have z := f 2 (by decide)
  rw [mass_parts hp]
  omega

theorem six8 (bs : Mixed) (hp : Proper 6 bs) (hc : mixedCover 6 bs)
    (hh : Caps 2 5 bs) (size : bs.length=8) : 744 ≤ mass 6 bs := by
  have g := volume_bound 6 bs hp hc
  have m : mass 6 bs % 20 = 4 := by
    rw [congruence 6 20 13 bs, size]
    · intro b hb
      have := hh b hb
      rcases (show b.2=2 ∨ b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with h|h|h|h <;> rw [h] <;> decide
  change 729 ≤ mass 6 bs at g
  omega

theorem seven8 (bs : Mixed) (hp : Proper 7 bs) (hc : mixedCover 7 bs)
    (hh : Caps 3 5 bs) (size : bs.length=8) : 2472 ≤ mass 7 bs := by
  have g := step_bound hp hc hh size six8
  change 2232 ≤ mass 7 bs at g
  have m : mass 7 bs % 280 = 232 := by
    rw [congruence 7 280 99 bs, size]
    · intro b hb
      have := hh b hb
      rcases (show b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with h|h|h <;> rw [h] <;> decide
  omega

theorem eight8 (bs : Mixed) (hp : Proper 8 bs) (hc : mixedCover 8 bs)
    (hh : Caps 4 5 bs) (size : bs.length=8) : 7976 ≤ mass 8 bs := by
  have g := step_bound hp hc hh size seven8
  change 7416 ≤ mass 8 bs at g
  have m : mass 8 bs % 1120 = 136 := by
    rw [congruence 8 1120 577 bs, size]
    · intro b hb
      have := hh b hb
      rcases (show b.2=4 ∨ b.2=5 by omega) with h|h <;> rw [h] <;> decide
  omega

end K3

namespace K3
theorem no8 {cs : List Nat} (hg : Good 9 cs) (hc : Covers 9 4 cs) (hk : cs.length=8) : False := by
  let bs := cs.map (fun c => (c,5))
  have hp : Proper 9 bs := by
    intro p h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact hg v hv
  have hcov : mixedCover 9 bs := by
    intro x hx
    obtain ⟨v,hv,k⟩ := hc x hx
    exact ⟨_,List.mem_map_of_mem hv, Nat.lt_succ_of_le k⟩
  have wh : Caps 5 5 bs := by
    intro p h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.le_refl 5,Nat.le_refl 5⟩
  have hlen : bs.length = 8 := by simp [bs,hk]
  have h := step_bound (n:=8) hp hcov wh hlen eight8
  have exactmass (l : List Nat) :
      mass 9 (l.map (fun c => (c,5))) = 2851 * l.length := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      change capVol 9 5 + mass 9 (l.map (fun c => (c,5))) = 2851 * (l.length + 1)
      rw [ih,Nat.mul_succ, Nat.add_comm]
      rfl
  change 23928 ≤ mass 9 (cs.map (fun c => (c,5))) at h
  rw [exactmass,hk] at h
  omega

theorem lower9 : LowerBound 9 4 9 := by
  intro cs hg hc
  by_cases h : 9 ≤ cs.length
  · exact h
  let pad := cs ++ List.replicate (8-cs.length) 0
  have hp : Good 9 pad := by
    intro p hp
    rcases List.mem_append.mp hp with q|q
    · exact hg p q
    · have h0 : p=0 := (List.mem_replicate.mp q).2
      rw [h0];decide
  have pc : Covers 9 4 pad := by
    intro x hx
    obtain ⟨c,mem,k⟩ := hc x hx
    exact ⟨c,List.mem_append.mpr (Or.inl mem),k⟩
  exact False.elim (no8 hp pc (by simp [pad];omega))

#print axioms lower9
end K3
