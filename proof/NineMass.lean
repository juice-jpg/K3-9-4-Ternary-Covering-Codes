import Volume
import Groups
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Nine

def num (k : Nat) (bs : Mixed) := total bs (fun b => if b.2=k then 1 else 0)
theorem num_cons (a : Nat × Nat) (bs : Mixed) (k : Nat) :
    num k (a::bs) = (if a.2=k then 1 else 0) + num k bs := by simp [num]
theorem mass_cons (a : Nat × Nat) (bs : Mixed) (n : Nat) :
    mass n (a::bs) = capVol n a.2 + mass n bs := by simp [mass]
theorem tailCaps {a : Nat × Nat} {bs : Mixed} {l h : Nat} (s : Caps l h (a::bs)) :
    Caps l h bs := fun b m => s b (List.mem_cons_of_mem _ m)
theorem tailProp {a : Nat × Nat} {bs : Mixed} {n : Nat} (s : Proper n (a::bs)) :
    Proper n bs := fun b m => s b (List.mem_cons_of_mem _ m)
theorem trimLow {bs : Mixed} {l h : Nat} (s : Caps (l+1) h bs) (n a : Nat) :
    num l (trim n a bs) ≤ num (l+1) bs := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    have sub := ih (tailCaps s)
    have h := s b (by simp)
    unfold trim at *
    rw [List.map_cons,num_cons,num_cons]
    dsimp only
    split <;> split <;> split <;> omega
theorem trimZero {bs : Mixed} {n : Nat} (s : Caps 1 5 bs) (p : Proper (n+1) bs) :
    num 0 (trim n 0 bs) + num 0 (trim n 1 bs) + num 0 (trim n 2 bs) = 2 * num 1 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have sub := ih (tailCaps s) (tailProp p)
    have h := s b (by simp)
    have z := p b (by simp)
    rw [Nat.pow_succ] at z
    have lim : b.1 / 3^n < 3 := Nat.div_lt_of_lt_mul z
    unfold trim at *
    simp only [List.map_cons,num_cons]
    have ex3 : ∀ i : Nat, i<3 → i=0 ∨ i=1 ∨ i=2 := by omega
    rcases ex3 _ lim with e|e|e <;>
      by_cases u : b.2=1 <;> simp [e,u,show b.2≠0 by omega] <;> first | omega | split <;> omega

theorem trimFive {bs : Mixed} {n : Nat} (s : Caps 3 5 bs) (p : Proper (n+1) bs) :
    num 5 (trim n 0 bs) + num 5 (trim n 1 bs) + num 5 (trim n 2 bs) = num 5 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have sub := ih (tailCaps s) (tailProp p)
    have h := s b (by simp)
    have z := p b (by simp)
    rw [Nat.pow_succ] at z
    have lim : b.1 / 3^n < 3 := Nat.div_lt_of_lt_mul z
    unfold trim at *
    simp only [List.map_cons,num_cons]
    have ex3 : ∀ i : Nat, i<3 → i=0 ∨ i=1 ∨ i=2 := by omega
    rcases ex3 _ lim with e|e|e <;>
      simp [e,show b.2-1≠5 by omega] <;> omega

theorem mod4 (bs : Mixed) (s : Caps 0 5 bs) :
    (mass 4 bs + num 0 bs)%8 = bs.length%8 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have sub := ih (tailCaps s)
    have h := s b (by simp)
    have coef : capVol 4 b.2 % 8 + (if b.2=0 then 1 else 0) = 1 := by
      rcases (show b.2=0 ∨ b.2=1 ∨ b.2=2 ∨ b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with e|e|e|e|e|e <;> rw [e] <;> decide
    rw [mass_cons,num_cons,List.length_cons]
    omega


theorem five (bs : Mixed) (p : Proper 5 bs) (s : Caps 1 5 bs)
    (len : bs.length=9) (cover : mixedCover 5 bs) :
    249 ≤ mass 5 bs ∧ (num 1 bs ≤ 1 → 259 ≤ mass 5 bs) := by
  have m : mass 5 bs % 10 = 9 := by
    rw [congruence 5 10 1 bs,len]
    intro b hb
    have := s b hb
    rcases (show b.2=1 ∨ b.2=2 ∨ b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with e|e|e|e|e <;>
      rw [e] <;> decide
  have v := volume_bound 5 _ p cover
  change 243 ≤ mass 5 bs at v
  refine ⟨by omega, ?_⟩
  intro h
  by_cases z : num 1 bs = 0
  · have d : mass 5 bs % 40 = 19 := by
      rw [congruence 5 40 11 bs,len]
      intro b hb
      have := s b hb
      have k := term_le_total hb (fun b => if b.2=1 then 1 else 0)
      change (if b.2=1 then 1 else 0) ≤ num 1 bs at k
      have u : b.2≠1 := by intro e;simp [e,z] at k
      rcases (show b.2=2 ∨ b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with e|e|e|e <;> rw [e] <;> decide
    omega
  have child (a : Nat) (ha : a<3) :
      81 + 7 * num 0 (trim 4 a bs) ≤ mass 4 (trim 4 a bs) := by
    have w := volume_bound 4 _ (proper_trim 4 a bs) (cover_trim cover a ha)
    change 81 ≤ mass 4 (trim 4 a bs) at w
    have k := mod4 _ (caps_trim s 4 a)
    rw [show (trim 4 a bs).length=9 by simp [trim,len]] at k
    have lo := trimLow (l:=0) s 4 a
    change num 0 (trim 4 a bs) ≤ num 1 bs at lo
    omega
  have u := child 0 (by decide)
  have t := child 1 (by decide)
  have r := child 2 (by decide)
  have l := trimZero (n:=4) s p
  have sum := mass_parts (n:=4) p
  change mass 5 bs = _ at sum
  omega

theorem tally6 (bs : Mixed) (s : Caps 2 5 bs) :
    num 2 bs + num 3 bs + num 4 bs + num 5 bs = bs.length ∧
    mass 6 bs = 13*num 2 bs + 73*num 3 bs + 233*num 4 bs + 473*num 5 bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have h := s b (by simp)
    have sub := ih (tailCaps s)
    simp only [num_cons,mass_cons,List.length_cons]
    rcases (show b.2=2 ∨ b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with e|e|e|e <;>
      simp [e,show capVol 6 2=13 by decide,show capVol 6 3=73 by decide,
        show capVol 6 4=233 by decide,show capVol 6 5=473 by decide] <;> omega

theorem six (bs : Mixed) (p : Proper 6 bs) (s : Caps 2 5 bs)
    (len : bs.length=9) (cover : mixedCover 6 bs) :
    757 ≤ mass 6 bs ∧ (num 5 bs = 0 → 777 ≤ mass 6 bs) := by
  have child (a : Nat) (ha : a < 3) :
      249 ≤ mass 5 (trim 5 a bs) ∧ (num 2 bs ≤ 1 → 259 ≤ mass 5 (trim 5 a bs)) := by
    have u := five _ (proper_trim 5 a bs) (caps_trim s _ _) (by simp [trim,len]) (cover_trim cover _ ha)
    exact ⟨u.1,fun k => u.2 (Nat.le_trans (trimLow (l:=1) s _ _) k)⟩
  have x := child 0 (by decide)
  have y := child 1 (by decide)
  have z := child 2 (by decide)
  have sum := mass_parts (n:=5) p
  change mass 6 bs = _ at sum
  have totals := tally6 bs s
  have m : mass 6 bs % 20 = 17 := by
    rw [congruence 6 20 13 bs,len]
    intro b hb
    have := s b hb
    rcases (show b.2=2 ∨ b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with e|e|e|e <;> rw [e] <;> decide
  refine ⟨by omega,?_⟩
  intro h
  by_cases small : num 2 bs ≤ 1
  · have a := x.2 small
    have b := y.2 small
    have c := z.2 small
    omega
  by_cases bad : mass 6 bs = 757
  · have eq : 3*num 3 bs + 11*num 4 bs = 32 := by omega
    rcases (show num 4 bs = 0 ∨ num 4 bs = 1 ∨ num 4 bs = 2 by omega) with t|t|t <;> omega
  omega


theorem tally7 (bs : Mixed) (s : Caps 3 5 bs) :
    mass 7 bs = 99*bs.length + 280*num 4 bs + 840*num 5 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := s b (by simp)
    have sub := ih (tailCaps s)
    simp only [num_cons,mass_cons,List.length_cons]
    rcases (show b.2=3 ∨ b.2=4 ∨ b.2=5 by omega) with e|e|e <;>
      simp [e,show capVol 7 3=99 by decide,show capVol 7 4=379 by decide,
        show capVol 7 5=939 by decide] <;> omega
theorem seven (bs : Mixed) (p : Proper 7 bs) (s : Caps 3 5 bs)
    (len : bs.length=9) (cover : mixedCover 7 bs) : 2571 ≤ mass 7 bs := by
  have child (a : Nat) (ha : a < 3) :
      777 ≤ mass 6 (trim 6 a bs) + 20*num 5 (trim 6 a bs) := by
    have u := six _ (proper_trim 6 a bs) (caps_trim s _ _) (by simp [trim,len]) (cover_trim cover _ ha)
    omega
  have x := child 0 (by decide)
  have y := child 1 (by decide)
  have z := child 2 (by decide)
  have sum := mass_parts (n:=6) p
  change mass 7 bs = _ at sum
  have t := trimFive (n:=6) s p
  have w := tally7 bs s
  omega

theorem tally8 (bs : Mixed) (s : Caps 4 5 bs) :
    mass 8 bs = 577*bs.length + 1120*num 5 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h := s b (by simp)
    have sub := ih (tailCaps s)
    simp only [num_cons,mass_cons,List.length_cons]
    rcases (show b.2=4 ∨ b.2=5 by omega) with e|e <;>
      simp [e,show capVol 8 4=577 by decide,show capVol 8 5=1697 by decide] <;> omega
theorem eight (bs : Mixed) (p : Proper 8 bs) (s : Caps 4 5 bs)
    (len : bs.length=9) (cover : mixedCover 8 bs) : 3 ≤ num 5 bs := by
  have child (a : Nat) (ha : a < 3) := seven _ (proper_trim 7 a bs)
    (caps_trim s _ _) (by simp [trim,len]) (cover_trim cover _ ha)
  have x := child 0 (by decide)
  have y := child 1 (by decide)
  have z := child 2 (by decide)
  have sum := mass_parts (n:=7) p
  change mass 8 bs = _ at sum
  have w := tally8 bs s
  omega
#print axioms eight
end K3.Nine
