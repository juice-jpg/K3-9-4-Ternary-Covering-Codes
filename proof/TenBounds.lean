import Forbidden
import PairFloorProof
import RootBudget
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Ten
open K3.Nine

theorem digits (bs : Mixed) (caps : Caps 1 4 bs) :
    num 1 bs + num 2 bs + num 3 bs + num 4 bs = bs.length := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have v := ih (tailCaps caps)
    have h := caps x (by simp)
    rcases (show x.2=1 ∨ x.2=2 ∨ x.2=3 ∨ x.2=4 by omega) with e|e|e|e <;>
      simp [num_cons,e] <;> omega
theorem relax {bs : Mixed} {l : Nat} (caps : Caps l 4 bs) : Caps 0 4 bs :=
   fun x hx => ⟨Nat.zero_le _,(caps x hx).2⟩
theorem drop_low {bs : Mixed} {l : Nat} (caps : Caps l 4 bs) (k : Nat) (hk : k<l) :
    num k bs = 0 := by
  unfold num
  rw [total_eq bs _ (fun _ => 0) (by
    intro x h;have g := caps x h; rw [if_neg (show x.2≠k by omega)]),total_const,Nat.mul_zero]
theorem no55 : NoMix 5 5 := by
  intro bs prop caps len h c
  have none := proof7 bs (relax caps) prop c
  have a := drop_low caps 1 (by decide)
  have b := drop_low caps 2 (by decide)
  have n := digits bs (fun x m => ⟨Nat.le_trans (by decide : 1≤3) (caps x m).1,(caps x m).2⟩)
  change num 4 bs=5 at h
  have k : num 3 bs=5 := by omega
  exact none (by simp [tally,bad7,a,b,k,h])

def badSix : List Bundle := [⟨0,1,8,1⟩,⟨0,2,7,1⟩,⟨0,4,4,2⟩,⟨0,5,3,2⟩,⟨0,0,10,0⟩]
theorem improve6 : Anomaly 6 badSix := by
  apply escalate proof5
  decide +kernel

theorem limits6 {bs : Mixed} (p : Proper 6 bs) (g : Caps 2 4 bs) (h : mixedCover 6 bs)
    (n : bs.length=10) :
    1 ≤ num 4 bs ∧ (num 4 bs=1 → 9≤num 3 bs) ∧ (num 4 bs=2 → 5≤num 3 bs) := by
  have a := drop_low g 1 (by decide)
  have notin := improve6 bs (relax g) p h
  have v := volume_bound 6 bs p h
  rw [←amount_mass 6 bs (relax g)] at v
  change 729 ≤ 1*num 1 bs + 13*num 2 bs + 73*num 3 bs + 233*num 4 bs at v
  have k := digits bs (fun x m => ⟨Nat.le_trans (by decide : 1≤2) (g x m).1,(g x m).2⟩)
  simp only [tally,badSix,List.mem_cons,List.not_mem_nil,Bundle.mk.injEq] at notin
  omega

theorem limits5 {bs : Mixed} (p : Proper 5 bs) (g : Caps 1 4 bs) (h : mixedCover 5 bs)
    (n : bs.length=10) (hi : num 4 bs=0) (mid : num 3 bs=4) : num 2 bs=6 := by
  have notin := proof5 bs (relax g) p h
  have v := volume_bound 5 bs p h
  rw [←amount_mass 5 bs (relax g)] at v
  change 243 ≤ 1*num 1 bs + 11*num 2 bs + 51*num 3 bs + 131*num 4 bs at v
  have k := digits bs g
  simp only [tally,bad5,List.mem_cons,List.not_mem_nil,Bundle.mk.injEq] at notin
  omega
#print axioms no55
#print axioms limits6
#print axioms limits5
end K3.Ten

namespace K3.Ten
structure Data (cs : List Nat) : Prop where
  good : Good 9 cs
  covers : Covers 9 4 cs
  len : cs.length = 10
variable {cs : List Nat}

theorem Data.swap (b : Data cs) (i j : Col) : Data (cs.map (rename (exch i j))) where
  good := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact renamed_bound _ _
  covers := cover_swap b.good b.covers i j
  len := by simp [b.len]

theorem eight_digit (b : Data cs) (c : Nat) (mem : c ∈ cs) : c/3^8=digit c 8 := by
  have bound : c/3^8 < 3 := Nat.div_lt_of_lt_mul (b.good c mem)
  exact (Nat.mod_eq_of_lt bound).symm

def aux6 (cs : List Nat) (a b c : Nat) := trim 6 c (trim 7 b (trim 8 a (uniform 5 cs)))
def aux5 (cs : List Nat) (a b c d : Nat) := trim 5 d (aux6 cs a b c)
def pairCnt (cs : List Nat) (a b : Nat) (k : Col) (c : Nat) :=
  overlap cs 8 k a c + overlap cs 7 k b c
theorem aux6repr (B : Data cs) (a b c : Nat) :
    aux6 cs a b c = cs.map (fun x =>
        (x%3^6,2+on x 8 a+on x 7 b+on x 6 c)) := by
  unfold aux6 trim uniform
  simp only [List.map_map,Function.comp_def]
  apply List.map_inj_left.mpr
  intro x mx
  have hi := eight_digit B x mx
  have m7 : x%3^8/3^7 = digit x 7 := Nat.mod_mul_right_div_self x (3^7) 3
  have m6 : x%3^7/3^6 = digit x 6 := Nat.mod_mul_right_div_self x (3^6) 3
  rw [Nat.mod_mod_of_dvd x (show 3^7 ∣ 3^8 by decide),
      Nat.mod_mod_of_dvd x (show 3^6 ∣ 3^7 by decide),hi,m7,m6]
  unfold on
  split <;> split <;> split <;> rfl

theorem aux5repr (B : Data cs) (a b c d : Nat) :
    aux5 cs a b c d = cs.map (fun x =>
        (x%3^5,1+on x 8 a+on x 7 b+on x 6 c+on x 5 d)) := by
  unfold aux5 trim
  rw [aux6repr B,List.map_map]
  apply List.map_inj_left.mpr
  intro x _
  dsimp only [Function.comp_def]
  have m5 : x%3^6/3^5 = digit x 5 := Nat.mod_mul_right_div_self x (3^5) 3
  rw [Nat.mod_mod_of_dvd x (show 3^5 ∣ 3^6 by decide),m5]
  apply congrArg (Prod.mk _)
  unfold on
  split <;> split <;> split <;> split <;> decide
