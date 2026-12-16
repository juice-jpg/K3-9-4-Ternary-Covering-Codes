import ElevenPrice
import TenEnd
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldEleven
open K3.Double
variable {cs : List Nat} {i j k : Col} {a b c : Nat}

theorem diff (B : Context cs) (ij : i≠j) (ha : a<3) (hb : b<3)
    (ga : group cs i a=3) : overlap cs i j a b ≤ 2 := by
  have m := sum_groups cs j
  have s := split_overlaps cs i j a
  have r (x : Nat) (hx : x<3) := eight B i j a x ij ha hx
  have u := r 0 (by decide)
  have v := r 1 (by decide)
  have w := r 2 (by decide)
  have len := B.len
  have lb := min3 B j b hb
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;> omega

structure Anchor (cs : List Nat) (i j : Col) (a b : Nat) : Prop where
  ij : i≠j
  ha : a<3
  hb : b<3
  ga : group cs i a=3
  gb : group cs j b=3
  ov : overlap cs i j a b=1

theorem findPair (B : Context cs) (ij : i≠j) : ∃ a b, Anchor cs i j a b := by
  obtain ⟨a,ha,s⟩ := smallGroup B i
  have g : group cs i a=3 := Nat.le_antisymm s (min3 B i a ha)
  have m := sum_groups cs j
  have t := split_overlaps cs i j a
  have len := B.len
  apply Classical.byContradiction
  intro bad
  have f (b : Nat) (hb : b<3) :
      3 ≤ group cs j b ∧ (overlap cs i j a b=0 → 5≤group cs j b) ∧
         (group cs j b=3 → 2≤overlap cs i j a b) := by
    have lim := eight B i j a b ij ha hb
    have no (u : group cs j b=3) (v : overlap cs i j a b=1) :=
      bad ⟨a,b,⟨ij,ha,hb,g,u,v⟩⟩
    refine ⟨min3 B j b hb,by omega,?_⟩
    intro eq
    have ne : overlap cs i j a b≠1 := no eq
    omega
  have u := f 0 (by decide)
  have v := f 1 (by decide)
  have w := f 2 (by decide)
  omega

def side (i j : Col) (a b x : Nat) :=
  if on x i a + on x j b = 1 then 1 else 0
def within (cs : List Nat) (i j k : Col) (a b c : Nat) :=
  total cs fun x => side i j a b x * on x k c

theorem sidesFour (A : Anchor cs i j a b) : total cs (side i j a b) = 4 := by
  have h : total cs (side i j a b)+2*overlap cs i j a b =
      group cs i a+group cs j b := by
    unfold group overlap
    rw [←total_lmul,←total_add,←total_add]
    apply total_eq
    intro x _
    unfold side on
    split <;> split <;> decide
  rw [A.ga,A.gb,A.ov] at h
  omega
theorem partition (A : Anchor cs i j a b) (k : Col) :
    within cs i j k a b 0+within cs i j k a b 1+within cs i j k a b 2=4 := by
  unfold within
  rw [←total_add,←total_add,←sidesFour A]
  apply total_eq
  intro x _
  have h : digit x k<3 := Nat.mod_lt _ (by decide)
  rw [←Nat.mul_add,←Nat.mul_add]
  have u : on x k 0 + on x k 1 + on x k 2=1 := by
    rcases (show digit x k=0 ∨ digit x k=1 ∨ digit x k=2 by omega) with e|e|e <;> simp [on,e]
  rw [u,Nat.mul_one]
theorem inBounds (cs : List Nat) (i j k : Col) (a b c : Nat) :
    within cs i j k a b c≤group cs k c := by
  apply total_le
  intro x _
  unfold side
  split <;> simp
theorem meetsThree (B : Context cs) (A : Anchor cs i j a b) (ki : k≠i) (kj : k≠j)
    (hc : c<3) (none : NoTriple cs i j k a b c) (small : group cs k c≤4) :
    3≤within cs i j k a b c := by
  have d : overlap cs i k a c + overlap cs j k b c=within cs i j k a b c := by
    unfold overlap within
    rw [←total_add]
    apply total_eq
    intro x m
    have e := none x m
    unfold side on
    split <;> split <;> split <;> first | decide | omega
  by_cases h : 3≤within cs i j k a b c
  · exact h
  have sum := triple B A.ij ki kj A.ha A.hb hc none
    (by unfold twice;rw [A.ov];omega)
  rw [A.ga,A.gb] at sum
  omega

theorem chooseSide (B : Context cs) (A : Anchor cs i j a b) (ki : k≠i) (kj : k≠j) :
    ∃ c : Nat, c<3 ∧ group cs k c=3 ∧ within cs i j k a b c=3 := by
  obtain ⟨p,eq⟩ := List.length_eq_one_iff.mp
    (show (fiber (fiber cs i a) j b).length=1 by rw [fiber_group,fiber_pair,A.ov])
  have free (c : Nat) (off : digit p k ≠ c) : NoTriple cs i j k a b c := by
    intro x m
    by_cases u : digit x i=a
    · by_cases v : digit x j=b
      · have h : x ∈ fiber (fiber cs i a) j b :=
          List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨m,decide_eq_true u⟩,decide_eq_true v⟩
        have px := List.mem_singleton.mp (eq ▸ h : x ∈ [p])
        rw [px]
        exact .inr (.inr off)
      · exact .inr (.inl v)
    · exact .inl u
  have t := partition A k
  have g := sum_groups cs k
  have l := B.len
  have local_ (c : Nat) (hc : c<3) := And.intro (min3 B k c hc) (And.intro
    (inBounds cs i j k a b c) (fun h => meetsThree B A ki kj hc (free c h)))
  have x := local_ 0 (by decide)
  have y := local_ 1 (by decide)
  have z := local_ 2 (by decide)
  rcases (show (group cs k 0=3 ∧ within cs i j k a b 0=3) ∨
      (group cs k 1=3 ∧ within cs i j k a b 1=3) ∨
      (group cs k 2=3 ∧ within cs i j k a b 2=3) by omega) with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩
#print axioms findPair
#print axioms chooseSide
end K3.OldEleven

