import Groups
import Distinct
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

/- Exact interface for the *external* obligations of R13–R17.  They are
   parameters of the final theorem, not globally declared facts. -/
def Shape14 (cs : List Nat) := Good 9 cs ∧ cs.Nodup ∧ cs.length = 14
def PairFloor (cs : List Nat) (t : Nat) : Prop :=
  ∀ (i j : Col) (a b : Nat), i≠j → a<3 → b<3 → overlap cs i j a b=0 →
    t ≤ group cs i a + group cs j b

def NoTriple (cs : List Nat) (i j k : Col) (a b d : Nat) : Prop :=
  ∀ c ∈ cs, digit c i ≠ a ∨ digit c j ≠ b ∨ digit c k ≠ d

def twice (cs : List Nat) (i j k : Col) (a b d : Nat) :=
  overlap cs i j a b + overlap cs i k a d + overlap cs j k b d

def Cross (cs : List Nat) : Prop :=
  ∀ (i j k : Col) (a b d : Nat), i≠j → k≠i → k≠j → a<3 → b<3 → d<3 →
    NoTriple cs i j k a b d →
    let t := twice cs i j k a b d
    let u := group cs i a + group cs j b + group cs k d
    1 ≤ t ∧ (t=1 → 14 ≤ u) ∧ (t=2 → 13 ≤ u) ∧ (t=3 → 11 ≤ u)

def Quota (cs : List Nat) (i j : Col) (a b : Nat) :=
  ∀ (k : Col) (d : Nat), k≠i → k≠j → d<3 → NoTriple cs i j k a b d →
    7 ≤ twice cs i j k a b d + group cs k d

def R13 : Prop := ∀ cs, Shape14 cs → Covers 9 4 cs →
  MinGroup cs 3 ∧ PairFloor cs 8 ∧ Cross cs

def R14 : Prop := ∀ cs, Shape14 cs → MinGroup cs 3 → PairFloor cs 8 →
  ∀ (i : Col) (a : Nat), a<3 → group cs i a = 3 →
    ∃ x < 3^9, digit x i = a ∧ ¬ Hit 9 4 cs x

/- t=0 is R15 and t=1 is R16. Only the indicated 7-dimensional slice
   needs to fail. The quota for a third symbol containing no common row
   is 2h+l ≥ 7 for R15, or 2h+l ≥ 6 in the anchored R16 case. -/
def TwoSlice (t : Nat) : Prop :=
  ∀ cs, Shape14 cs → MinGroup cs 4 →
  ∀ (i j : Col) (a b : Nat), i≠j → a<3 → b<3 →
    group cs i a=4 → group cs j b=4 → overlap cs i j a b=t → Quota cs i j a b →
    ∃ x < 3^9, digit x i = a ∧ digit x j = b ∧ ¬Hit 9 4 cs x

def block (s : Col → Nat) (t : Nat) (J : List Col) : List Nat :=
  (List.range (3^9)).filter fun x => decide (∀ i : Col,
    (digit x i = s i ↔ digit t i = s i) ∧ (i ∈ J → digit x i = digit t i))

def capacity (cs F : List Nat) := total cs (fun c => total F (gain 9 4 c))

def R17 : Prop := ∀ cs, Shape14 cs → MinGroup cs 4 →
  ∀ s, Four cs s → Linked cs s → (∃ c ∈ cs, 6 ≤ degree s c ∧ degree s c ≤ 9) →
    ∃ t < 3^9, ∃ J : List Col, J.length ≤ 3 ∧ capacity cs (block s t J) < (block s t J).length

theorem quota_of_cross {cs : List Nat} {i j : Col} {a b : Nat}
    (hm : MinGroup cs 4) (hc : Cross cs) (ij : i≠j) (ha : a<3) (hb : b<3)
    (ga : group cs i a=4) (gb : group cs j b=4) : Quota cs i j a b := by
  intro k d ki kj hd nt
  have h := hc i j k a b d ij ki kj ha hb hd nt
  have m := hm k d hd
  dsimp only at h
  omega

theorem four_min_of_slices (r14 : R14) {cs : List Nat} (hs : Shape14 cs)
    (hm : MinGroup cs 3) (hp : PairFloor cs 8) (cover : Covers 9 4 cs) : MinGroup cs 4 := by
  intro i a ha
  have m := hm i a ha
  have g : group cs i a ≠ 3 := by
    intro k
    obtain ⟨x,hx,_,hole⟩ := r14 cs hs hm hp i a ha k
    exact hole (cover x hx)
  omega

theorem linked_of_slices (r15 : TwoSlice 0) (r16 : TwoSlice 1)
    {cs : List Nat} {s : Col → Nat} (hs : Shape14 cs) (hm : MinGroup cs 4)
    (hc : Cross cs) (cover : Covers 9 4 cs) (hf : Four cs s) : Linked cs s := by
  intro i j ij
  obtain ⟨ha,ga⟩ := hf i
  obtain ⟨hb,gb⟩ := hf j
  have q := quota_of_cross hm hc ij ha hb ga gb
  have bad (t : Nat) (r : TwoSlice t) : overlap cs i j (s i) (s j) ≠ t := by
    intro k
    obtain ⟨x,hx,_,_,hole⟩ := r cs hs hm i j (s i) (s j) ij ha hb ga gb k q
    exact hole (cover x hx)
  have a := bad 0 r15
  have b := bad 1 r16
  omega

theorem capacity_bound {cs F : List Nat} (hc : Covers 9 4 cs) (good : Good 9 F) :
    F.length ≤ capacity cs F := by
  unfold capacity
  rw [total_swap cs F (gain 9 4)]
  have t := total_le F (fun _ => 1) (fun x => total cs (fun c => gain 9 4 c x))
    (fun x hx => sum_of_hit (hc x (good x hx)))
  simpa only [total_const,Nat.mul_one] using t

theorem block_good (s : Col → Nat) (t : Nat) (J : List Col) : Good 9 (block s t J) := by
  intro x h
  exact List.mem_range.mp (List.mem_filter.mp h).1

theorem lower15_of_slices (r13 : R13) (r14 : R14) (r15 : TwoSlice 0)
    (r16 : TwoSlice 1) (r17 : R17) : LowerBound 9 4 15 := by
  apply lower_of_exact (m:=14) (by decide)
  intro cs cg cn cl cc
  have cs14 : Shape14 cs := ⟨cg,cn,cl⟩
  obtain ⟨minimum,pair,cross⟩ := r13 cs cs14 cc
  have m := four_min_of_slices r14 cs14 minimum pair cc
  obtain ⟨s,hf⟩ := choose_four cl m
  have hl := linked_of_slices r15 r16 cs14 m cross cc hf
  obtain ⟨t,_,J,_,bad⟩ := r17 cs cs14 m s hf hl (high_row hf hl)
  exact Nat.not_lt_of_ge (capacity_bound cc (block_good s t J)) bad

#print axioms quota_of_cross
#print axioms capacity_bound
#check lower15_of_slices
#print axioms lower15_of_slices
end K3
