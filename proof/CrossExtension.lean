import PairFloorProof
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
namespace K3.CrossBridge
variable {cs : List Nat} {i j k l : Col} {a b c d : Nat}

def tally (i j k : Col) (a b c x : Nat) :=
  on x i a + on x j b + on x k c
def number (cs : List Nat) (f : Nat → Nat) (z : Nat) :=
  total cs (fun x => if f x=z then 1 else 0)
def subgroup (cs : List Nat) (f : Nat → Nat) (z : Nat) (l : Col) (d : Nat) :=
  total cs (fun x => (if f x=z then 1 else 0) * on x l d)

theorem no3 (nt : NoTriple cs i j k a b c) (x : Nat) (hx : x ∈ cs) :
    tally i j k a b c x ≤ 2 := by
  have q := nt x hx
  unfold tally on
  split <;> split <;> split <;> omega
theorem classify (nt : NoTriple cs i j k a b c) :
    let f := tally i j k a b c
    number cs f 2 = twice cs i j k a b c ∧
    number cs f 1 + 2 * number cs f 2 = group cs i a + group cs j b + group cs k c := by
  dsimp only
  constructor
  · unfold number twice overlap
    rw [←total_add,←total_add]
    apply total_eq
    intro x hx
    have t := nt x hx
    unfold tally on
    split <;> split <;> split <;> first | decide | simp_all
  · unfold number group
    rw [←total_lmul,←total_add,←total_add,←total_add]
    apply total_eq
    intro x hx
    have t := no3 nt x hx
    change (if tally i j k a b c x=1 then 1 else 0) + 2*(if tally i j k a b c x=2 then 1 else 0) =
      tally i j k a b c x
    split <;> split <;> omega

theorem partition (cs : List Nat) (f : Nat → Nat) (z : Nat) (l : Col) :
    subgroup cs f z l 0 + subgroup cs f z l 1 + subgroup cs f z l 2 = number cs f z := by
  unfold subgroup number
  rw [←total_add,←total_add]
  apply total_eq
  intro x _
  have h : digit x l<3 := Nat.mod_lt _ (by decide)
  rcases (show digit x l=0 ∨ digit x l=1 ∨ digit x l=2 by omega) with e|e|e <;> simp [on,e]

def increment (f : Nat → Nat) (l : Col) (d x : Nat) := f x + on x l d
theorem add_digit {f : Nat → Nat} (no : ∀ x ∈ cs, f x ≤ 2) (l : Col) (d : Nat) :
    number cs (increment f l d) 3 = subgroup cs f 2 l d ∧
    number cs (increment f l d) 2 + subgroup cs f 2 l d =
      number cs f 2 + subgroup cs f 1 l d := by
  constructor
  · unfold number subgroup
    apply total_eq
    intro x hx
    have e := no x hx
    unfold increment on
    split <;> split <;> split <;> omega
  · unfold number subgroup
    rw [←total_add,←total_add]
    apply total_eq
    intro x hx
    have e := no x hx
    unfold increment on
    by_cases hit : digit x l=d <;> simp only [hit,if_true,if_false,Nat.mul_zero,Nat.mul_one] <;>
      split <;> split <;> (try split) <;> omega


/- R13, four-coordinate obligation.  This is an external premise, not a postulate. -/
def FourCheck : Prop := ∀ cs, Shape14 cs → Covers 9 4 cs →
  ∀ (i j k l : Col) (a b c d : Nat),
    i≠j → k≠i → k≠j → l≠i → l≠j → l≠k →
    a<3 → b<3 → c<3 → d<3 →
    let g := increment (tally i j k a b c) l d
    (∀ x ∈ cs, g x < 4) →
      (number cs g 3 = 0 → 6 ≤ number cs g 2) ∧
      (number cs g 3 = 1 → 2 ≤ number cs g 2)

def Demand (cs : List Nat) (f : Nat → Nat) (i j k : Col) : Prop :=
  ∀ (l : Col) (d : Nat), l≠i → l≠j → l≠k → d<3 →
    let r := number cs f 2
    let y := subgroup cs f 2 l d
    let z := subgroup cs f 1 l d
    (y=0 → 6≤r+z) ∧ (y=1 → 3≤r+z)

theorem demand_of_four (four : FourCheck) (s : Shape14 cs) (cov : Covers 9 4 cs)
    (ij : i≠j) (ki : k≠i) (kj : k≠j) (ha : a<3) (hb : b<3) (hc : c<3)
    (nt : NoTriple cs i j k a b c) : Demand cs (tally i j k a b c) i j k := by
  intro l d li lj lk hd
  let f := tally i j k a b c
  have none (x : Nat) (hx : x ∈ cs) : increment f l d x < 4 := by
    have u : f x≤2 := no3 nt x hx
    unfold increment on
    split <;> omega
  have z := four cs s cov i j k l a b c d ij ki kj li lj lk ha hb hc hd none
  have u := add_digit (no3 nt) l d
  dsimp only at z ⊢
  omega

theorem small (D : Demand cs (tally i j k a b c) i j k) (s : Shape14 cs)
    (nt : NoTriple cs i j k a b c) : 1≤twice cs i j k a b c ∧
    (twice cs i j k a b c=1 → 14≤group cs i a + group cs j b + group cs k c) := by
  have choose : ∃ l : Col, l≠i ∧ l≠j ∧ l≠k := by
    by_cases u : (0:Col)≠i ∧ 0≠j ∧ 0≠k
    · exact ⟨0,u⟩
    by_cases v : (1:Col)≠i ∧ 1≠j ∧ 1≠k
    · exact ⟨1,v⟩
    by_cases w : (2:Col)≠i ∧ 2≠j ∧ 2≠k
    · exact ⟨2,w⟩
    have fin : ∀ x y z : Col,
        ¬ ((0:Col)≠x ∧ 0≠y ∧ 0≠z) → ¬ ((1:Col)≠x ∧ 1≠y ∧ 1≠z) →
        ¬ ((2:Col)≠x ∧ 2≠y ∧ 2≠z) → (3:Col)≠x ∧ 3≠y ∧ 3≠z := by decide +kernel
    exact ⟨3,fin i j k u v w⟩
  obtain ⟨l,li,lj,lk⟩ := choose
  let f := tally i j k a b c
  have sum := partition cs f 2 l
  have singles := partition cs f 1 l
  have q0 := D l 0 li lj lk (by decide)
  have q1 := D l 1 li lj lk (by decide)
  have q2 := D l 2 li lj lk (by decide)
  have h := classify nt
  have cap : number cs f 1 ≤ 14 := by
    have lim := total_le cs (fun x => if f x=1 then 1 else 0) (fun _ => 1)
      (fun x _ => by dsimp only;split <;> decide)
    rwa [total_const,s.2.2,Nat.mul_one] at lim
  dsimp only [f] at sum singles cap h q0 q1 q2
  omega

/- Remaining 6-coordinate obligations: L=2,M≤8 and L=3,M≤4. -/
def SixCheck : Prop := ∀ cs, Shape14 cs → Covers 9 4 cs →
  ∀ (i j k : Col) (a b c : Nat), i≠j → k≠i → k≠j → a<3 → b<3 → c<3 →
    NoTriple cs i j k a b c →
    let f := tally i j k a b c
    Demand cs f i j k →
    (number cs f 2=2 → 9≤number cs f 1) ∧ (number cs f 2=3 → 5≤number cs f 1)
theorem core (four : FourCheck) (six : SixCheck) : Double.R13Core := by
  intro cs s cov i j k a b c ij ki kj ha hb hc nt
  have d := demand_of_four four s cov ij ki kj ha hb hc nt
  have sm := small d s nt
  have ex := six cs s cov i j k a b c ij ki kj ha hb hc nt d
  have h := classify nt
  dsimp only at h ⊢
  omega

theorem r13 (four : FourCheck) (six : SixCheck) : R13 :=
    Double.r13_of_core (core four six)
#print axioms demand_of_four
#print axioms small
#print axioms r13
end K3.CrossBridge
