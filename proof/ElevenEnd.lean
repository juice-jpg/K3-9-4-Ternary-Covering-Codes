import ElevenAnchors
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldEleven
variable {cs : List Nat} {a b : Nat}
def seven : List Col := [0,1,2,3,4,5,6]
def tallySide (s : Col → Nat) (x : Nat) := total seven (fun i => on x i (s i))

theorem moment (cs : List Nat) (s : Col → Nat) :
    total cs (fun x => tallySide s x * tallySide s x) =
    total seven (fun i => total seven (fun j => overlap cs i j (s i) (s j))) := by
  have rows (x : Nat) : tallySide s x * tallySide s x =
      total seven (fun i => total seven (fun j => on x i (s i) * on x j (s j))) := by
    simp only [tallySide,total_lmul,total_mul]
  rw [total_eq _ _ _ (fun x _ => rows x)]
  rw [total_swap cs seven (fun x i => total seven (fun j => on x i (s i) * on x j (s j)))]
  apply total_eq
  intro i _
  exact total_swap cs seven (fun x j => on x i (s i) * on x j (s j))

theorem quadratic (r : Nat) : 11*r ≤ r*r + 30 := by
  by_cases h : 11≤r
  · have m := Nat.mul_le_mul_right r h
    omega
  have ok : ∀ t : Fin 11, 11*t.val ≤ t.val*t.val+30 := by decide +kernel
  exact ok ⟨r,by omega⟩

theorem capSquare (B : Context cs) (s : Col → Nat)
    (good : ∀ k ∈ seven, s k<3 ∧ group cs k (s k)=3) :
    total cs (fun x => tallySide s x*tallySide s x)≤105 := by
  have base : ∀ i : Col, total seven (fun j => if i=j then 3 else 2) ≤ 15 := by decide +kernel
  rw [moment]
  change _ ≤ total seven (fun _ => 15)
  apply total_le
  intro i hi
  apply Nat.le_trans _ (base i)
  apply total_le
  intro j hj
  split
  · next e =>
    subst j
    rw [overlap_self,(good i hi).2]
    exact Nat.le_refl _
  · next e => exact diff B e (good i hi).1 (good j hj).1 (good i hi).2

theorem pigeon (B : Context cs) (A : Anchor cs 7 8 a b) : False := by
  have one (k : Col) : ∃ c : Nat, k ∈ seven →
      c<3 ∧ group cs k c=3 ∧ within cs 7 8 k a b c=3 := by
    by_cases m : k ∈ seven
    · have u : ∀ l : Col, l ∈ seven → l≠7 ∧ l≠8 := by decide +kernel
      obtain ⟨c,f⟩ := chooseSide B A (u k m).1 (u k m).2
      exact ⟨c,fun _ => f⟩
    · exact ⟨0,fun h => False.elim (m h)⟩
  let s := fun k => Classical.choose (one k)
  have good (k : Col) (m : k ∈ seven) :
      s k<3 ∧ group cs k (s k)=3 ∧ within cs 7 8 k a b (s k)=3 :=
    Classical.choose_spec (one k) m
  have upper := capSquare B s (fun k m => ⟨(good k m).1,(good k m).2.1⟩)
  have count : total cs (fun x => side 7 8 a b x * tallySide s x) = 21 := by
    have v := total_swap cs seven (fun x i => side 7 8 a b x * on x i (s i))
    simp only [total_lmul] at v
    unfold tallySide
    rw [v]
    exact total_eq seven _ (fun _ => 3) (fun k m => (good k m).2.2)
  have left : 11 * total cs (fun x => side 7 8 a b x * tallySide s x) ≤
      total cs (fun x => tallySide s x*tallySide s x) + 30*total cs (side 7 8 a b) := by
    rw [←total_lmul,←total_lmul,←total_add]
    apply total_le
    intro x _
    unfold side
    split
    · simpa only [Nat.one_mul,Nat.mul_one] using quadratic (tallySide s x)
    · simp
  rw [count,sidesFour A] at left
  omega

theorem noEleven (B : Context cs) : False := by
  obtain ⟨_,_,A⟩ := findPair (i:=7) (j:=8) B (by decide)
  exact pigeon B A
#print axioms noEleven
end K3.OldEleven

namespace K3
theorem lower12 : LowerBound 9 4 12 := by
  apply lower_of_exact (m:=11) (by decide)
  intro cs valid _ len cover
  exact OldEleven.noEleven ⟨valid,cover,len⟩
#check lower12
#print axioms lower12
end K3

