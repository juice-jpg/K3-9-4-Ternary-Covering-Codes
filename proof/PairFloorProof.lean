import Alternative
import PairCharge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
variable {cs : List Nat} {i j k : Col} {a b c p : Nat}

theorem symmetric (cs : List Nat) (i j : Col) (a b : Nat) :
    overlap cs i j a b = overlap cs j i b a := by
  unfold overlap
  exact total_eq _ _ _ (fun _ _ => Nat.mul_comm _ _)
theorem part_le (cs : List Nat) (i j : Col) (a b : Nat) :
    overlap cs i j a b ≤ group cs j b := by
  unfold overlap group
  apply total_le
  intro x _
  unfold on
  split <;> split <;> decide
theorem disjoint_le (o : overlap cs i j a b=0) (k : Col) (d : Nat) :
    twice cs i j k a b d ≤ group cs k d := by
  unfold twice
  rw [o,Nat.zero_add]
  unfold overlap group
  rw [←total_add]
  apply total_le
  intro u hu
  have sep := disjoint_imp o u hu
  unfold on
  split <;> split <;> split <;> first | decide | omega

theorem another (i : Col) : ∃ j : Col, i≠j := by
  by_cases h : i=(0:Col)
  · exact ⟨1, by rw [h];decide⟩
  · exact ⟨0,h⟩
theorem third_col (i j : Col) : ∃ k : Col, k≠i ∧ k≠j := by
  by_cases e : (0:Col)≠i ∧ 0≠j
  · exact ⟨0,e⟩
  by_cases f : (1:Col)≠i ∧ 1≠j
  · exact ⟨1,f⟩
  have z : ∀ u v : Col, ¬ ((0:Col)≠u ∧ 0≠v) → ¬ ((1:Col)≠u ∧ 1≠v) → (2:Col)≠u ∧ 2≠v := by
    decide +kernel
  exact ⟨2,z _ _ e f⟩

theorem pair8 (len : cs.length=14) (cross : Cross cs) : PairFloor cs 8 := by
  intro i j a b ij ha hb o
  by_cases small : group cs i a+group cs j b ≤ 7
  · obtain ⟨k,ki,kj⟩ := third_col i j
    let r (d : Nat) := twice cs i j k a b d
    have bound (d : Nat) (hd : d<3) :
        7 ≤ r d + group cs k d ∧ (r d ≤ 2 → 8 ≤ r d + group cs k d) := by
      have nt : NoTriple cs i j k a b d := by
        intro u hu
        by_cases z : digit u i=a
        · exact Or.inr (Or.inl (disjoint_imp o u hu z))
        · exact Or.inl z
      have h := cross i j k a b d ij ki kj ha hb hd nt
      have g := disjoint_le o k d
      dsimp only at h
      unfold r
      omega
    have e : r 0 + r 1 + r 2 = group cs i a + group cs j b := by
      have u := split_overlaps cs i k a
      have v := split_overlaps cs j k b
      unfold r twice
      omega
    have tot := sum_groups cs k
    have x := bound 0 (by decide)
    have y := bound 1 (by decide)
    have z := bound 2 (by decide)
    omega
  · omega

theorem min_two (floor : PairFloor cs p) (plen : 8≤p) (len : cs.length≤p+6) :
    MinGroup cs 2 := by
  intro i a ha
  obtain ⟨j,ij⟩ := another i
  have t := split_overlaps cs i j a
  have s := sum_groups cs j
  have lim (b : Nat) (hb : b<3) :
      overlap cs i j a b ≤ group cs j b ∧ (overlap cs i j a b=0 → p≤ group cs i a+group cs j b) :=
    ⟨part_le _ _ _ _ _,floor i j a b ij ha hb⟩
  have u := lim 0 (by decide)
  have v := lim 1 (by decide)
  have w := lim 2 (by decide)
  omega

theorem tight (floor : PairFloor cs p) (ha : a<3) (same : group cs i a=2)
    (j : Col) (ij : i≠j) (b : Nat) (hb : b<3) (full : overlap cs i j a b=2) :
    group cs j b + 2*p ≤ cs.length+4 := by
  have t := split_overlaps cs i j a
  have s := sum_groups cs j
  have u := floor i j a 0 ij ha (by decide)
  have v := floor i j a 1 ij ha (by decide)
  have w := floor i j a 2 ij ha (by decide)
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with e|e|e <;> subst b <;> omega

theorem small_col (len : cs.length=14) (k : Col) : ∃ c<3, group cs k c ≤ 4 := by
  have h := sum_groups cs k
  by_cases u : group cs k 0 ≤ 4
  · exact ⟨0,by decide,u⟩
  by_cases v : group cs k 1 ≤ 4
  · exact ⟨1,by decide,v⟩
  exact ⟨2,by decide,by omega⟩


theorem no_join8 (len : cs.length=14) (cross : Cross cs) (ha : a<3) (same : group cs i a=2)
    (j : Col) (ij : i≠j) (b : Nat) (hb : b<3) (full : overlap cs i j a b=2) : False := by
  have floor := pair8 len cross
  obtain ⟨k,ki,kj⟩ := third_col i j
  obtain ⟨c,hc,gc⟩ := small_col len k
  have R : overlap cs i k a c ≤ 2 := by
    rw [symmetric,←same];exact part_le _ _ _ _ _
  have S : overlap cs i k a c = 2 → group cs k c ≤ 2 := by
    intro h
    have := tight floor ha same k (Ne.symm ki) c hc h
    omega
  have H (d : Nat) (hd : d<3) :
      1 ≤ overlap cs j k d c ∧ (overlap cs i k a c≤1 →
      4 ≤ 2*overlap cs j k d c + overlap cs i j a d) := by
    have profile : (overlap cs i j a d=2 ∧ group cs j d=2) ∨
        (overlap cs i j a d=0 ∧ group cs j d=6) := by
      have t := split_overlaps cs i j a
      have s := sum_groups cs j
      have u := floor i j a 0 ij ha (by decide)
      have v := floor i j a 1 ij ha (by decide)
      have w := floor i j a 2 ij ha (by decide)
      have pp := part_le cs i j a b
      rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with e|e|e <;> subst b <;>
        rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with f|f|f <;> subst d <;> omega
    rcases profile with ⟨u,g⟩|⟨u,g⟩
    · have f := floor j k d c (Ne.symm kj) hd hc
      omega
    · have nt : NoTriple cs i j k a d c := by
        intro x hx
        by_cases e : digit x i=a
        · exact Or.inr (Or.inl (disjoint_imp u x hx e))
        · exact Or.inl e
      have h := cross i j k a d c ij ki kj ha hd hc nt
      dsimp only [twice] at h
      omega
  have t := split_overlaps cs i j a
  have z := split_overlaps cs k j c
  rw [symmetric cs k j c 0,symmetric cs k j c 1,symmetric cs k j c 2] at z
  have u := H 0 (by decide)
  have v := H 1 (by decide)
  have w := H 2 (by decide)
  omega


def fiber (cs : List Nat) (i : Col) (a : Nat) :=
  cs.filter fun c => decide (digit c i=a)
theorem fiber_group (cs : List Nat) (i : Col) (a : Nat) :
    (fiber cs i a).length = group cs i a := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases d : digit c i=a <;> simp [fiber,group,on,d] at ih ⊢ <;> omega
theorem fiber_pair (cs : List Nat) (i j : Col) (a b : Nat) :
    group (fiber cs i a) j b=overlap cs i j a b := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases d : digit c i=a <;> simp [fiber,group,overlap,on,d] at ih ⊢ <;> omega
theorem len2 (xs : List Nat) (h : xs.length=2) : ∃ x y, xs=[x,y] := by
  cases xs with
  | nil => contradiction
  | cons x ys =>
    obtain ⟨y,h'⟩ := List.length_eq_one_iff.mp (Nat.succ.inj h)
    exact ⟨x,y,by rw [h']⟩

theorem min_three (hg : Good 9 cs) (hc : Covers 9 4 cs) (floor : PairFloor cs p)
    (plen : 8≤p) (len : cs.length≤p+6)
    (no : ∀ i a, a<3 → group cs i a=2 →
      ∀ j, i≠j → ∀ b, b<3 → overlap cs i j a b=2 → False) : MinGroup cs 3 := by
  intro i a ha
  have m := min_two floor plen len i a ha
  by_cases g : group cs i a=2
  · obtain ⟨x,y,e⟩ := len2 _ ((fiber_group cs i a).trans g)
    have chosen : ∀ c ∈ cs, digit c i=a → c=x ∨ c=y := by
      intro c h u
      have z : c ∈ fiber cs i a := List.mem_filter.mpr ⟨h,decide_eq_true u⟩
      simpa [e] using z
    have sep : Apart x y (rest i) := by
      intro k hk same
      have eq : digit x k=digit y k := congrArg Fin.val same
      apply no i a ha g k (fun h => (tailSpec i).2.1 (h.symm ▸ hk)) (digit x k) (Nat.mod_lt _ (by decide))
      rw [←fiber_pair,e]
      simp [group,on,eq]
    exact (no_separated_pair hg hc floor len ha g chosen sep).elim
  · omega

theorem min_of9 (hg : Good 9 cs) (hc : Covers 9 4 cs) (floor : PairFloor cs 9)
    (len : cs.length≤15) : MinGroup cs 3 := by
  apply min_three hg hc floor (by decide) len
  intro i a ha g j ij b hb full
  have := tight floor ha g j ij b hb full
  have q := part_le cs i j a b
  omega

def R13Core : Prop := ∀ cs, Shape14 cs → Covers 9 4 cs → Cross cs
theorem r13_of_core (core : R13Core) : R13 := by
  intro cs s c
  have cross := core cs s c
  have f := pair8 s.2.2 cross
  exact ⟨min_three s.1 c f (by decide) (Nat.le_of_eq s.2.2)
    (fun _ _ ha g => no_join8 s.2.2 cross ha g),f,cross⟩

theorem min15 (stop : NoMix 8 7) (hg : Good 9 cs) (hc : Covers 9 4 cs)
    (len : cs.length=15) : MinGroup cs 3 := by
  exact min_of9 hg hc (all_pairs stop hg len hc) (Nat.le_of_eq len)
#print axioms r13_of_core
#print axioms min15
end K3.Double
