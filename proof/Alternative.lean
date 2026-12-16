import Projection
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

theorem split_overlaps (cs : List Nat) (i j : Col) (a : Nat) :
    overlap cs i j a 0 + overlap cs i j a 1 + overlap cs i j a 2 = group cs i a := by
  unfold overlap group
  rw [← total_add,← total_add]
  apply total_eq
  intro c _
  have h : digit c j < 3 := Nat.mod_lt _ (by decide)
  have k : on c j 0 + on c j 1 + on c j 2 = 1 := by
    rcases (show digit c j=0 ∨ digit c j=1 ∨ digit c j=2 by omega) with e|e|e <;> simp [on,e]
  rw [← Nat.mul_add,← Nat.mul_add,k,Nat.mul_one]

theorem disjoint_imp {cs : List Nat} {i j : Col} {a b : Nat}
    (o : overlap cs i j a b=0) : ∀ c ∈ cs, digit c i = a → digit c j ≠ b := by
  intro c h x y
  have k := term_le_total h (fun c => on c i a * on c j b)
  unfold overlap at o
  rw [o] at k
  simp [on,x,y] at k

theorem pair_of_cross {cs : List Nat} (len : cs.length=14) (m : MinGroup cs 3)
    (cross : Cross cs) : PairFloor cs 8 := by
  intro i j a b ij ha hb o
  by_cases small : group cs i a + group cs j b ≤ 7
  · have col3 : ∃ k : Col, k≠i ∧ k≠j := by
      by_cases h : (0:Col)≠i ∧ 0≠j
      · exact ⟨0,h⟩
      by_cases l : (1:Col)≠i ∧ 1≠j
      · exact ⟨1,l⟩
      have k : ∀ u v : Col, ¬ ((0:Col)≠u ∧ 0≠v) → ¬ ((1:Col)≠u ∧ 1≠v) → (2:Col)≠u ∧ 2≠v := by decide +kernel
      exact ⟨2,k i j h l⟩
    obtain ⟨k,ki,kj⟩ := col3
    let r (d : Nat) := twice cs i j k a b d
    have bound (d : Nat) (hd : d<3) :
        7 ≤ r d + group cs k d ∧ (r d ≤ 2 → 8 ≤ r d + group cs k d) := by
      have nt : NoTriple cs i j k a b d := by
        intro c hc
        by_cases x : digit c i=a
        · exact Or.inr (Or.inl (disjoint_imp o c hc x))
        · exact Or.inl x
      have h := cross i j k a b d ij ki kj ha hb hd nt
      have g := m k d hd
      dsimp only at h
      unfold r
      omega
    have e : r 0 + r 1 + r 2 = group cs i a + group cs j b := by
      have u := split_overlaps cs i k a
      have v := split_overlaps cs j k b
      unfold r twice
      omega
    have tot := sum_groups cs k
    have p := bound 0 (by decide)
    have q := bound 1 (by decide)
    have t := bound 2 (by decide)
    omega
  · omega

def R13Reduced := ∀ cs, Shape14 cs → Covers 9 4 cs → MinGroup cs 3 ∧ Cross cs
theorem r13_of_reduced (h : R13Reduced) : R13 := by
  intro cs s c
  obtain ⟨m,k⟩ := h cs s c
  exact ⟨m,pair_of_cross s.2.2 m k,k⟩

#print axioms pair_of_cross
end K3
namespace K3
def SameSymbol (u : Nat) := 9841*u
theorem pair14_of_18 (stop : NoMix 8 7) {cs : List Nat} (hg : Good 9 cs)
    (len : cs.length=14) (hc : Covers 9 4 cs) : PairFloor cs 9 := by
  intro i j a b ij ha hb empty
  have choose : ∃ u : Fin 3, a≠u.val ∧ b≠u.val := by
    by_cases p : a≠0 ∧ b≠0
    · exact ⟨0,p⟩
    by_cases q : a≠1 ∧ b≠1
    · exact ⟨1,q⟩
    exact ⟨2,by change a≠2 ∧ b≠2;omega⟩
  obtain ⟨u,na,nb⟩ := choose
  have test : ∀ v : Fin 3, SameSymbol v.val < 3^9 ∧ ∀ k : Col, digit (SameSymbol v.val) k=v.val :=
    by decide +kernel
  obtain ⟨val,d⟩ := test u
  let x := SameSymbol u.val
  have g : Good 9 (x::cs) := by
    intro y hy
    rcases List.mem_cons.mp hy with h|h
    · rw [h];exact val
    · exact hg _ h
  have c : Covers 9 4 (x::cs) := fun y h => hit_mono (hc y h) (fun _ r => List.mem_cons_of_mem _ r)
  have e : overlap (x::cs) i j a b = 0 := by
    unfold overlap at empty ⊢
    rw [total_cons,empty]
    simp [on,x,d,Ne.symm na]
  have ans := all_pairs stop g (by simp [len]) c i j a b ij ha hb e
  unfold group at ans ⊢
  rw [total_cons,total_cons] at ans
  simpa only [on,x,d,if_neg (Ne.symm na),if_neg (Ne.symm nb),Nat.zero_add] using ans

theorem lower15_via18 (r13 : R13Reduced) (r14 : R14) (r16 : TwoSlice 1)
    (r17 : R17) (stop : NoMix 8 7) : LowerBound 9 4 15 := by
  apply lower_of_exact (m:=14) (by decide)
  intro cs cg cn cl cc
  have sh : Shape14 cs := ⟨cg,cn,cl⟩
  obtain ⟨minimum,pair,cross⟩ := r13_of_reduced r13 cs sh cc
  have m := four_min_of_slices r14 sh minimum pair cc
  obtain ⟨s,hf⟩ := choose_four cl m
  have hl : Linked cs s := by
    intro i j ij
    obtain ⟨ha,ga⟩ := hf i
    obtain ⟨hb,gb⟩ := hf j
    have z := pair14_of_18 stop cg cl cc i j (s i) (s j) ij ha hb
    have one : overlap cs i j (s i) (s j) ≠ 1 := by
      intro k
      have quota := quota_of_cross m cross ij ha hb ga gb
      obtain ⟨x,hx,_,_,bad⟩ := r16 cs sh m i j (s i) (s j) ij ha hb ga gb k quota
      exact bad (cc x hx)
    omega
  obtain ⟨t,_,J,_,bad⟩ := r17 cs sh m s hf hl (high_row hf hl)
  exact Nat.not_lt_of_ge (capacity_bound cc (block_good s t J)) bad
#check lower15_via18
#print axioms lower15_via18
end K3
