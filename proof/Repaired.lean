import CrossExtension
import RootBudget
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Bridge
open CrossBridge
variable {cs : List Nat} {i j : Col} {a b : Nat}

/- In the archive, shape 41 uses Cross. Do NOT use an unconditional 3-row
   slice obligation stripped of that premise to justify this route. -/
def R14X : Prop := ∀ cs, Shape14 cs → MinGroup cs 3 → PairFloor cs 8 → Cross cs →
    ∀ (i : Col) (a : Nat), a<3 → group cs i a = 3 →
      ∃ x < 3^9, digit x i = a ∧ ¬ Hit 9 4 cs x

/- Alternate route. No foreign coordinate may contain the whole group.
   This omits all shapes with a positive all-equal count, including 41. -/
def Split (cs : List Nat) (i : Col) (a : Nat) :=
  ∀ j b, i≠j → b<3 → overlap cs i j a b ≤ 2
def R14Split : Prop := ∀ cs, Shape14 cs → MinGroup cs 3 → PairFloor cs 9 →
    ∀ (i : Col) (a : Nat), a<3 → group cs i a = 3 → Split cs i a →
      ∃ x < 3^9, digit x i=a ∧ ¬Hit 9 4 cs x

theorem split_of_nine (s : Shape14 cs) (p : PairFloor cs 9)
    (ha : a<3) (g : group cs i a=3) : Split cs i a := by
  intro j b ij hb
  have len := s.2.2
  have t := split_overlaps cs i j a
  have sm := sum_groups cs j
  have u := p i j a 0 ij ha (by decide)
  have v := p i j a 1 ij ha (by decide)
  have w := p i j a 2 ij ha (by decide)
  have q := Double.part_le cs i j a b
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with e|e|e <;> subst b <;> omega

theorem minimumX (proof : R14X) (s : Shape14 cs) (cov : Covers 9 4 cs)
    (m : MinGroup cs 3) (p : PairFloor cs 8) (cross : Cross cs) : MinGroup cs 4 := by
  intro i a ha
  have h := m i a ha
  by_cases g : group cs i a=3
  · obtain ⟨x,hx,_,bad⟩ := proof cs s m p cross i a ha g
    exact (bad (cov x hx)).elim
  · omega

theorem minimumSplit (proof : R14Split) (s : Shape14 cs) (cov : Covers 9 4 cs)
    (p : PairFloor cs 9) : MinGroup cs 4 := by
  have m := Double.min_of9 s.1 cov p (Nat.le_trans (Nat.le_of_eq s.2.2) (by decide))
  intro i a ha
  have h := m i a ha
  by_cases g : group cs i a=3
  · obtain ⟨x,hx,_,bad⟩ := proof cs s m p i a ha g (split_of_nine s p ha g)
    exact (bad (cov x hx)).elim
  · omega

theorem quota_single (four : FourCheck) (s : Shape14 cs) (cov : Covers 9 4 cs)
    (p : PairFloor cs 9) (m : MinGroup cs 4)
    (ij : i≠j) (ha : a<3) (hb : b<3)
    (ga : group cs i a=4) (gb : group cs j b=4) (h : overlap cs i j a b=1) :
    Quota cs i j a b := by
  intro k d ki kj hd nt
  have D := demand_of_four four s cov ij ki kj ha hb hd nt
  have sm := small D s nt
  have u := p i k a d (Ne.symm ki) ha hd
  have v := p j k b d (Ne.symm kj) hb hd
  have w := m k d hd
  unfold twice at sm ⊢
  omega

def Residue : Prop := ∀ cs, Shape14 cs → Covers 9 4 cs → MinGroup cs 4 ∧ PairTwo cs
theorem residueX (four : FourCheck) (six : SixCheck) (r14 : R14X)
    (r15 : Charges.SliceRoot 0) (r16 : Charges.SliceRoot 1) : Residue := by
  intro cs s cov
  obtain ⟨mn,p,cross⟩ := r13 four six cs s cov
  have m := minimumX r14 s cov mn p cross
  refine ⟨m,?_⟩
  intro i j a b ij ha hb ga gb
  have q := quota_of_cross m cross ij ha hb ga gb
  have no (t : Nat) (r : TwoSlice t) : overlap cs i j a b ≠ t := by
    intro h
    obtain ⟨x,hx,_,_,bad⟩ := r cs s m i j a b ij ha hb ga gb h q
    exact bad (cov x hx)
  have u := no 0 (Charges.slice15 r15)
  have v := no 1 (Charges.slice16 r16)
  omega

theorem residueSplit (stop : NoMix 8 7) (four : FourCheck) (r14 : R14Split)
    (r16 : Charges.SliceRoot 1) : Residue := by
  intro cs s cov
  have p := pair14_of_18 stop s.1 s.2.2 cov
  have m := minimumSplit r14 s cov p
  refine ⟨m,?_⟩
  intro i j a b ij ha hb ga gb
  have u := p i j a b ij ha hb
  by_cases h : overlap cs i j a b=1
  · have q := quota_single four s cov p m ij ha hb ga gb h
    obtain ⟨x,hx,_,_,bad⟩ := Charges.slice16 r16 cs s m i j a b ij ha hb ga gb h q
    exact (bad (cov x hx)).elim
  · omega


theorem reduce13 (res : Residue) : LowerBound 9 4 14 := by
  apply lower_of_exact (m:=13) (by decide)
  intro cs cg cn len cc
  have extra (i j : Col) (a b : Nat) :
      ∃ ds, Shape14 ds ∧ Covers 9 4 ds ∧ group ds i a=group cs i a ∧
        group ds j b=group cs j b ∧ overlap ds i j a b=overlap cs i j a b := by
    obtain ⟨x,hx,f,xa,xb⟩ := fresh len i j a b
    have hg : Good 9 (x::cs) := by
      intro c hc
      rcases List.mem_cons.mp hc with h|h
      · rwa [h]
      · exact cg _ h
    have cover : Covers 9 4 (x::cs) := by
      intro y hy
      exact hit_mono (cc y hy) (fun _ h => List.mem_cons_of_mem _ h)
    refine ⟨x::cs,⟨hg,List.nodup_cons.mpr ⟨f,cn⟩,by simp [len]⟩,cover,?_⟩
    simp [group,overlap,on,xa,xb]


  apply no_thirteen_geometry len
  · intro i a ha
    obtain ⟨ds,s,c,h,_⟩ := extra i i a a
    rw [←h]
    exact (res ds s c).1 i a ha
  · intro i j a b ij ha hb ga gb
    obtain ⟨ds,s,c,f,g,o⟩ := extra i j a b
    rw [←o]
    exact (res ds s c).2 i j a b ij ha hb (f.trans ga) (g.trans gb)
theorem reduce14 (res : Residue) (r17 : R17) : LowerBound 9 4 15 := by
  apply lower_of_exact (m:=14) (by decide)
  intro cs cg cn len cc
  have sh : Shape14 cs := ⟨cg,cn,len⟩
  obtain ⟨m,p⟩ := res cs sh cc
  obtain ⟨s,hf⟩ := choose_four len m
  have hl : Linked cs s :=
    fun i j ij => p i j (s i) (s j) ij (hf i).1 (hf j).1 (hf i).2 (hf j).2
  obtain ⟨t,_,J,_,bad⟩ := r17 cs sh m s hf hl (high_row hf hl)
  exact Nat.not_lt_of_ge (capacity_bound cc (block_good s t J)) bad

theorem lower14X (four : FourCheck) (six : SixCheck) (r14 : R14X)
    (r15 : Charges.SliceRoot 0) (r16 : Charges.SliceRoot 1) : LowerBound 9 4 14 :=
  reduce13 (residueX four six r14 r15 r16)
theorem lower15X (four : FourCheck) (six : SixCheck) (r14 : R14X)
    (r15 : Charges.SliceRoot 0) (r16 : Charges.SliceRoot 1) (r17 : R17) : LowerBound 9 4 15 :=
  reduce14 (residueX four six r14 r15 r16) r17
theorem lower14Split (stop : NoMix 8 7) (four : FourCheck) (r14 : R14Split)
    (r16 : Charges.SliceRoot 1) : LowerBound 9 4 14 :=
  reduce13 (residueSplit stop four r14 r16)
theorem lower15Split (stop : NoMix 8 7) (four : FourCheck) (r14 : R14Split)
    (r16 : Charges.SliceRoot 1) (r17 : R17) : LowerBound 9 4 15 :=
  reduce14 (residueSplit stop four r14 r16) r17
#check lower14X
#check lower15X
#check lower14Split
#check lower15Split
#print axioms split_of_nine
#print axioms quota_single
#print axioms lower14X
#print axioms lower15X
#print axioms lower14Split
#print axioms lower15Split
end K3.Bridge
