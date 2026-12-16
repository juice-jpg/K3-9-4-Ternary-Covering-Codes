import Ordered
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.Ten
open K3.Nine K3.Ordered
variable {cs : List Nat} {i j k l : Col} {a b c d : Nat}

theorem min_pair (B : Data cs) : PairFloor cs 6 :=
  all_pairs no55 B.good B.len B.covers
theorem min2 (B : Data cs) : MinGroup cs 2 := by
  intro i a ha
  obtain ⟨j,ij⟩ := Double.another i
  have sum := split_overlaps cs i j a
  have s := sum_groups cs j
  have len := B.len
  have local_bound (b : Nat) (hb : b<3) :
      overlap cs i j a b ≤ group cs j b ∧ (overlap cs i j a b=0 → 6≤ group cs i a+group cs j b) :=
    ⟨Double.part_le _ _ _ _ _,min_pair B i j a b ij ha hb⟩
  have u := local_bound 0 (by decide)
  have v := local_bound 1 (by decide)
  have w := local_bound 2 (by decide)
  omega

theorem sliced (B : Data cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3) (o : overlap cs i j a b=0)
    (s : group cs i a + group cs j b=6) :
    let t := twice cs i j k a b c
    1 ≤ t ∧ (t=1 → 5 ≤ group cs k c) ∧ (t=2 → 3 ≤ group cs k c) := by
  have nt : NoTriple cs i j k a b c := by
    intro x hx
    by_cases g : digit x i = a
    · exact Or.inr (Or.inl (disjoint_imp o x hx g))
    · exact Or.inl g
  let bs := take3 cs i j k a b c
  have caps : Caps 2 4 bs := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    have e := CrossBridge.no3 nt x hx
    dsimp only;omega
  have g := limits6 proper3 caps (project3 B.good B.covers ij ki kj ha hb hc)
    (by simp [bs,take3,B.len])
  have cnt := CrossBridge.classify nt
  have t4 : num 4 bs=CrossBridge.number cs (CrossBridge.tally i j k a b c) 2 := by
    simp only [num,bs,take3,CrossBridge.number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  have t3 : num 3 bs=CrossBridge.number cs (CrossBridge.tally i j k a b c) 1 := by
    simp only [num,bs,take3,CrossBridge.number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  rw [t3,t4] at g
  dsimp only at cnt ⊢
  omega

theorem forced (B : Data cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3) (o : overlap cs i j a b=0)
    (s : group cs i a + group cs j b=6) :
    twice cs i j k a b c=2 ∧ 3≤group cs k c := by
  have sum : twice cs i j k a b 0+twice cs i j k a b 1+twice cs i j k a b 2=6 := by
    have u := split_overlaps cs i k a
    have v := split_overlaps cs j k b
    unfold twice;omega
  have loc (r : Nat) (hr:r<3) := And.intro
      (sliced B ij ki kj ha hb hr o s) (Double.disjoint_le o k r)
  have eq := sum_groups cs k
  have len := B.len
  have u := loc 0 (by decide)
  have v := loc 1 (by decide)
  have w := loc 2 (by decide)
  dsimp only at u v w
  rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with e|e|e <;> subst c <;> omega


open K3.Double
theorem no_couple (B : Data cs) (ha : a<3) (g : group cs i a=2)
    (ij : i≠j) (hb : b<3) (both : overlap cs i j a b=2) : False := by
  have f := min_pair B
  have len := B.len
  have tiny := Double.tight f ha g j ij b hb both
  have zero (r : Col) : ∃ u<3, overlap cs i r a u=0 := by
    have t := split_overlaps cs i r a
    rcases (show overlap cs i r a 0=0 ∨ overlap cs i r a 1=0 ∨ overlap cs i r a 2=0 by omega) with e|e|e
    · exact ⟨0,by decide,e⟩
    · exact ⟨1,by decide,e⟩
    · exact ⟨2,by decide,e⟩
  obtain ⟨u,hu,z⟩ := zero j
  have size : group cs i a+group cs j u=6 := by
    have t := split_overlaps cs i j a
    have s := sum_groups cs j
    have p := f i j a 0 ij ha (by decide)
    have q := f i j a 1 ij ha (by decide)
    have r := f i j a 2 ij ha (by decide)
    have m := min2 B j b hb
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with x|x|x <;> subst b <;>
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with y|y|y <;> subst u <;> omega
  obtain ⟨k,ki,kj⟩ := third_col i j
  obtain ⟨v,hv,w⟩ := zero k
  have bound (c : Nat) (hc : c<3) := (forced B ij ki kj ha hu hc z size).2
  have sz : group cs i a+group cs k v=6 := by
    have p := bound 0 (by decide)
    have q := bound 1 (by decide)
    have r := bound 2 (by decide)
    have t := sum_groups cs k
    have m := f i k a v (Ne.symm ki) ha hv w
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with x|x|x <;> subst v <;> omega
  have u := (forced B (Ne.symm ki) (Ne.symm ij) (Ne.symm kj) ha hv hb w sz).2
  omega

theorem min_three_ten (B : Data cs) : MinGroup cs 3 := by
  have no : ∀ i a, a<3 → group cs i a=2 →
      ∀ j, i≠j → ∀ b, b<3 → overlap cs i j a b=2 → False := by
    intro i a ha g j ij b hb both
    exact no_couple B ha g ij hb both
  have floor := min_pair B
  have len : cs.length≤6+6 := by rw [B.len];decide
  intro i a ha
  have m := min2 B i a ha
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
    exact (no_separated_pair B.good B.covers floor len ha g chosen sep).elim
  · omega

theorem atMostFour (B : Data cs) (i : Col) (a : Nat) (ha : a<3) :
    group cs i a ≤ 4 := by
  have h := min_three_ten B
  have p := h i 0 (by decide)
  have q := h i 1 (by decide)
  have r := h i 2 (by decide)
  have s := sum_groups cs i
  have v := B.len
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with x|x|x <;> subst a <;> omega
#print axioms min_three_ten
#print axioms atMostFour


theorem prohibit (B : Data cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (li : l≠i) (lj : l≠j) (lk : l≠k) (ha : a<3) (hb : b<3) (hc : c<3) (hd : d<3)
    (o : overlap cs i j a b=0) (s : group cs i a+group cs j b=6)
    (small : group cs k c+group cs l d ≤ 7) : 0 < overlap cs k l c d := by
  by_cases q : overlap cs k l c d=0
  · let bs := take4 cs i j k l a b c d
    let hits := CrossBridge.increment (CrossBridge.tally i j k a b c) l d
    let both (x : Nat) := (on x i a * on x k c + on x j b * on x k c) +
                          (on x i a * on x l d + on x j b * on x l d)
    have cells (x : Nat) (mem : x ∈ cs) :
        hits x ≤ 2 ∧ (if hits x=2 then 1 else 0) = both x ∧
        (if hits x=1 then 1 else 0)+2*both x=hits x := by
      have u := disjoint_imp o x mem
      have v := disjoint_imp q x mem
      dsimp only [hits,CrossBridge.increment,CrossBridge.tally,both,on]
      split <;> split <;> split <;> split <;> first | decide | omega
    have sumHit : total cs hits ≤ 13 := by
      unfold hits CrossBridge.increment CrossBridge.tally
      simp only [total_add]
      change group cs i a + group cs j b + group cs k c + group cs l d ≤ 13
      omega
    have sumBoth : total cs both = 4 := by
      have first := (forced B ij ki kj ha hb hc o s).1
      have second := (forced B ij li lj ha hb hd o s).1
      unfold twice at first second
      unfold both
      simp only [total_add]
      change overlap cs i k a c + overlap cs j k b c +
          (overlap cs i l a d + overlap cs j l b d)=4
      omega
    have count (v : Nat) :
        num (1+v) bs=total cs (fun x => if hits x=v then 1 else 0) := by
      simp only [num,bs,take4,hits,total,List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_inj_left.mpr;intro x _
      split <;> split <;> omega
    have cap : Caps 1 4 bs := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      change 1 ≤ 1+hits x ∧ 1+hits x ≤ 4
      have u := (cells x hx).1;omega
    have zero : num 4 bs=0 := by
      rw [count 3]
      apply Eq.trans _ (show total cs (fun _ => 0)=0 by simp [total_const])
      apply total_eq
      intro x hx
      have v := (cells x hx).1;rw [if_neg (by omega)]
    have two : num 3 bs=4 := by
      rw [count 2,←sumBoth]
      apply total_eq;intro x hx;exact (cells x hx).2.1
    have one : num 2 bs+2*total cs both=total cs hits := by
      rw [count 1,←total_lmul,←total_add]
      apply total_eq;intro x hx;exact (cells x hx).2.2
    have imposs := limits5 proper4 cap (project4 B.good B.covers ij ki kj li lj lk ha hb hc hd)
      (by simp [bs,take4,B.len]) zero two
    change num 2 bs=6 at imposs
    rw [sumBoth,imposs] at one
    omega
  · omega
#print axioms prohibit
end K3.Ten
