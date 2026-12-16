import TwelveSix
import TwelveCheck12
import TwelveCheck22
import TwelveCheck32
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
open K3.Nine K3.Ten K3.Ordered K3.CrossBridge
variable {bs : Mixed}
theorem mixedSix (pr : Proper 6 bs) (caps : Caps 2 4 bs) (cv : mixedCover 6 bs)
    (n : bs.length=12) (r : num 4 bs≤3) : demand (num 4 bs) ≤ num 3 bs+2*num 4 bs := by
  rcases (show num 4 bs=0 ∨ num 4 bs=1 ∨ num 4 bs=2 ∨ num 4 bs=3 by omega) with e|e|e|e
  · rw [e]; exact blocked e.symm (by decide) Q0.passed pr caps cv n
  · rw [e]; exact blocked e.symm (by decide) Q1.passed pr caps cv n
  · rw [e]; exact blocked e.symm (by decide) Q2.passed pr caps cv n
  · rw [e]; exact blocked e.symm (by decide) Q3.passed pr caps cv n

structure Context (cs : List Nat) : Prop where
  good : Good 9 cs
  cover : Covers 9 4 cs
  len : cs.length=12
  unique : cs.Nodup

variable {cs : List Nat} {i j k : Col} {a b c : Nat}
theorem triple (B : Context cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3)
    (none : NoTriple cs i j k a b c) (small : twice cs i j k a b c≤3) :
    demand (twice cs i j k a b c) ≤ group cs i a + group cs j b + group cs k c := by
  let xs := take3 cs i j k a b c
  have caps : Caps 2 4 xs := by
    intro t h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    have e := CrossBridge.no3 none x m
    dsimp only;omega
  have t4 : num 4 xs=number cs (CrossBridge.tally i j k a b c) 2 := by
    simp only [num,xs,take3,number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  have t3 : num 3 xs=number cs (CrossBridge.tally i j k a b c) 1 := by
    simp only [num,xs,take3,number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  obtain ⟨u,w⟩ := classify none
  have v := mixedSix (bs:=xs) proper3 caps (project3 B.good B.cover ij ki kj ha hb hc)
      (by simp [xs,take3,B.len]) (by omega)
  rw [t4,u] at v
  omega

theorem eight (B : Context cs) : PairFloor cs 8 := by
  intro i j a b ij ha hb dis
  obtain ⟨k,ki,kj⟩ := Double.third_col i j
  have e (c : Nat) (hc : c<3) :
      (group cs k c≤3 → 11≤group cs i a+group cs j b+group cs k c) ∧
      (twice cs i j k a b c≤2 → 12≤group cs i a+group cs j b+group cs k c) := by
    have none : NoTriple cs i j k a b c := by
      intro x m
      by_cases h : digit x i=a
      · exact .inr (.inl (disjoint_imp dis x m h))
      · exact .inl h
    have bound := Double.disjoint_le dis k c
    have h := triple B ij ki kj ha hb hc none
    unfold demand at h
    split at h
    · omega
    · split at h <;> omega
  have u := e 0 (by decide)
  have v := e 1 (by decide)
  have w := e 2 (by decide)
  have x := split_overlaps cs i k a
  have y := split_overlaps cs j k b
  have z := sum_groups cs k
  rw [B.len] at z
  unfold twice at u v w
  omega

theorem min3 (B : Context cs) : MinGroup cs 3 := by
  apply Double.min_three B.good B.cover (eight B) (by decide) (by rw [B.len];decide)
  intro i a ha same j ij b hb full
  have w := Double.tight (eight B) ha same j ij b hb full
  have u := split_overlaps cs j i b
  have v : overlap cs j i b a=2 := by
    unfold overlap
    suffices f : (total cs fun x => on x j b*on x i a) =
        (total cs fun x => on x i a*on x j b) from f.trans full
    exact total_eq _ _ _ (fun _ _ => Nat.mul_comm _ _)
  rw [B.len] at w
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega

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

#print axioms mixedSix
#print axioms min3
end K3.OldTwelve
