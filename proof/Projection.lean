import Swap
import Mixtures
import Reduction
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3

theorem two_front (i j : Col) (ij : i≠j) (cs : List Nat)
    (hg : Good 9 cs) (hc : Covers 9 4 cs) (a b : Nat) :
    ∃ ds, Good 9 ds ∧ Covers 9 4 ds ∧ ds.length=cs.length ∧
      group ds 8 a=group cs i a ∧ group ds 7 b=group cs j b ∧
      overlap ds 8 7 a b=overlap cs i j a b := by
  let f := exch 8 i
  let g := exch 7 (f j)
  let ds := (cs.map (rename f)).map (rename g)
  have ok : Good 9 (cs.map (rename f)) := by
    intro x h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact renamed_bound _ _
  have k : Good 9 ds := by
    intro x h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact renamed_bound _ _
  have d8 : f (g 8) = i := by
    have ext : ∀ u v : Col, u≠v → exch 8 u (exch 7 (exch 8 u v) 8) = u := by decide +kernel
    exact ext i j ij
  have d7 : f (g 7) = j := by
    unfold g exch
    simp only [if_true]
    exact exchTwice 8 i j
  refine ⟨ds,k,cover_swap ok (cover_swap hg hc 8 i) 7 (f j),by simp [ds],?_⟩
  simp only [ds,group,overlap,total,List.map_map,Function.comp_def,on,digit_rename,d8,d7]
  simp

theorem front_pair {h l : Nat} (stop : NoMix h l) {cs : List Nat} (hg : Good 9 cs)
    (n : cs.length=h+l) (hc : Covers 9 4 cs) (a b : Nat) (ha : a<3) (hb : b<3)
    (empty : overlap cs 8 7 a b=0) : h+1 ≤ group cs 8 a + group cs 7 b := by
  let bs := trim 7 b (trim 8 a (uniform 5 cs))
  have cov : mixedCover 7 bs := cover_trim (cover_trim (cover_uniform hc) a ha) b hb
  have low (c : Nat) (mem : c ∈ cs) : c/3^8 = digit c 8 := by
    have g := hg c mem
    have k : c/3^8<3 := Nat.div_lt_of_lt_mul (show c < 3^8*3 by exact g)
    exact (Nat.mod_eq_of_lt k).symm
  have low2 (c : Nat) : c%3^8/3^7 = digit c 7 := Nat.mod_mul_right_div_self c (3^7) 3
  have sep (c : Nat) (mem : c ∈ cs) : digit c 8=a → digit c 7≠b := by
    intro p q
    have t := term_le_total mem (fun c => on c 8 a * on c 7 b)
    unfold overlap at empty
    rw [empty] at t
    simp [on,p,q] at t
  have cap : Caps 3 4 bs := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hq
    dsimp only
    rw [low c mem, low2]
    have k := sep c mem
    split <;> split <;> omega
  have count : strong bs = group cs 8 a + group cs 7 b := by
    unfold group
    rw [← total_add]
    unfold strong bs trim uniform total
    simp only [List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro c mem
    dsimp only
    rw [low c mem,low2]
    unfold on
    by_cases hit : digit c 8=a
    · simp [hit,sep c mem hit]
    · by_cases hit2 : digit c 7=b <;> simp [hit,hit2]
  have neg : ¬ strong bs ≤ h := fun k =>
    weak_mix stop bs (proper_trim _ _ _) cap (by simp [bs,trim,uniform,n]) k cov
  omega

theorem all_pairs {h l : Nat} (stop : NoMix h l) {cs : List Nat} (hg : Good 9 cs)
    (n : cs.length=h+l) (hc : Covers 9 4 cs) : PairFloor cs (h+1) := by
  intro i j a b ij ha hb empty
  obtain ⟨ds,g,c,len,x,y,q⟩ := two_front i j ij cs hg hc a b
  have k := front_pair stop g (len.trans n) c a b ha hb (q.trans empty)
  rwa [x,y] at k

#check all_pairs
#print axioms all_pairs
end K3
