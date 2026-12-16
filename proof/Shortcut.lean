import Reduction
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3
/- Three disjoint three-place blocks. One avoids the two protected
   columns; write a fresh arbitrary ternary word in it, other digits
   avoiding both forbidden symbols. -/
def probes (l u : Nat) : List Nat :=
  (List.range 14).map (fun z => (9841 - 13*27^l)*u + z*27^l)
theorem sample : ∀ l u : Fin 3,
    (probes l.val u.val).length=14 ∧ (probes l.val u.val).Nodup ∧
    (∀ c ∈ probes l.val u.val, c < 3^9) ∧
    ∀ i : Col, i.val/3 ≠ l.val → ∀ c ∈ probes l.val u.val, digit c i=u.val := by
  decide +kernel
theorem third (x y : Nat) : ∃ a : Fin 3, x ≠ a.val ∧ y ≠ a.val := by
  by_cases p : x≠0 ∧ y≠0
  · exact ⟨0,p⟩
  by_cases q : x≠1 ∧ y≠1
  · exact ⟨1,q⟩
  exact ⟨2,by change x≠2 ∧ y≠2;omega⟩
theorem fresh {cs : List Nat} (len : cs.length = 13) (i j : Col) (a b : Nat) :
    ∃ c < 3^9, c ∉ cs ∧ digit c i ≠ a ∧ digit c j ≠ b := by
  obtain ⟨l,hi,hj⟩ := third (i.val/3) (j.val/3)
  obtain ⟨u,ha,hb⟩ := third a b
  obtain ⟨n,nd,g,k⟩ := sample l u
  apply Classical.byContradiction
  intro no
  have sub : probes l.val u.val ⊆ cs := by
    intro c hc
    have e := k i hi c hc
    have f := k j hj c hc
    exact Classical.byContradiction fun h => no ⟨c,g c hc,h,by omega,by omega⟩
  have le := count_subset nd sub
  omega
#print axioms fresh
end K3
namespace K3

def PairTwo (cs : List Nat) : Prop :=
  ∀ (i j : Col) (a b : Nat), i≠j → a<3 → b<3 →
    group cs i a=4 → group cs j b=4 → 2 ≤ overlap cs i j a b

/- Padding while leaving two symbol groups unchanged. -/
theorem lift_fourteen (r13 : R13) (r14 : R14) (r15 : TwoSlice 0) (r16 : TwoSlice 1)
    (cs : List Nat) (cg : Good 9 cs) (cn : cs.Nodup) (len : cs.length = 13)
    (cc : Covers 9 4 cs) : MinGroup cs 4 ∧ PairTwo cs := by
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
  constructor
  · intro i a ha
    obtain ⟨ds,dshape,dc,k,_⟩ := extra i i a a
    obtain ⟨m,p,_⟩ := r13 _ dshape dc
    rw [← k]
    exact four_min_of_slices r14 dshape m p dc i a ha
  · intro i j a b ij ha hb ga gb
    obtain ⟨ds,dshape,dc,u,v,o⟩ := extra i j a b
    obtain ⟨m,p,cross⟩ := r13 _ dshape dc
    have g := four_min_of_slices r14 dshape m p dc
    have da := u.trans ga
    have db := v.trans gb
    have q := quota_of_cross g cross ij ha hb da db
    have no (t : Nat) (r : TwoSlice t) : overlap ds i j a b ≠ t := by
      intro k
      obtain ⟨x,hx,_,_,hole⟩ := r ds dshape g i j a b ij ha hb da db k q
      exact hole (dc x hx)
    have no0 := no 0 r15
    have no1 := no 1 r16
    omega

theorem pick_two {cs : List Nat} (len : cs.length=13) (m : MinGroup cs 4)
    (i : Col) : ∃ a b, a<3 ∧ b<3 ∧ a≠b ∧ group cs i a=4 ∧ group cs i b=4 := by
  have t := sum_groups cs i
  have a := m i 0 (by decide)
  have b := m i 1 (by decide)
  have c := m i 2 (by decide)
  by_cases x : group cs i 0 = 4
  · by_cases y : group cs i 1 = 4
    · exact ⟨0,1,by decide,by decide,by decide,x,y⟩
    · exact ⟨0,2,by decide,by decide,by decide,x,by omega⟩
  · exact ⟨1,2,by decide,by decide,by decide,by omega,by omega⟩

theorem tight {cs : List Nat} {f g : Nat → Nat} (le : ∀ c, f c ≤ g c)
    (same : total cs f = total cs g) : ∀ c ∈ cs, f c=g c := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
    rw [total_cons,total_cons] at same
    have la := le a
    have lt := total_le cs f g (fun c _ => le c)
    intro c hc
    rcases List.mem_cons.mp hc with rfl|h
    · omega
    · exact ih (by omega) c h

def inPair (i : Col) (a b c : Nat) := on c i a + on c i b

theorem saturate {cs : List Nat} (p : PairTwo cs)
    {i j : Col} {a b d : Nat} (ij : i≠j) (ha : a<3) (hb : b<3) (hd : d<3)
    (ab : a≠b) (ga : group cs i a=4) (gb : group cs i b=4) (gd : group cs j d=4) :
    overlap cs j i d a=2 ∧
    ∀ c ∈ cs, digit c j=d → inPair i a b c = 1 := by
  have f := p j i d a (Ne.symm ij) hd ha gd ga
  have g := p j i d b (Ne.symm ij) hd hb gd gb
  let u (c : Nat) := on c j d * on c i a + on c j d * on c i b
  let v (c : Nat) := on c j d
  have small (c : Nat) : u c ≤ v c := by
    unfold u v on
    split <;> split <;> split <;> simp_all only [Nat.zero_mul,Nat.one_mul,Nat.add_zero,Nat.zero_add] <;> omega
  have k := total_le cs u v (fun c _ => small c)
  have h : total cs u = overlap cs j i d a + overlap cs j i d b := by
    unfold u overlap
    rw [total_add]
  have o : total cs v = 4 := gd
  refine ⟨by omega,?_⟩
  intro c hc hit
  have e := tight (cs:=cs) small (by omega) c hc
  simpa only [u,v,on,hit,if_true,Nat.one_mul,inPair] using e
end K3
namespace K3

theorem finite_degree (r : Nat) : 7*r ≤ r*r + 12 := by
  by_cases h : 7≤r
  · have := Nat.mul_le_mul_right r h
    omega
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega)
    with k|k|k|k|k|k|k <;> rw [k] <;> decide

theorem no_thirteen_geometry {cs : List Nat} (len : cs.length=13)
    (m : MinGroup cs 4) (p : PairTwo cs) : False := by
  obtain ⟨a,b,ha,hb,ab,ga,gb⟩ := pick_two len m 0
  have ht : ∃ x ∈ cs, digit x 0 = a := by
    apply Classical.byContradiction
    intro no
    have none (c : Nat) (h : c ∈ cs) : on c 0 a = 0 := by
      have k : digit c 0 ≠ a := fun y => no ⟨c,h,y⟩
      simp [on,k]
    have k : group cs 0 a = 0 := by
      unfold group
      rw [total_eq _ _ _ none,total_const,Nat.mul_zero]
    omega
  obtain ⟨x,hx,xa⟩ := ht
  let s : Col → Nat := digit x
  let M : Nat → Nat := inPair 0 a b
  have hf : Four cs s := by
    intro i
    by_cases z : i=0
    · subst i
      change digit x 0 < 3 ∧ group cs 0 (digit x 0)=4
      rw [xa]
      exact ⟨ha,ga⟩
    obtain ⟨d,e,hd,he,de,gd,ge⟩ := pick_two len m i
    have t := (saturate p z hd he ha de gd ge ga).2 x hx xa
    change digit x i < 3 ∧ group cs i (digit x i)=4
    unfold inPair on at t
    by_cases y : digit x i = d
    · rw [y]; exact ⟨hd,gd⟩
    have k : digit x i=e := by split at t <;> split at t <;> omega
    rw [k]; exact ⟨he,ge⟩
  have oa (i j : Col) : overlap cs i j (s i) (s j) = if i=j then 4 else 2 := by
    by_cases k : i=j
    · subst j
      rw [overlap_self,(hf i).2,if_pos rfl]
    rw [if_neg k]
    obtain ⟨d,e,hd,he,de,gd,ge⟩ := pick_two len m j
    by_cases q : s j = d
    · rw [q]
      exact (saturate p (Ne.symm k) hd he (hf i).1 de gd ge (hf i).2).1
    · exact (saturate p (Ne.symm k) (hf j).1 hd (hf i).1 q (hf j).2 gd (hf i).2).1
  have sq : total cs (fun c => degree s c*degree s c) = 180 := by
    rw [sum_squares]
    simp only [oa]
    decide +kernel
  have isol (c : Nat) (hc : c ∈ cs) (hm : M c=0) : degree s c=0 := by
    have point (i : Col) : on c i (s i)=0 := by
      by_cases z : i=0
      · subst i
        change on c 0 (digit x 0) = 0
        rw [xa]
        change on c 0 a + on c 0 b = 0 at hm
        omega
      have k : digit c i ≠ s i := by
        intro hit
        have g := (saturate p (Ne.symm z) ha hb (hf i).1 ab ga gb (hf i).2).2 c hc hit
        change inPair 0 a b c = 0 at hm
        omega
      simp [on,k]
    unfold degree
    rw [total_eq _ _ (fun _ => 0) (fun i _ => point i),total_const,Nat.mul_zero]
  let E (c : Nat) := if c=x then 1 else 0
  have per (c : Nat) (hc : c ∈ cs) :
      7 * degree s c + 30 * E c ≤ degree s c * degree s c + 12 * M c := by
    by_cases same : c=x
    · subst c
      have k : degree s x = 9 := by
        simp only [degree,s,on,if_true,total_const]
        rfl
      have u : 1 ≤ M x := by simp [M,inPair,on,xa]
      have ex : E x = 1 := by simp [E]
      rw [k,ex]
      omega
    have ec : E c=0 := by simp [E,same]
    rw [ec]
    by_cases hm : M c=0
    · rw [isol c hc hm];simp
    have := finite_degree (degree s c)
    omega
  have z := total_le cs _ _ per
  rw [total_add,total_lmul,total_lmul,total_add,total_lmul,sum_degrees hf,sq] at z
  have mass : total cs M=8 := by
    unfold M inPair
    rw [total_add]
    change group cs 0 a + group cs 0 b = 8
    omega
  have unit := term_le_total hx E
  have ex : E x=1 := by simp [E]
  omega

theorem lower14_of_four_slices (r13 : R13) (r14 : R14)
    (r15 : TwoSlice 0) (r16 : TwoSlice 1) : LowerBound 9 4 14 := by
  apply lower_of_exact (m:=13) (by decide)
  intro cs cg cn len cc
  obtain ⟨m,p⟩ := lift_fourteen r13 r14 r15 r16 cs cg cn len cc
  exact no_thirteen_geometry len m p

#print axioms no_thirteen_geometry
#check lower14_of_four_slices
#print axioms lower14_of_four_slices
end K3
