import Hamming
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3
theorem count_subset {s t : List Nat} (ns : s.Nodup) (st : s ⊆ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp (st (by simp : a ∈ a::s))
    obtain ⟨ha,ns⟩ := List.nodup_cons.mp ns
    have k : s ⊆ u ++ v := by
      intro b hb
      have h := st (List.mem_cons_of_mem _ hb)
      rw [List.mem_append,List.mem_cons] at h
      rcases h with g|rfl|g
      · exact List.mem_append.mpr (Or.inl g)
      · exact False.elim (ha hb)
      · exact List.mem_append.mpr (Or.inr g)
    have := ih ns k
    simp only [List.length_append,List.length_cons] at this ⊢
    omega

theorem thin (xs : List Nat) :
    ∃ ys : List Nat, ys.Nodup ∧ ys ⊆ xs ∧ xs ⊆ ys ∧ ys.length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨[],by simp,by simp,by simp,Nat.le_refl _⟩
  | cons a xs ih =>
    obtain ⟨ys,hn,hy,hx,k⟩ := ih
    by_cases h : a ∈ ys
    · refine ⟨ys,hn,List.subset_cons_of_subset _ hy,?_,by simp;omega⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|g
      · exact h
      · exact hx g
    · refine ⟨a::ys,List.nodup_cons.mpr ⟨h,hn⟩,?_,?_,by simpa using k⟩
      · intro b hb
        exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right fun m => hy m)
      · intro b hb
        exact List.mem_cons.mpr ((List.mem_cons.mp hb).imp_right fun m => hx m)

theorem extend_good {n : Nat} (target : Nat) (room : target ≤ 3^n)
    (xs : List Nat) (hg : Good n xs) (k : xs.length ≤ target) :
    ∃ ys : List Nat, Good n ys ∧ ys.Nodup ∧ xs ⊆ ys ∧ ys.length = target := by
  obtain ⟨as,hn,ha,hx,hl⟩ := thin xs
  have ga : Good n as := fun a h => hg a (ha h)
  have pad (d : Nat) (ys : List Nat) (yn : ys.Nodup) (yg : Good n ys)
      (h : ys.length + d = target) :
      ∃ zs : List Nat, Good n zs ∧ zs.Nodup ∧ ys ⊆ zs ∧ zs.length=target := by
    induction d generalizing ys with
    | zero => exact ⟨ys,yg,yn,fun _ ha => ha,by omega⟩
    | succ d ih =>
      have missing : ∃ a < 3^n, a ∉ ys := by
        apply Classical.byContradiction
        intro no
        have sub : List.range (3^n) ⊆ ys := by
          intro a h
          exact Classical.byContradiction fun g => no ⟨a,List.mem_range.mp h,g⟩
        have := count_subset List.nodup_range sub
        rw [List.length_range] at this
        omega
      obtain ⟨a,ga,na⟩ := missing
      have g : Good n (a::ys) := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hk
        · exact ga
        · exact yg b hk
      obtain ⟨zs,zg,zn,yz,t⟩ := ih (a::ys) (List.nodup_cons.mpr ⟨na,yn⟩) g (by simp;omega)
      exact ⟨zs,zg,zn,fun _ hy => yz (List.mem_cons_of_mem _ hy),t⟩
  obtain ⟨zs,zg,zn,az,t⟩ := pad (target-as.length) as hn ga (by omega)
  exact ⟨zs,zg,zn,fun _ hy => az (hx hy),t⟩

theorem lower_of_exact {n r m : Nat} (room : m ≤ 3^n)
    (no : ∀ ys : List Nat, Good n ys → ys.Nodup → ys.length=m → ¬ Covers n r ys) :
    LowerBound n r (m+1) := by
  intro xs hg hc
  by_cases h : m+1 ≤ xs.length
  · exact h
  obtain ⟨ys,yg,yn,xy,ylen⟩ := extend_good m room xs hg (by omega)
  apply False.elim
  apply no ys yg yn ylen
  intro x hx
  obtain ⟨a,ha,k⟩ := hc x hx
  exact ⟨a,xy ha,k⟩

#print axioms lower_of_exact
end K3
