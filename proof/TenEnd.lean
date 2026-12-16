import TenClique
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.TenGraph
open K3.Ten K3.Double
variable {xs : List Nat} {i j : Col} {a b : Nat} {ks : List Col}

theorem nodup_cols : cols.Nodup := by decide +kernel
theorem all_cols : ∀ i, i ∈ cols := by decide +kernel
theorem two (n : ks.Nodup) (s : 2≤ks.length) :
    ∃ i ∈ ks, ∃ j ∈ ks, i≠j := by
  cases ks with
  | nil => contradiction
  | cons i us =>
    cases us with
    | nil => contradiction
    | cons j vs =>
      exact ⟨i,by simp,j,by simp,fun e => (List.nodup_cons.mp n).1 (by simp [e])⟩

theorem allSmallCross (D : Data xs) : Clique xs cols := by
  intro i im j jm ij a b A B
  by_cases z : 0<overlap xs i j a b
  · exact z
  have zero : overlap xs i j a b=0 := by omega
  have total6 : group xs i a+group xs j b=6 := by rw [A.2,B.2]
  let ks := afterTwo cols i j
  have nd : ks.Nodup := (nodup_cols.erase i).erase j
  have len : ks.length=7 := len_after im jm ij
  have pos (k : Col) (km : k ∈ ks) (l : Col) (lm : l ∈ ks)
      (kl : k≠l) (c : Nat) (sm : Small xs k c) (d : Nat) (hd : d<3) :
      0 < overlap xs k l c d := by
    have u := (mem_after nodup_cols i j k).mp km
    have v := (mem_after nodup_cols i j l).mp lm
    exact prohibit D ij u.2.1 u.1 v.2.1 v.1 kl.symm A.1 B.1 sm.1 hd zero total6
      (by rw [sm.2];have v := atMostFour D l d hd;omega)
  have C : Clique xs ks := by
    intro k km l lm kl c d sm sn
    exact pos k km l lm kl c sm d sn.1
  obtain ⟨k,km,l,lm,kl⟩ := two nd (by omega)
  have exact1 (c : Nat) (sm : Small xs k c) (d : Nat) (hd : d<3) :
      overlap xs k l c d=1 := by
    have T := split_overlaps xs k l c
    rw [sm.2] at T
    have p := pos k km l lm kl c sm
    have e0 := p 0 (by decide)
    have e1 := p 1 (by decide)
    have e2 := p 2 (by decide)
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;> omega
  obtain ⟨c,d,X⟩ := locals D k
  obtain ⟨u,v,Y⟩ := locals D l
  have fourOne : four xs k l c d u v=4 := by
    unfold four
    rw [exact1 c X.left u Y.va,exact1 c X.left v Y.vb,
        exact1 d X.right u Y.va,exact1 d X.right v Y.vb]
  have bad := (anchorBound D nd C km lm kl X Y (by omega)).2 fourOne
  omega
#print axioms allSmallCross
end K3.TenGraph
namespace K3.TenGraph
open K3.Ten K3.Double
variable {xs : List Nat} {i j : Col} {a b c d : Nat}

theorem shared (D : Data xs) (ij : i ≠ j) (A : Short xs i a b) (B : Short xs j c d) :
    group (rest xs i a b) j c=0 ∧ group (rest xs i a b) j d=0 := by
  have sc := group_split xs i j a b c A.ne
  have sd := group_split xs i j a b d A.ne
  rw [B.ga] at sc
  rw [B.gb] at sd
  by_cases k : four xs i j a b c d ≤ 5
  · have bad := (anchorBound D nodup_cols (allSmallCross D)
        (all_cols i) (all_cols j) ij A B k).1
    have size : cols.length=9 := by rfl
    omega
  · unfold four at k
    omega

theorem excluded (hz : group xs j c=0) (x : Nat) (hx : x ∈ xs) : digit x j≠c := by
  intro hc
  have z := (fiber_group xs j c).trans hz
  have m : x ∈ fiber xs j c := List.mem_filter.mpr ⟨hx,decide_eq_true hc⟩
  rw [List.eq_nil_of_length_eq_zero z] at m
  contradiction

theorem common (D : Data xs) (A : Short xs i a b) {x y : Nat}
    (hx : x ∈ rest xs i a b) (hy : y ∈ rest xs i a b) (j : Col) :
    digit x j = digit y j := by
  have lim (t : Nat) : digit t j < 3 := Nat.mod_lt _ (by decide)
  have L := lim x
  have R := lim y
  by_cases h : i=j
  · subst j
    have noX := rmem hx
    have noY := rmem hy
    have u := A.va
    have v := A.vb
    have t := A.ne
    omega
  · obtain ⟨c,d,B⟩ := locals D j
    obtain ⟨p,q⟩ := shared D h A B
    have x1 := excluded p x hx
    have x2 := excluded q x hx
    have y1 := excluded p y hy
    have y2 := excluded q y hy
    have u := B.va
    have v := B.vb
    have t := B.ne
    omega

theorem noTen (D : Data xs) (nd : xs.Nodup) : False := by
  let i : Col := 0
  obtain ⟨a,b,A⟩ := locals D i
  let rs := rest xs i a b
  have s : (fiber xs i a ++ (fiber xs i b ++ rs)).length=xs.length :=
      (sort3_perm A.ne xs i).length_eq
  rw [List.length_append,List.length_append,fiber_group,fiber_group,A.ga,A.gb,D.len] at s
  have rlen : rs.length=4 := by omega
  have nd' : rs.Nodup := nd.sublist List.filter_sublist
  have sub : rs ⊆ xs := fun _ h => (List.mem_filter.mp h).1
  have eq (x : Nat) (hx : x ∈ rs) (y : Nat) (hy : y ∈ rs) : x=y := by
    have lx := D.good x (sub hx)
    have ly := D.good y (sub hy)
    have u : decode 9 x=decode 9 y := by
      rw [decode9 _ lx,decode9 _ ly]
      exact List.map_inj_left.mpr (fun j _ => common D A hx hy j)
    exact (encode_decode 9 x lx).symm.trans ((congrArg encode u).trans (encode_decode 9 y ly))
  have last (us : List Nat) (len : us.length=4) (n : us.Nodup)
      (same : ∀ x ∈ us, ∀ y ∈ us, x=y) : False := by
    cases us with
    | nil => simp at len
    | cons x ts =>
      cases ts with
      | nil => simp at len
      | cons y ys =>
        have w := same x (by simp) y (by simp)
        exact (List.nodup_cons.mp n).1 (by simp [w])
  exact last rs rlen nd' eq
#print axioms noTen
end K3.TenGraph

namespace K3
theorem lower11 : LowerBound 9 4 11 := by
  refine lower_of_exact (m:=10) (by decide) ?_
  intro xs gd nd len cover
  exact TenGraph.noTen ⟨gd,cover,len⟩ nd
#check lower11
#print axioms lower11
end K3
