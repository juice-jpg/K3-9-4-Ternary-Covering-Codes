import TenOrder
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.TenGraph
open K3.Ten K3.Double
variable {xs : List Nat} {i j : Col} {a b c d t : Nat} {is : List Col}

theorem locals (B : Data xs) (i : Col) :
    ∃ a b : Nat, Short xs i a b := by
  have m := min_three_ten B
  have h := sum_groups xs i
  have s := B.len
  have m0 := m i 0 (by decide)
  have m1 := m i 1 (by decide)
  have m2 := m i 2 (by decide)
  by_cases y : group xs i 0=3
  · by_cases z : group xs i 1=3
    · exact ⟨0,1,by constructor <;> first | decide | assumption⟩
    · exact ⟨0,2,by constructor <;> omega⟩
  · exact ⟨1,2,by constructor <;> omega⟩

def Small (xs : List Nat) (i : Col) (a : Nat) := a<3 ∧ group xs i a=3
theorem Short.left (A : Short xs i a b) : Small xs i a := ⟨A.va,A.ga⟩
theorem Short.right (A : Short xs i a b) : Small xs i b := ⟨A.vb,A.gb⟩
def Clique (xs : List Nat) (is : List Col) : Prop :=
  ∀ k ∈ is, ∀ l ∈ is, k≠l → ∀ u v, Small xs k u → Small xs l v → 0<overlap xs k l u v
def four (xs : List Nat) (i j : Col) (a b c d : Nat) :=
  overlap xs i j a c+overlap xs i j a d+overlap xs i j b c+overlap xs i j b d

theorem orient (A : Short xs i a b) (B : Short xs j c d)
    (ac : 0<overlap xs i j a c) (ad : 0<overlap xs i j a d)
    (bc : 0<overlap xs i j b c) (bd : 0<overlap xs i j b d)
    (sum : four xs i j a b c d ≤ 5) :
    ∃ u v w z, Short xs i u v ∧ Short xs j w z ∧
     overlap xs i j u w=1 ∧ overlap xs i j v w=1 ∧
     overlap xs i j v z=1 ∧ overlap xs i j u z+3=four xs i j a b c d := by
  unfold four at *
  by_cases k : 1<overlap xs i j a c
  · exact ⟨a,b,d,c,A,B.rev,by omega,by omega,by omega,by omega⟩
  by_cases h : 1<overlap xs i j b c
  · exact ⟨b,a,d,c,A.rev,B.rev,by omega,by omega,by omega,by omega⟩
  by_cases e : 1<overlap xs i j b d
  · exact ⟨b,a,c,d,A.rev,B,by omega,by omega,by omega,by omega⟩
  exact ⟨a,b,c,d,A,B,by omega,by omega,by omega,by omega⟩

def afterTwo (is : List Col) (i j : Col) := (is.erase i).erase j
theorem mem_after (nd : is.Nodup) (i j k : Col) :
    k ∈ afterTwo is i j ↔ k≠j ∧ k≠i ∧ k ∈ is := by
  rw [afterTwo,(nd.erase i).mem_erase_iff,nd.mem_erase_iff]
theorem len_after (hi : i ∈ is) (hj : j ∈ is) (ij : i≠j) :
    (afterTwo is i j).length=is.length-2 := by
  rw [afterTwo,List.length_erase_of_mem ((List.mem_erase_of_ne ij.symm).mpr hj),
    List.length_erase_of_mem hi]
  omega

theorem anchorBound (D : Data xs) (nd : is.Nodup) (C : Clique xs is)
    (hi : i ∈ is) (hj : j ∈ is) (ij : i≠j)
    (A : Short xs i a b) (B : Short xs j c d)
    (sum : four xs i j a b c d ≤ 5) :
    is.length ≤ 8 ∧ (four xs i j a b c d = 4 → is.length ≤ 6) := by
  have c0 := C i hi j hj ij
  have ac := c0 a c A.left B.left
  have ad := c0 a d A.left B.right
  have bc := c0 b c A.right B.left
  have bd := c0 b d A.right B.right
  obtain ⟨u,v,w,z,U,W,uw,vw,vz,sz⟩ := orient A B ac ad bc bd sum
  let t := overlap xs i j u z
  have sm : t=1 ∨ t=2 := by
    have lo := c0 u z U.left W.right
    unfold t
    omega
  obtain ⟨ys,perm,fst,snd⟩ := canonical U W uw (show overlap xs i j u z=t by rfl) vw vz sm
  have H (k : Col) : ∃ ab : Nat × Nat, Short xs k ab.1 ab.2 := by
    obtain ⟨s,t,L⟩ := locals D k
    exact ⟨(s,t),L⟩
  let lo (k : Col) := (Classical.choose (H k)).1
  let hi' (k : Col) := (Classical.choose (H k)).2
  have G (k : Col) : Short xs k (lo k) (hi' k) := Classical.choose_spec (H k)
  let f (k : Col) := V ys k (lo k) (hi' k)
  let ks := afterTwo is i j
  let vs := ks.map f
  have mem (k : Col) (m : k ∈ ks) : k≠j ∧ k≠i ∧ k ∈ is := (mem_after nd i j k).mp m
  have tag {r k : Col} (rmem : r ∈ is) (kmem : k ∈ is) (rk : r≠k)
      {l h : Nat} (R : Short xs r l h) : adj (V ys r l h) (f k)=true := by
    have x := C r rmem k kmem rk
    exact adjacent perm (x _ _ R.left (G k).left) (x _ _ R.left (G k).right)
      (x _ _ R.right (G k).left) (x _ _ R.right (G k).right)
  have all : ∀ x ∈ vs, ok x := by
    intro x xm
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp xm
    exact (G k).okPerm D.len perm
  have F : ∀ x ∈ vs, adj base x=true := by
    intro x xm
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp xm
    rw [← fst]
    exact tag hi (mem k km).2.2 (mem k km).2.1.symm U
  have J : ∀ x ∈ vs, adj (target t) x=true := by
    intro x xm
    obtain ⟨k,km,rfl⟩ := List.mem_map.mp xm
    rw [← snd]
    exact tag hj (mem k km).2.2 (mem k km).1.symm W
  have pair : vs.Pairwise (fun a b => adj a b=true) := by
    apply List.pairwise_map.mpr
    have kn : ks.Nodup := (nd.erase i).erase j
    exact List.Pairwise.imp_of_mem (fun {r k} rm km rk =>
      tag (mem r rm).2.2 (mem k km).2.2 rk (G r)) kn
  have vl : vs.length = is.length-2 := (List.length_map _).trans (len_after hi hj ij)
  change t+3=four xs i j a b c d at sz
  rcases sm with o|o
  · rw [o] at J
    have val : vs.length ≤ 4 := paint_bound paint4valid vs all F J pair
    omega
  · rw [o] at J
    have val : vs.length ≤ 6 := paint_bound paint6valid vs all F J pair
    omega
#print axioms anchorBound
end K3.TenGraph
