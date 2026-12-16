import Groups
import Volume
import Extension
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3
def strong (bs : Mixed) := total bs (fun b => if b.2=4 then 1 else 0)

def NoMix (h l : Nat) := ∀ bs, Proper 7 bs → Caps 3 4 bs →
  bs.length = h+l → strong bs=h → ¬ mixedCover 7 bs

def dom (bs ds : Mixed) := ∀ b ∈ bs, ∃ d ∈ ds, d.1=b.1 ∧ b.2 ≤ d.2

theorem enlarge (bs : Mixed) (hp : Proper 7 bs) (hc : Caps 3 4 bs)
    (h : Nat) (s : strong bs ≤ h) (lim : h ≤ bs.length) :
    ∃ ds, Proper 7 ds ∧ Caps 3 4 ds ∧ ds.length=bs.length ∧ strong ds=h ∧ dom bs ds := by
  induction bs generalizing h with
  | nil =>
    have z : h=0 := by simpa using lim
    exact ⟨[],hp,hc,rfl,z.symm,by simp [dom]⟩
  | cons a bs ih =>
    have pp : Proper 7 bs := fun b hb => hp b (List.mem_cons_of_mem _ hb)
    have cp : Caps 3 4 bs := fun b hb => hc b (List.mem_cons_of_mem _ hb)
    have a1 := hp a (by simp)
    have a2 := hc a (by simp)
    have ss : strong (a::bs) = (if a.2=4 then 1 else 0) + strong bs := by simp [strong]
    have ext (b : Nat) (g : a.2 ≤ b) (k : b ≤ 4) (t : Nat)
        (ts : strong bs ≤ t) (tl : t ≤ bs.length) (size : (if b=4 then 1 else 0)+t=h) :
        ∃ ds, Proper 7 ds ∧ Caps 3 4 ds ∧ ds.length=(a::bs).length ∧ strong ds=h ∧ dom (a::bs) ds := by
      obtain ⟨ds,dg,dc,dl,dn,de⟩ := ih pp cp t ts tl
      refine ⟨(a.1,b)::ds,?_,?_,by simp [dl],?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact a1
        · exact dg _ hr
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · dsimp only;omega
        · exact dc _ hr
      · unfold strong at dn ⊢
        rw [total_cons,dn]
        exact size
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨_,List.mem_cons_self,rfl,g⟩
        · obtain ⟨u,hv,e,m⟩ := de _ hr
          exact ⟨u,List.mem_cons_of_mem _ hv,e,m⟩
    rw [List.length_cons] at lim
    by_cases k : strong bs < h
    · apply ext 4 a2.2 (Nat.le_refl _) (h-1) (by omega) (by omega)
      simp;omega
    · have t : a.2=3 := by
        split at ss <;> omega
      exact ext 3 (by omega) (by decide) h (by split at ss <;> omega)
        (by have bound : strong bs ≤ bs.length := by
              unfold strong
              have k := total_le bs (fun b => if b.2=4 then 1 else 0) (fun _ => 1)
                (by intro b _;dsimp only; split <;> decide)
              simpa only [total_const,Nat.mul_one] using k
            omega) (by simp)

theorem weak_mix {h l : Nat} (stop : NoMix h l) (bs : Mixed)
    (hp : Proper 7 bs) (hc : Caps 3 4 bs)
    (len : bs.length=h+l) (s : strong bs≤h) : ¬mixedCover 7 bs := by
  obtain ⟨ds,dg,dc,dl,dn,de⟩ := enlarge bs hp hc h s (by omega)
  intro hcover
  apply stop ds dg dc (dl.trans len) dn
  intro x hx
  obtain ⟨b,mb,k⟩ := hcover x hx
  obtain ⟨d,md,e,f⟩ := de b mb
  exact ⟨d,md,by rw [e]; omega⟩

def uniform (t : Nat) (cs : List Nat) : Mixed := cs.map (fun c => (c,t))
theorem cover_uniform {n r : Nat} {cs : List Nat} (h : Covers n r cs) :
    mixedCover n (uniform (r+1) cs) := by
  intro x hx
  obtain ⟨a,h,k⟩ := h _ hx
  exact ⟨_,List.mem_map_of_mem h,Nat.lt_succ_of_le k⟩

theorem min_high {cs : List Nat} (n : cs.length=17) :
    ∃ a<3, group cs 7 a ≤ 5 := by
  have l := sum_groups cs 7
  by_cases x : group cs 7 0 ≤5
  · exact ⟨0,by decide,x⟩
  by_cases y : group cs 7 1 ≤5
  · exact ⟨1,by decide,y⟩
  exact ⟨2,by decide,by omega⟩

theorem lower83 (stop : NoMix 7 10) : LowerBound 8 3 18 := by
  apply lower_of_exact (m:=17) (by decide)
  intro cs hg _ n cover
  obtain ⟨a,ha,small⟩ := min_high n
  let bs := trim 7 a (uniform 4 cs)
  have cov : mixedCover 7 bs := cover_trim (cover_uniform cover) a ha
  have caps : Caps 3 4 bs := by
    intro p hp
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hp
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
    dsimp only; split <;> decide
  have gs : strong bs = group cs 7 a := by
    unfold bs trim uniform strong group total
    rw [List.map_map,List.map_map]
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    intro c hc
    have t := hg c hc
    rw [Nat.pow_succ] at t
    have k : c/3^7<3 := Nat.div_lt_of_lt_mul t
    change (if (if c/3^7=a then 4 else 4-1) = (4:Nat) then 1 else 0) =
      (if c/3^7%3=a then 1 else 0)
    rw [Nat.mod_eq_of_lt k];split <;> decide
  exact weak_mix stop bs (proper_trim _ _ _) caps (by simp [bs,trim,uniform,n])
    (by omega) cov

#check lower83
#print axioms lower83
end K3
