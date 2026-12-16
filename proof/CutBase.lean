import OneFinal
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldCut
set_option maxHeartbeats 12000000
open K3.OldSheet K3.OldPacket
variable {n v k t i x y r s u m : Nat}
def flag (v i:Nat) := v.testBit (24*i + 23) = true
theorem limb (v i : Nat) : flag v i ↔ half≤cell v i := by
  have t:(cell v i).testBit 23=v.testBit (24*i+23):=by
    change ((v >>> (24*i)) % 2^24).testBit 23=_
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    rfl
  have e:cell v i<16777216:=Nat.mod_lt _ (by decide)
  unfold flag half
  rw [←t,show 23=0+23 from rfl,Nat.testBit_add,Nat.testBit_zero,decide_eq_true_eq]
  rw [show 2^23=8388608 from rfl]
  omega

def signed (v t:Nat) := v + panel (5^6) (half-t)
theorem atLeast (hv:bounded v (half-1)) (hi:i<5^6) (ht:t≤half) :
    flag (signed v t) i ↔ t≤cell v i := by
  have l:half-t<base:=by unfold half base;omega
  have p:bounded (panel (5^6) (half-t)) half:=by
    intro j;rw [dpanel _ _ _ l];split <;> omega
  rw [limb,signed,(OldPacket.block hv p (by decide)).2,dpanel _ _ _ l,if_pos hi];omega
def first := let mask:=panel (5^6) half
             mask ^^^ (mask &&& signed (invoice 0 6) 1)
theorem initial (hx:x<3^6) : flag first (key 6 x) := by
  have g:=keyBound _ _ hx
  have h:flag (panel (5^6) half) (key 6 x):=by
    rw [limb,dpanel _ _ _ (by decide),if_pos g];omega
  obtain ⟨b,l⟩:=mult 6 0 (by decide)
  have p:¬ flag (signed (invoice 0 6) 1) (key 6 x) := by
    rw [atLeast (weight b.lim (by decide)) g (by decide),l x hx,dutyForm _ _ _ hx]
    have e:total (List.range 6) (fun j=>T 0 j (byPlace x j))=total (List.range 6) (fun _=>0):=by
      apply total_eq;intro j _
      have t:byPlace x j<3:=Nat.mod_lt _ (by decide)
      simp [T,t]
    rw [e,total_const];decide
  unfold flag at *
  have e:(signed (invoice 0 6) 1).testBit (24 * key 6 x + 23) = false:=by simpa using p
  rw [first,Nat.testBit_xor,Nat.testBit_and,h,e];rfl
theorem shared (h:flag v i) (f:flag x i) : flag (v &&& x) i := by
  unfold flag at *;rw [Nat.testBit_and,h,f];rfl
theorem quota (h:flag v i) (hv:bounded s (half-1)) (hi:i<5^6)
    (ht:t<half) (test:v &&& signed s (t+1)=0) : cell s i≤t := by
  by_cases e:cell s i≤t
  · exact e
  have z:=shared h ((atLeast hv hi ht).mpr (by omega))
  rw [test,limb] at z
  simp [half,cell] at z
theorem boundedShift (hk:bounded k 511) (r:Nat) : bounded (chargeShift 6 k r) (half-1) := by
  intro i;rw [cShift];exact weight (prices hk (by decide:6≤6) _) (by decide) _


structure Can (H M U : List Nat) : Prop where
  high : Good 6 H
  mid : Good 6 M
  low : Good 6 U
  cover : ∀ x,x<3^6 → Hit 6 3 H x ∨ Hit 6 2 M x ∨ Hit 6 1 U x

variable {H M U L : List Nat} {f : Nat→Nat}
theorem valid (I:Iso 6 f) (h:Good 6 H) : Good 6 (H.map f) := by
  intro x mx;obtain ⟨y,m,rfl⟩:=List.mem_map.mp mx
  exact I.valid _ (h _ m)
theorem found (I:Iso 6 f) (h:Good 6 H) (hx:x<3^6) (m:Hit 6 r H x) :
    Hit 6 r (H.map f) (f x) := by
  obtain ⟨z,u,d⟩:=m
  exact ⟨_,List.mem_map_of_mem u,by rwa [I.dists _ _ (h _ u) hx]⟩
theorem Can.image (B:Can H M U) (I:Iso 6 f) : Can (H.map f) (M.map f) (U.map f) where
  high := valid I B.high
  mid := valid I B.mid
  low := valid I B.low
  cover := by
    intro z hz;obtain ⟨x,h,rfl⟩:=I.onto _ hz
    exact (B.cover x h).imp (found I B.high h) (Or.imp (found I B.mid h) (found I B.low h))
theorem Can.reorder (B:Can H M U) (P:H.Perm L) : Can L M U where
  high := fun _ h=>B.high _ (P.mem_iff.mpr h)
  mid := B.mid
  low := B.low
  cover := by
    intro x hx;apply (B.cover x hx).imp _ id
    rintro ⟨z,h,d⟩;exact ⟨z,P.mem_iff.mp h,d⟩
def collects (xs:List Nat) (k r:Nat) := total xs (fun x=>income 6 k 0 x r)
def fixed (xs :List Nat) (k r:Nat) := total xs (influence 6 k r)
theorem sufficient (hk:bounded k 511) (h:Good 6 H) :
    collects H k r≤fixed H k r :=
  total_le _ _ _ (fun _ m=>reach hk (by decide) (h _ m) r)
theorem paid (B:Can H M U) (hk:bounded k 511) :
    bill 6 k ≤ fixed H k 3 + collects M k 2 + collects U k 1 := by
  have s:bill 6 k ≤ collects H k 3 + collects M k 2 + collects U k 1 := by
    let gain:=fun r x t=>if dist 6 x t≤r then cost 6 k 0 t else 0
    unfold collects income
    rw [←OldPacket.budget hk (by decide:6≤6),total_swap H _ (gain 3),total_swap M _ (gain 2),total_swap U _ (gain 1),
       ←total_add,←total_add]
    apply total_le;intro t mt
    have via {y r : Nat} {xs : List Nat} (m:y∈xs) (h:dist 6 y t≤r):
        cost 6 k 0 t ≤ total xs (fun z=>gain r z t) := by
      have g:=term_le_total m (fun z=>gain r z t)
      rwa [show gain r y t=cost 6 k 0 t from if_pos h] at g
    rcases B.cover _ (List.mem_range.mp mt) with ⟨y,m,h⟩|⟨y,m,h⟩|⟨y,m,h⟩
    · have g:=via m h;omega
    · have g:=via m h;omega
    · have g:=via m h;omega
  have t:=sufficient (r:=3) hk B.high;omega
def In (v:Nat) (M:List Nat) := ∀ x∈M, flag v (key 6 x)
theorem eligible (hk:bounded k 511) (g:Good 6 M) (h:In v M)
    (lt:m<half) (test:v &&& signed (chargeShift 6 k r) (m+1)=0)
    (z:x∈M) : income 6 k 0 x r≤m := by
  have u:=quota (h _ z) (boundedShift hk r) (keyBound _ _ (g _ z)) lt test
  rw [cShift] at u
  exact Nat.le_trans (reach hk (by decide) (g _ z) r) u
theorem cat (p:H.Perm L) (f:Nat→Nat) : total H f=total L f := by
  induction p with
  | nil =>rfl
  | cons _ _ ih=>rw [total_cons,total_cons,ih]
  | swap=>simp only [total_cons];omega
  | trans _ _ ih jh=>exact ih.trans jh
theorem pool (p:∀ x∈M, income 6 k 0 x r≤m) :
    collects M k r≤M.length*m ∧ ∀ x∈M,collects M k r≤income 6 k 0 x r+(M.length-1)*m := by
  have e (l:List Nat) (h:l⊆M) : collects l k r≤l.length*m :=by
    rw [←total_const];exact total_le _ _ _ (fun _ e=>p _ (h e))
  refine ⟨e M (List.Subset.refl _),?_⟩
  intro x hx
  have v:=e (M.erase x) (fun _ m=>List.mem_of_mem_erase m)
  rw [List.length_erase_of_mem hx] at v
  rw [collects,cat (List.perm_cons_erase hx),total_cons]
  exact Nat.add_le_add_left v _

end K3.OldCut
