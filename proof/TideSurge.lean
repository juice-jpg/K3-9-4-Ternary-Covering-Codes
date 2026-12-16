import TideSpin
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.OldPacket
variable {m i j c n q u x y z b p r o k v s : Nat}

def tally (p i o x r : Nat) :=
  total (List.range (3^i)) (fun v=> if dist i x v ≤ r then cell p (v+o*3^i) else 0)
theorem tri (hj:j<3) (g:Nat→Nat) :
    total (List.range 3) g=g j + (g ((j+1)%3)+g ((j+2)%3)) := by
  rw [show List.range 3=[0,1,2] from rfl]
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h|h|h <;> subst j <;>
    simp [total_cons,total_nil] <;> omega

theorem splitTally (i o x r p:Nat) :
    tally p (i+1) o x (r+1) = total (List.range 3)
      (fun j=>tally p i (j+o*3) (x%3^i) (if x/3^i=j then r+1 else r)) := by
  rw [tally,bank]
  apply total_eq
  intro j _
  unfold tally
  apply total_eq
  intro t mt
  rw [OldEleven.digitstep i x j t (List.mem_range.mp mt)]
  have e: j*3^i+t+o*3^(i+1)=t+(j+o*3)*3^i := by
    rw [Nat.pow_succ',Nat.add_mul,Nat.mul_assoc o];omega
  have f : (OldEleven.miss (x/3^i) j + dist i (x%3^i) t ≤ r+1) ↔
      dist i (x%3^i) t≤(if x/3^i=j then r+1 else r) := by
    unfold OldEleven.miss;split <;> omega
  simp only [f,e]

theorem tallyBase (hx:x<3^i) (p o:Nat) : tally p i o x 0=cell p (x+o*3^i) := by
  unfold tally
  refine Nat.le_antisymm (Nat.le_trans (spike _ List.nodup_range x _ ?_) ?_) ?_
  · intro t ht ne;apply if_neg;intro h
    exact ne (OldTwelve.Rich.identical hx (List.mem_range.mp ht) (Nat.eq_zero_of_le_zero h)).symm
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have h:=term_le_total (List.mem_range.mpr hx) (fun v=> if dist i x v ≤ 0 then cell p (v+o*3^i) else 0)
  rwa [if_pos (by simp [OldTwelve.Rich.same])] at h

theorem surge (hp:bounded p 511) (hn:n≤8) (hi:i≤n) (ho:o<3^(n-i)) (hx:x<3^i) (r:Nat) :
    cell (wave n p i r) (x+o*3^i) = tally p i o x r := by
  induction i generalizing x o r with
  | zero =>
    have x0:x=0:=by rw [Nat.pow_zero] at hx;omega
    rw [wave,tally,x0,Nat.pow_zero,show List.range 1=[0] from rfl]
    simp [total_cons,total_nil,OldTwelve.Rich.same]
  | succ i ih=>
    cases r with
    | zero=>rw [wave,tallyBase hx]
    | succ r=>
      have hj:x/3^i<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
      have hv:x%3^i<3^i:=Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hf (j:Nat) (l:j<3) : j+o*3<3^(n-i) := by
        rw [show n-i=n-(i+1)+1 by omega,Nat.pow_succ]
        omega
      have g (j:Nat) (l:j<3) (s:Nat) :
          cell (wave n p i s) (ix (3^i) o j (x%3^i)) = tally p i (j+o*3) (x%3^i) s := by
        rw [ix,Nat.add_assoc,←Nat.mul_assoc o,←Nat.add_mul,ih (by omega) (hf j l) hv]
      have d:x+o*3^(i+1)=ix (3^i) o (x/3^i) (x%3^i):=by
        rw [ix,Nat.mul_comm (x/3^i),Nat.mod_add_div,Nat.pow_succ']
      rw [d,pointWave hp hi hn hv hj ho,splitTally,tri hj,g _ hj,g _ (by omega),g _ (by omega),
          if_pos rfl,if_neg (by omega),if_neg (by omega)]

def due (n p:Nat) := cell (wave n p n n) 0
theorem shore (hp:bounded p 511) (hn:n≤8) (hx:x<3^n) (r:Nat) :
    cell (wave n p n r) x =
    total (List.range (3^n)) (fun v=> if dist n x v ≤ r then cell p v else 0) := by
  simpa only [Nat.zero_mul,Nat.add_zero,tally] using surge hp hn (Nat.le_refl n)
    (o:=0) (Nat.pow_pos (by decide)) hx r
theorem funds (hp:bounded p 511) (hn:n≤8) : due n p = total (List.range (3^n)) (cell p) := by
  rw [due,shore hp hn (Nat.pow_pos (by decide))]
  apply total_eq;intro t _
  exact if_pos (OldEleven.bound _ _ _)
end K3.OldTide
