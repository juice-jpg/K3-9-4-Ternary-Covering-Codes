import TideTape
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.OldPacket
variable {m i j c n q u x y z b p r o k v s : Nat}

def pull (u q p c j:Nat) := slice u q j p * pp (c*u)
def plus (u q p c : Nat) := pull u q p c ((c+1)%3) + pull u q p c ((c+2)%3)
def spin (u q p:Nat) := plus u q p 0 + plus u q p 1 + plus u q p 2

theorem landed (hx:x<u) (hc:c<3) (hj:j<3) (q o p i:Nat) :
    cell (pull u q p c i) (ix u o j x) =
    if o<q ∧ j=c then cell p (ix u o i x) else 0 := by
  unfold pull
  by_cases h:c≤j
  · have e:ix u o j x = ix u o (j-c) x + c*u := by
      have le:=Nat.mul_le_mul_right u h
      simp only [ix,Nat.sub_mul];omega
    rw [e,dshift,slice_cell hx (by omega : j-c<3)]
    simp [Nat.sub_eq_zero_iff_le,Nat.le_antisymm_iff (a:=j) (b:=c),h]
  have hc' := Nat.mul_le_mul_right u (show j+1≤c by omega)
  rw [Nat.succ_mul] at hc'
  rw [if_neg (by omega)]
  cases o with
  | zero=>exact belowShift _ (by simp only [ix,Nat.zero_mul];omega)
  | succ o=>
    have l:=Nat.mul_le_mul_right u (show c≤3 by omega)
    have e:ix u (o+1) j x = ix u o (3+j-c) x + c*u := by
      simp only [ix,Nat.sub_mul,Nat.add_mul,Nat.succ_mul];omega
    rw [e,dshift,slice_cell hx (by omega : 3+j-c<3),if_neg (by omega)]

theorem raiseBound (hu:0<u) (hp:bounded p b) (hc:c<3) (q i:Nat) :
   bounded (pull u q p c i) b := by
  intro t;obtain ⟨a,j,v,hj,hv,rfl⟩:=locate hu t
  rw [landed hv hc hj]
  split
  · exact hp _
  · exact Nat.zero_le _

theorem plusInfo (hx:x<u) (hc:c<3) (hj:j<3) (hp:bounded p b) (sl:6*b<base) (q o:Nat) :
    cell (plus u q p c) (ix u o j x) =
    if o<q ∧ j=c then cell p (ix u o ((j+1)%3) x) + cell p (ix u o ((j+2)%3) x) else 0 := by
  rw [plus,(OldPacket.block (raiseBound (by omega : 0<u) hp hc q _) (raiseBound (by omega : 0<u) hp hc q _)
        (by omega)).2,landed hx hc hj,landed hx hc hj]
  split
  · next h=>rw [h.2]
  · rfl

theorem spinInfo (hx:x<u) (hj:j<3) (hp:bounded p b) (sl:6*b<base) (q o:Nat) :
    cell (spin u q p) (ix u o j x) =
    if o<q then cell p (ix u o ((j+1)%3) x) + cell p (ix u o ((j+2)%3) x) else 0 := by
  have f (c:Nat) (hc:c<3) : bounded (plus u q p c) (b+b) :=
    (OldPacket.block (raiseBound (by omega:0<u) hp hc q _) (raiseBound (by omega:0<u) hp hc q _) (by omega)).1
  have l:=OldPacket.block (f 0 (by decide)) (f 1 (by decide)) (by omega)
  rw [spin,(OldPacket.block l.1 (f 2 (by decide)) (by omega)).2,l.2,plusInfo hx (by decide : 0<3) hj hp sl,
      plusInfo hx (by decide : 1<3) hj hp sl,plusInfo hx (by decide : 2<3) hj hp sl]
  by_cases g:o<q
  · rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with h|h|h <;> simp [g,h]
  simp [g]

theorem spinBound (hu:0<u) (hp:bounded p b) (sl:6*b<base) (q:Nat) :
    bounded (spin u q p) (2*b) := by
  intro i;obtain ⟨o,j,x,hj,hx,rfl⟩:=locate hu i
  rw [spinInfo hx hj hp sl]
  split
  · have l:=Nat.add_le_add (hp (ix u o ((j+1)%3) x)) (hp (ix u o ((j+2)%3) x));omega
  exact Nat.zero_le _

def wave (n p : Nat) : Nat→Nat→Nat
| 0,_=>p
| _+1,0=>p
| i+1,r+1=> wave n p i (r+1) + spin (3^i) (3^(n-(i+1))) (wave n p i r)
def room (i:Nat) := 3^i*511
theorem room8 (h:i≤8) : room i ≤ 3352671 := by
  exact Nat.mul_le_mul_right 511 (Nat.pow_le_pow_right (by decide : 0<3) h)
theorem roomGrow (i:Nat) : room (i+1)=room i + 2*room i := by
  rw [room,room,Nat.pow_succ',Nat.mul_assoc];omega
theorem roomSafe (h:i<8) : 6*room i<base := by
  have t:=room8 h
  rw [roomGrow] at t
  unfold base;omega
theorem waveBound (hp:bounded p 511) (hi:i≤8) (n r:Nat) :
    bounded (wave n p i r) (room i) := by
  induction i generalizing r with
  | zero=>exact hp
  | succ i ih=>
    have s:=roomSafe (i:=i) hi
    cases r with
    | zero=>exact weight hp (by exact Nat.mul_le_mul_right 511 (show 1≤3^(i+1) from Nat.pow_pos (by decide)))
    | succ r=>
      rw [wave,roomGrow]
      exact (OldPacket.block (ih (by omega) _) (spinBound (Nat.pow_pos (by decide)) (ih (by omega) _) s _) (by omega)).1
theorem pointWave (hp:bounded p 511) (hi:i+1≤n) (hn:n≤8) (hx:x<3^i) (hj:j<3)
    (ho:o<3^(n-(i+1))) (r:Nat) :
    cell (wave n p (i+1) (r+1)) (ix (3^i) o j x) =
    cell (wave n p i (r+1)) (ix (3^i) o j x) +
    (cell (wave n p i r) (ix (3^i) o ((j+1)%3) x) + cell (wave n p i r) (ix (3^i) o ((j+2)%3) x)) := by
  have s:=roomSafe (i:=i) (by omega)
  have b:=waveBound hp (i:=i) (by omega) n r
  rw [wave,(OldPacket.block (waveBound hp (i:=i) (by omega) n (r+1))
       (spinBound (Nat.pow_pos (by decide)) b s (3^(n-(i+1)))) (by omega)).2,spinInfo hx hj b s,if_pos ho]

end K3.OldTide
