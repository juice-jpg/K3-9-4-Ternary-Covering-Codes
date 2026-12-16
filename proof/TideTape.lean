import PacketTax
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.OldPacket
variable {m i j c n q u x y z b p r o k v s : Nat}

def stamp (w q a : Nat) := a*((pp (q*w)-1)/(pp w-1))

theorem pp_mono (h : i≤j) : pp i≤pp j := by
  rw [pp_pow,pp_pow]
  exact Nat.pow_le_pow_right (by decide) h

theorem storeWin (w : Nat) (hw : 0<w) (q : Nat) :
    ((pp (q*w) - 1)/(pp w-1))*(pp w-1)=pp (q*w)-1 := by
  have l:0<pp w-1 := by have g:=pp_mono (i:=1) hw;change 16777216≤_ at g;omega
  induction q with
  | zero=>simp [pp]
  | succ q ih=>
    have e:pp ((q+1)*w)-1 = (1+pp w*((pp (q*w)-1)/(pp w-1)))*(pp w-1) := by
      rw [Nat.add_mul 1 _ (pp w - 1),Nat.one_mul,Nat.mul_assoc,ih, Nat.succ_mul,pp_add,Nat.mul_sub,
          Nat.mul_one,Nat.mul_comm (pp w)]
      have h:=Nat.mul_le_mul_left (pp w) (show 1≤pp (q*w) from pp_pos _)
      rw [Nat.mul_one,Nat.mul_comm] at h;omega
    rw [e,Nat.mul_div_left _ l]

theorem stamp_step (hw:0<u) (q a : Nat) :
    stamp u (q+1) a = a + stamp u q a*pp u := by
  have l:0<pp u-1 := by have g:=pp_mono (i:=1) hw;change 16777216≤_ at g;omega
  apply Nat.eq_of_mul_eq_mul_right l
  unfold stamp
  rw [Nat.mul_assoc,storeWin u hw, Nat.add_mul a _ (pp u-1),Nat.mul_comm _ (pp u),
      Nat.mul_assoc (pp u),Nat.mul_assoc a _ (pp u-1), storeWin u hw]
  have h:=Nat.mul_le_mul_left (pp u) (show 1≤pp (q*u) from pp_pos _)
  rw [Nat.mul_one] at h
  have e : pp ((q+1)*u)-1 = (pp u-1)+pp u*(pp (q*u)-1) := by
    rw [Nat.succ_mul,pp_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm (pp (q*u))];omega
  rw [e,Nat.mul_add,Nat.mul_left_comm a (pp u)]

theorem cell_lt (x i:Nat) : cell x i<base := Nat.mod_lt _ (by decide)

theorem tail_zero (h:x<pp n) (e:n≤i) : cell x i=0 := by
  rw [OldPacket.digit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (pp_mono e)),Nat.zero_mod]

theorem stitch (h:x<pp n) (y:Nat) (i:Nat) :
    cell (x+y*pp n) i = if i<n then cell x i else cell y (i-n) := by
  rw [dadd]
  · split
    · rw [belowShift _ (by assumption),Nat.add_zero]
    · rw [tail_zero h (by omega),Nat.zero_add];conv=> lhs;arg 2;rw [show i=i-n+n by omega]
      rw [dshift]
  intro t
  by_cases e:t<n
  · rw [belowShift _ e,Nat.add_zero];exact cell_lt _ _
  · rw [tail_zero h (by omega),Nat.zero_add];exact cell_lt _ _

def ix (u o c x : Nat) := x + c*u + o*(3*u)
def tape (u q:Nat) := stamp (3*u) q (pp u-1)
def slice (u q j p : Nat) := (p >>> (24*(j*u))) &&& tape u q

theorem partlt (hx:x<u) (hc:c<3) : x+c*u < 3*u := by
  have h:=Nat.mul_le_mul_right u (show c≤2 by omega)
  omega

theorem tape_cell (hx:x<u) (hc:c<3) (q o:Nat) :
    cell (tape u q) (ix u o c x) = if o<q ∧ c=0 then base-1 else 0 := by
  have low:pp u-1<pp (3*u) := by have z:=pp_pos u;have v:=pp_mono (i:=u) (j:=3*u) (by omega);omega
  have lt:=partlt hx hc
  unfold tape
  induction q generalizing o with
  | zero=>simp [stamp,cell,pp]
  | succ q ih=>
    rw [stamp_step (by omega),stitch low]
    cases o with
    | zero =>
      have e:pp u-1=panel u (base-1) := by rw [panel,Nat.mul_comm,geom]
      rw [ix,Nat.zero_mul,Nat.add_zero,if_pos lt,e,dpanel _ _ _ (by decide)]
      by_cases a:c=0
      · simp [a,hx]
      · have g:=Nat.mul_le_mul_right u (show 1≤c by omega)
        rw [if_neg (by omega),if_neg (by simp [a])]
    | succ o=>
      have e : ix u (o+1) c x = ix u o c x +3*u := by simp [ix,Nat.succ_mul,Nat.add_assoc]
      rw [e,if_neg (by omega),Nat.add_sub_cancel,ih];simp

theorem back (p j i:Nat) : cell (p >>> (24*j)) i=cell p (i+j) := by
  simp only [cell,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.add_comm i j,Nat.mul_add,Nat.pow_add]

theorem slice_cell (hx:x<u) (hc:c<3) (q o j p:Nat) :
    cell (slice u q j p) (ix u o c x) = if o<q ∧ c=0 then cell p (ix u o j x) else 0 := by
  have eq (a b i:Nat) : cell (a &&& b) i = cell a i &&& cell b i := by
    unfold cell;rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n:=24)
  rw [slice,eq,tape_cell hx hc]
  split
  · next h=>
      rw [back,h.2,show ix u o 0 x + j*u=ix u o j x from by simp [ix];omega]
      have f : cell p (ix u o j x)<2^24 := cell_lt _ _
      exact (Nat.and_two_pow_sub_one_eq_mod _ 24).trans (Nat.mod_eq_of_lt f)
  · simp

theorem locate (hu:0<u) (i:Nat) : ∃ o c x,c<3 ∧ x<u ∧ i=ix u o c x := by
  refine ⟨i/u/3,i/u%3,i%u,Nat.mod_lt _ (by decide),Nat.mod_lt _ hu,?_⟩
  rw [ix,Nat.add_assoc,← Nat.mul_assoc,← Nat.add_mul, Nat.mul_comm _ 3,Nat.mod_add_div,
      Nat.mul_comm,Nat.mod_add_div]

end K3.OldTide
