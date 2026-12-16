import Weighted
import Numerals
import Swap
import Reduction
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1500000
namespace K3.Eleven
def miss (i r : Nat) := if i=r then 0 else 1
theorem digitstep (n a j t : Nat) (ht : t<3^n) :
    dist (n+1) a (j*3^n+t) = miss (a/3^n) j + dist n (a%3^n) t := by
  rw [dist, Nat.add_comm (j*3^n) t, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt ht, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  exact Nat.add_comm _ _
theorem bound (n a b : Nat) : dist n a b ≤ n := by
  induction n generalizing a b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [dist]
    have u := ih (a%3^n) (b%3^n)
    split <;> omega

end K3.Eleven
namespace K3.Twelve.Rich
theorem same (n x : Nat) : dist n x x=0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [dist,ih,if_pos rfl]
theorem symm (n x y : Nat) : dist n x y=dist n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [dist,dist,ih];split <;> split <;> omega
theorem identical {n x y : Nat} (hx : x<3^n) (hy : y<3^n) (h : dist n x y=0) :
    x=y := by
  induction n generalizing x y with
  | zero => simp at hx hy;omega
  | succ n ih =>
    rw [dist] at h
    split at h
    · next e =>
      have u := ih (Nat.mod_lt x (Nat.pow_pos (by decide))) (Nat.mod_lt y (Nat.pow_pos (by decide))) (by omega)
      rw [←Nat.div_add_mod x (3^n),←Nat.div_add_mod y (3^n),u,e]
    · omega

end K3.Twelve.Rich

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Packet
set_option exponentiation.threshold 1400000
set_option maxHeartbeats 12000000
def base := 16777216
def half := 8388608
def pp (e : Nat) := 1 <<< (24*e)
def cell (v i : Nat) := v >>> (24*i) % base
def panel (n v : Nat) := v * ((pp n - 1)/(base-1))
def fit (n v t : Nat) :=
 let k := panel n t
 decide (v ≤ k) && (((k-v) &&& panel n (half-1)) == (k-v))

def top : Nat → Nat
| 0 => 0
| n+1 => top n + 2*5^n

def key : Nat → Nat → Nat
| 0,_ => 0
| n+1,x => key n (x%3^n)+(x/3^n)*5^n

def box : Nat → Nat
| 0 => 1
| n+1 =>
  let p:=pp (5^n)
  box n*(1+p+p*p)

def kernel : Nat → Nat → Nat
| 0,_ => 1
| n+1,0 => pp (top (n+1))
| n+1,r+1 =>
  let p:=pp (5^n)
  kernel n (r+1)*p*p + kernel n r*(1+p+p*p*p+p*p*p*p)
def mask (n : Nat) := panel (5^n) 511
def influence (n k r x : Nat) := cell (kernel n r*k) (top n+key n x)
def bill (n k : Nat) := cell (box n*k) (top n)
def check (n k lo md pt a b c d : Nat) :=
  (k &&& mask n == k) && (pt≤511 : Bool) && (lo<half : Bool) && (md<half : Bool) &&
  fit (5^n) k pt && fit (2*5^n) (kernel n 1*k) lo && fit (2*5^n) (kernel n 2*k) md &&
  decide (influence n k 2 a + influence n k 2 b + influence n k 2 c + influence n k 2 d +
    7*lo+md+pt < bill n k)


def bounded (x u : Nat) := ∀ i, cell x i ≤ u
theorem pp_pow (i : Nat) : pp i=base^i := by
  simp only [pp,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul]
  rfl
theorem pp_add (i j : Nat) : pp (i+j)=pp i * pp j := by
  rw [pp_pow,pp_pow,pp_pow,Nat.pow_add]
theorem pp_pos (i : Nat) : 0<pp i := by rw [pp_pow];exact Nat.pow_pos (by decide)
theorem digit (x i : Nat) : cell x i=x/(pp i)%base := by
  simp only [cell,pp,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.one_mul]
theorem dz (x : Nat) : cell x 0=x%base := by
  rw [digit,pp_pow,Nat.pow_zero,Nat.div_one]
theorem ds (x i : Nat) : cell x (i+1)=cell (x/base) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pp_pow,pp_pow,Nat.pow_succ']
theorem dmask (x m i : Nat) : cell (x &&& m) i ≤ cell m i := by
  unfold cell;rw [Nat.shiftRight_and_distrib]
  change ((_ &&& _) % 2^24) ≤ _
  rw [Nat.and_mod_two_pow]
  exact Nat.and_le_right
theorem dadd {x y : Nat} (h : ∀ i,cell x i+cell y i<base) (i : Nat) :
    cell (x+y) i=cell x i+cell y i := by
  induction i generalizing x y with
  | zero =>
    rw [dz,dz,dz,Nat.add_mod]
    exact Nat.mod_eq_of_lt (by simpa only [dz] using h 0)
  | succ i ih =>
    have h0 := h 0
    rw [dz,dz] at h0
    have div : (x+y)/base=x/base+y/base := by
      have ex : x+y = base*(x/base+y/base)+(x%base+y%base) := by
        rw [Nat.mul_add];have e:=Nat.div_add_mod x base;have d:=Nat.div_add_mod y base;omega
      rw [ex,Nat.mul_add_div (by decide),Nat.div_eq_of_lt h0,Nat.add_zero]
    rw [ds,div,ds x,ds y]
    exact ih (fun j => by simpa only [ds] using h (j+1))
theorem block {x y u v : Nat} (hx : bounded x u) (hy : bounded y v) (lt : u+v<base) :
    bounded (x+y) (u+v) ∧ ∀ i,cell (x+y) i=cell x i+cell y i := by
  have e:=dadd (x:=x) (y:=y) (fun i=>Nat.lt_of_le_of_lt (Nat.add_le_add (hx i) (hy i)) lt)
  exact ⟨fun i=>by rw [e];exact Nat.add_le_add (hx i) (hy i),e⟩
theorem dshift (x k i : Nat) : cell (x*pp k) (i+k)=cell x i := by
  rw [digit,digit,pp_add,Nat.mul_div_mul_right _ _ (pp_pos _)]
theorem shiftBound {x u : Nat} (h : bounded x u) (k : Nat) : bounded (x*pp k) u := by
  intro i
  by_cases lt:k≤i
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le lt
    rw [Nat.add_comm k j,dshift]
    exact h _
  obtain ⟨j,jk⟩:=Nat.exists_eq_add_of_le (Nat.lt_of_not_ge lt)
  have e:k=i+(1+j):=by omega
  rw [digit,e,pp_add,Nat.mul_comm (pp i),←Nat.mul_assoc,Nat.mul_div_left _ (pp_pos _),
     pp_add,show pp 1=base from rfl,Nat.mul_comm base,←Nat.mul_assoc,Nat.mul_mod_left]
  exact Nat.zero_le _
theorem geom (n:Nat) : (pp n - 1) / (base - 1) * (base - 1)=pp n - 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have positive:=pp_pos n
    have eq : pp (n+1)-1=(1+base*((pp n -1)/(base-1)))*(base-1) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih,pp_add,show pp 1=base from rfl]
      unfold base;omega
    rw [eq,Nat.mul_div_left _ (by decide)]
theorem panel_s (n v : Nat) : panel (n+1) v = v + base*panel n v := by
  apply Nat.eq_of_mul_eq_mul_right (show 0<base-1 by decide)
  rw [Nat.add_mul,panel,panel,Nat.mul_assoc,geom,Nat.mul_assoc base,Nat.mul_assoc v _ (base-1),geom,
        pp_add,show pp 1=base from rfl,Nat.mul_comm (pp n) base]
  have p:=pp_pos n
  have eq : base*pp n -1=(base-1)+base*(pp n-1) := by unfold base;omega
  rw [eq,Nat.mul_add,Nat.mul_left_comm v base]
theorem dpanel (n v i : Nat) (hv : v<base) :
    cell (panel n v) i = if i<n then v else 0 := by
  induction n generalizing i with
  | zero => simp [panel,cell,pp]
  | succ n ih =>
    rw [panel_s]
    cases i with
    | zero => rw [dz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,if_pos (Nat.succ_pos _)]
    | succ i =>
      rw [ds,Nat.add_mul_div_left _ _ (show 0<base by decide),Nat.div_eq_of_lt hv,Nat.zero_add,ih]
      simp
theorem clean {x n p : Nat} (h : (x &&& panel n p)=x) (hp : p<base) : bounded x p := by
  intro i;rw [←h]
  apply Nat.le_trans (dmask _ _ _)
  rw [dpanel _ _ _ hp]
  split <;> omega
theorem accepted {n x p : Nat} (h : fit n x p=true) (hx : bounded x half)
    (hp : p<half) : bounded x p := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have u:=clean h.2 (by decide)
  have v:half+(half-1)<base:=by decide
  have t:= (block hx u v).2
  intro i
  specialize t i
  rw [Nat.add_sub_of_le h.1,dpanel _ _ _ (Nat.lt_trans hp (by decide))] at t
  split at t <;> omega

end K3.Packet

namespace K3.Packet
variable {i j : Nat}
theorem belowShift (x:Nat) (h:i<j) : cell (x*pp j) i=0 := by
  obtain ⟨t,jt⟩:=Nat.exists_eq_add_of_le h
  have e:j=i+(1+t):=by omega
  rw [digit,e,pp_add,Nat.mul_comm (pp i),←Nat.mul_assoc,Nat.mul_div_left _ (pp_pos _),
     pp_add,show pp 1=base from rfl,Nat.mul_comm base,←Nat.mul_assoc,Nat.mul_mod_left]

theorem weight {x u v : Nat} (hx:bounded x u) (h:u≤v) : bounded x v :=
  fun i=>Nat.le_trans (hx i) h

theorem bank (n:Nat) (f : Nat → Nat) :
    total (List.range (3^(n+1))) f =
     total (List.range 3) (fun j => total (List.range (3^n)) (fun t=>f (j*3^n+t))) := by
  let p :=fun j:Nat => (List.range (3^n)).map (fun t=>j*3^n+t)
  have div:List.range (3^(n+1)) = p 0 ++ p 1 ++ p 2 := by
    rw [Nat.pow_succ,show 3^n*3=3^n+3^n+3^n by omega,List.range_add,List.range_add]
    simp [p,Nat.two_mul]
  rw [div,total_append,total_append,show List.range 3=[0,1,2] from rfl]
  simp only [total_cons,total_nil,total,p,List.map_map,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Function.comp_def,Nat.add_zero,Nat.add_assoc]
theorem spike (xs:List Nat) (nd:xs.Nodup) (x:Nat) (f:Nat → Nat)
    (h: ∀ t ∈ xs,t≠x → f t=0) :
    total xs f ≤ f x := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    rw [total_cons]
    obtain ⟨nn,ne⟩:=List.nodup_cons.mp nd
    by_cases b:t=x
    · subst t
      have zero:total ts f=total ts (fun _=>0):=by
        apply total_eq;intro y my
        exact h y (List.mem_cons_of_mem _ my) (by intro e;rw [e] at my;contradiction)
      rw [zero,total_const,Nat.mul_zero,Nat.add_zero];exact Nat.le_refl _
    rw [h t List.mem_cons_self b,Nat.zero_add]
    exact ih ne (fun y m=>h y (List.mem_cons_of_mem _ m))
end K3.Packet

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.Packet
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
  rw [Packet.digit,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (pp_mono e)),Nat.zero_mod]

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

end K3.Tide


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.Packet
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
  rw [plus,(Packet.block (raiseBound (by omega : 0<u) hp hc q _) (raiseBound (by omega : 0<u) hp hc q _)
        (by omega)).2,landed hx hc hj,landed hx hc hj]
  split
  · next h=>rw [h.2]
  · rfl

theorem spinInfo (hx:x<u) (hj:j<3) (hp:bounded p b) (sl:6*b<base) (q o:Nat) :
    cell (spin u q p) (ix u o j x) =
    if o<q then cell p (ix u o ((j+1)%3) x) + cell p (ix u o ((j+2)%3) x) else 0 := by
  have f (c:Nat) (hc:c<3) : bounded (plus u q p c) (b+b) :=
    (Packet.block (raiseBound (by omega:0<u) hp hc q _) (raiseBound (by omega:0<u) hp hc q _) (by omega)).1
  have l:=Packet.block (f 0 (by decide)) (f 1 (by decide)) (by omega)
  rw [spin,(Packet.block l.1 (f 2 (by decide)) (by omega)).2,l.2,plusInfo hx (by decide : 0<3) hj hp sl,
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
      exact (Packet.block (ih (by omega) _) (spinBound (Nat.pow_pos (by decide)) (ih (by omega) _) s _) (by omega)).1
theorem pointWave (hp:bounded p 511) (hi:i+1≤n) (hn:n≤8) (hx:x<3^i) (hj:j<3)
    (ho:o<3^(n-(i+1))) (r:Nat) :
    cell (wave n p (i+1) (r+1)) (ix (3^i) o j x) =
    cell (wave n p i (r+1)) (ix (3^i) o j x) +
    (cell (wave n p i r) (ix (3^i) o ((j+1)%3) x) + cell (wave n p i r) (ix (3^i) o ((j+2)%3) x)) := by
  have s:=roomSafe (i:=i) (by omega)
  have b:=waveBound hp (i:=i) (by omega) n r
  rw [wave,(Packet.block (waveBound hp (i:=i) (by omega) n (r+1))
       (spinBound (Nat.pow_pos (by decide)) b s (3^(n-(i+1)))) (by omega)).2,spinInfo hx hj b s,if_pos ho]

end K3.Tide


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.Packet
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
  rw [Eleven.digitstep i x j t (List.mem_range.mp mt)]
  have e: j*3^i+t+o*3^(i+1)=t+(j+o*3)*3^i := by
    rw [Nat.pow_succ',Nat.add_mul,Nat.mul_assoc o];omega
  have f : (Eleven.miss (x/3^i) j + dist i (x%3^i) t ≤ r+1) ↔
      dist i (x%3^i) t≤(if x/3^i=j then r+1 else r) := by
    unfold Eleven.miss;split <;> omega
  simp only [f,e]

theorem tallyBase (hx:x<3^i) (p o:Nat) : tally p i o x 0=cell p (x+o*3^i) := by
  unfold tally
  refine Nat.le_antisymm (Nat.le_trans (spike _ List.nodup_range x _ ?_) ?_) ?_
  · intro t ht ne;apply if_neg;intro h
    exact ne (Twelve.Rich.identical hx (List.mem_range.mp ht) (Nat.eq_zero_of_le_zero h)).symm
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have h:=term_le_total (List.mem_range.mpr hx) (fun v=> if dist i x v ≤ 0 then cell p (v+o*3^i) else 0)
  rwa [if_pos (by simp [Twelve.Rich.same])] at h

theorem surge (hp:bounded p 511) (hn:n≤8) (hi:i≤n) (ho:o<3^(n-i)) (hx:x<3^i) (r:Nat) :
    cell (wave n p i r) (x+o*3^i) = tally p i o x r := by
  induction i generalizing x o r with
  | zero =>
    have x0:x=0:=by rw [Nat.pow_zero] at hx;omega
    rw [wave,tally,x0,Nat.pow_zero,show List.range 1=[0] from rfl]
    simp [total_cons,total_nil,Twelve.Rich.same]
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
  exact if_pos (Eleven.bound _ _ _)
end K3.Tide

