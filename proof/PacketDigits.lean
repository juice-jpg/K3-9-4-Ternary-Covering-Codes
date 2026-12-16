import ThirteenCD
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldPacket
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

end K3.OldPacket
