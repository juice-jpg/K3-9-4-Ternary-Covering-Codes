import ThirteenB
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldPacket
set_option maxHeartbeats 12000000
variable {n i j x y a b c d k s : Nat}

theorem belowShift (x:Nat) (h:i<j) : cell (x*pp j) i=0 := by
  obtain ⟨t,jt⟩:=Nat.exists_eq_add_of_le h
  have e:j=i+(1+t):=by omega
  rw [digit,e,pp_add,Nat.mul_comm (pp i),←Nat.mul_assoc,Nat.mul_div_left _ (pp_pos _),
     pp_add,show pp 1=base from rfl,Nat.mul_comm base,←Nat.mul_assoc,Nat.mul_mod_left]

structure Bounded (n x b:Nat) : Prop where
 lim : bounded x b
 stop : ∀ i,5^n≤i → cell x i=0
def layer (n:Nat) (f:Nat→Nat) := stack n 5 f

theorem sole {f:Nat→Nat} (h:∀j,Bounded n (f j) b) (i j:Nat)
    (ne : j≠i/5^n) : cell (f j*pp (j*5^n)) i=0 := by
  by_cases lt:i<j*5^n
  · exact belowShift _ lt
  have ja:j≤i/5^n:= (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr (by omega)
  have e: (j+1)*5^n≤i:=(Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mp (by omega)
  rw [Nat.succ_mul] at e
  rw [show i=i-j*5^n+j*5^n by omega]
  rw [dshift,(h j).stop _ (by omega)]

theorem compose {f:Nat→Nat} (h:∀ j,Bounded n (f j) b) (lim:5*b<base) :
    Bounded (n+1) (layer n f) b ∧
    ∀j<5,∀ i<5^n,cell (layer n f) (i+j*5^n)=cell (f j) i := by
  have e:=(spread (m:=5) n f (fun j=>(h j).lim) lim).2
  have u (i:Nat) :
      cell (layer n f) i ≤cell (f (i/5^n)*pp ((i/5^n)*5^n)) i:=by
    rw [layer,e,levy]
    exact spike _ List.nodup_range _ _ (fun j _ ne=>sole h i j ne)
  constructor
  · constructor
    · exact fun i=>Nat.le_trans (u i) (shiftBound (h _).lim _ _)
    intro i hi
    rw [layer,e,levy]
    have y:5≤i/5^n := (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr (by rwa [Nat.pow_succ'] at hi)
    have z:=total_eq (List.range 5) (fun j=>cell (f j*pp (j*5^n)) i) (fun _=>0)
      (fun j m=>sole h i j (by have w:=List.mem_range.mp m;omega))
    rw [z,total_const,Nat.mul_zero]
  · intro j hj i hi
    have z:=(u (i+j*5^n))
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hi,Nat.zero_add,dshift] at z
    apply Nat.le_antisymm z
    rw [layer,e,levy]
    have v:=term_le_total (List.mem_range.mpr hj)
      (fun l=>cell (f l*pp (l*5^n)) (i+j*5^n))
    rw [dshift] at v;exact v

def T (s i j:Nat) := if j<3 then (s >>> (18*(3*i+j)))%262144 else 262143
def invoice (s:Nat) : Nat→Nat
 | 0=>0
 | n+1=> layer n (fun j=>invoice s n+panel (5^n) (T s n j))

def duty (s:Nat):Nat→Nat→Nat
 | 0,_=>0
 | n+1,x=>duty s n (x%3^n)+T s n (x/3^n)

theorem taxSmall (s n j:Nat):T s n j≤262143 := by
  unfold T
  split
  · have e:=Nat.mod_lt (s >>> (18*(3*n+j))) (show 0<262144 by decide);omega
  · exact Nat.le_refl _

theorem taxPanel (s n j:Nat) : Bounded n (panel (5^n) (T s n j)) 262143 := by
  have h:=taxSmall s n j
  have e:T s n j<base:=by unfold base;omega
  constructor
  · intro i;rw [dpanel _ _ _ e];split <;> omega
  intro i g;rw [dpanel _ _ _ e,if_neg (by omega)]
theorem keyBound (n x:Nat) (hx:x<3^n) : key n x<5^n := by
  induction n generalizing x with
  | zero=>simp [key]
  | succ n ih=>
    have sm:x/3^n<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    have r:=ih (x%3^n) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    have l:=Nat.mul_le_mul_right (5^n) (show x/3^n≤2 by omega)
    rw [key,Nat.pow_succ];omega

theorem mult (n s:Nat) (hn:n≤6) :
    Bounded n (invoice s n) (n*262143) ∧
    ∀ x<3^n,cell (invoice s n) (key n x)=duty s n x := by
  induction n with
  | zero =>
    simp only [invoice,duty,key,Nat.zero_mul]
    exact ⟨⟨fun i=>by simp [cell],fun i _=>by simp [cell]⟩,fun x _=>by simp [cell]⟩
  | succ n ih =>
    obtain ⟨b,g⟩:=ih (by omega)
    have l : n*262143+262143<base:=by unfold base;omega
    have h(j:Nat):Bounded n (invoice s n+panel (5^n) (T s n j)) (n*262143+262143) := by
      obtain ⟨v,r⟩:=block b.lim (taxPanel s n j).lim l
      exact ⟨v,fun i u=>by rw [r,b.stop _ u,(taxPanel s n j).stop _ u]⟩
    obtain ⟨p,c⟩:=compose h (by unfold base;omega)
    rw [invoice,Nat.succ_mul]
    refine ⟨p,?_⟩
    intro x hx
    have sm:x/3^n<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    have rem:x%3^n<3^n:=Nat.mod_lt _ (Nat.pow_pos (by decide))
    have le:key n (x%3^n)<5^n := keyBound _ _ rem
    rw [key,duty,c _ (by omega) _ le,(block b.lim (taxPanel s n (x/3^n)).lim l).2,
        g _ rem,dpanel _ _ _ (Nat.lt_of_le_of_lt (taxSmall _ _ _) (by decide)),if_pos le]


def chargeShift (n k r:Nat):=(kernel n r*k) >>> (24*top n)
theorem cShift (n k r i:Nat) :
    cell (chargeShift n k r) i=cell (kernel n r*k) (top n+i) := by
  simp only [cell,chargeShift,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_add,Nat.pow_add]

def allows (n k r s:Nat):Bool :=
  let v:=chargeShift n k r
  let x:=invoice s n
  decide (v≤x) && (((x-v) &&& panel (5^n) (half-1))==x-v)

theorem coverTax {r:Nat} (hk:bounded k 511) (hn:n≤6) (h:allows n k r s=true) (hx:x<3^n) :
    income n k 0 x r ≤duty s n x := by
  simp only [allows,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have a:bounded (chargeShift n k r) half:=fun i=>by
    rw [cShift];exact weight (prices hk hn _) (lim6 hn) _
  have b:=clean h.2 (by decide)
  have u:=(block a b (by decide)).2 (key n x)
  rw [Nat.add_sub_of_le h.1,(mult n s hn).2 x hx,cShift] at u
  have f:=reach hk hn hx r
  unfold influence at f
  omega

def load (s n:Nat) := total (List.range n) (fun i=>T s i 0+T s i 1+T s i 2)

def widen6 (j x : Nat) :=
 let e:= 8*3^j
 let g:=fun i:Nat => let t:=pp (5^i);if j<i then 1+t+t*t else 1
 let f:= g 1*g 2*g 3*g 4*g 5
 let v:= ((1 <<< e)-1)*f
 (x &&& v) + ((x >>> e &&& v) <<< (24*5^j)) + ((x >>> (2*e) &&& v) <<< (48*5^j))
def highPrice (x:Nat) := widen6 0 (widen6 1 (widen6 2 (widen6 3 (widen6 4 (widen6 5 x)))))

theorem dutyForm (s n x:Nat) (hx:x<3^n) :
    duty s n x = total (List.range n) (fun i=>T s i (byPlace x i)) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [duty,ih _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),List.range_succ,total_append,total_cons,total_nil,Nat.add_zero]
    congr 1
    · apply total_eq;intro i mi
      have ib:i<n:=List.mem_range.mp mi
      have d:3^i*3∣3^n :=by rw [←Nat.pow_succ];exact Nat.pow_dvd_pow 3 ib
      unfold byPlace
      rw [←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd x d,Nat.mod_mul_right_div_self]
    · unfold byPlace;rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ];exact hx))]

end K3.OldPacket
