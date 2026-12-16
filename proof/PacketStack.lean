import PacketDigits
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldPacket
set_option maxHeartbeats 12000000
variable {n r k x u m : Nat}
theorem pile (f : Nat → Nat) (ok:∀ j, bounded (f j) u) (lt : m*u<base) :
  bounded (total (List.range m) f) (m*u) ∧ ∀ i,cell (total (List.range m) f) i =
    total (List.range m) (fun j=>cell (f j) i) := by
  induction m with
  | zero =>
    simp only [List.range_zero,total_nil,Nat.zero_mul]
    exact ⟨fun i=>by simp [cell],fun i=>by simp [cell]⟩
  | succ m ih =>
    rw [Nat.succ_mul] at lt ⊢
    obtain ⟨b,e⟩:=ih (by omega)
    simp only [List.range_succ,total_append,total_nil,total_cons,Nat.add_zero]
    obtain ⟨a,g⟩:=block b (ok m) lt
    exact ⟨a,fun i=>by rw [g,e]⟩

def stack (n m : Nat) (g : Nat → Nat) :=
  total (List.range m) (fun j=>g j*pp (j*5^n))
def levy (n m i : Nat) (g : Nat → Nat) :=
  total (List.range m) (fun j=>cell (g j*pp (j*5^n)) i)

theorem spread (n : Nat) (g : Nat → Nat) (ok:∀ j,bounded (g j) u) (lt : m*u<base) :
    bounded (stack n m g) (m*u) ∧ ∀ i, cell (stack n m g) i =levy n m i g :=
  pile _ (fun j => shiftBound (ok j) (j*5^n)) lt

def channel (n r k j : Nat) := kernel n (if j=2 then r+1 else r)*k
theorem step (n r k : Nat) :
    kernel (n+1) (r+1)*k = stack n 5 (channel n r k) := by
  let p := pp (5^n)
  have u : pp (2*5^n)=p*p := by rw [Nat.two_mul,pp_add]
  have v : pp (3*5^n)=p*p*p := by rw [show 3*5^n=2*5^n+5^n by omega,pp_add,u]
  have w : pp (4*5^n)=p*p*p*p := by rw [show 4*5^n=3*5^n+5^n by omega,pp_add,v]
  rw [kernel,stack,show List.range 5=[0,1,2,3,4] from rfl]
  simp only [total_cons,total_nil,channel,show pp 0=1 from rfl,Nat.zero_mul,Nat.one_mul,u,v,w,
    show (0:Nat)≠2 by decide,show (1:Nat)≠2 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠2 by decide,↓reduceIte,Nat.add_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul]
  dsimp only [p];ac_rfl

theorem broad (n k : Nat) : box (n+1)*k = stack n 3 (fun _ => box n*k) := by
  let p:=pp (5^n)
  have u : pp (2*5^n)=p*p := by rw [Nat.two_mul,pp_add]
  rw [box,stack,show List.range 3=[0,1,2] from rfl]
  simp only [total_cons,total_nil,show pp 0=1 from rfl,Nat.zero_mul,Nat.one_mul,u,Nat.add_zero,
     Nat.mul_one,Nat.mul_add,Nat.add_mul]
  dsimp only [p];ac_rfl

def limit (n:Nat) := 5^n*511
theorem lim6 (hn : n≤6) : limit n ≤ half := by
  have t:=Nat.pow_le_pow_right (show 5>0 by decide) hn;unfold limit half;omega
theorem lims (n:Nat) : 5*limit n=limit (n+1) := by
  rw [limit,limit,Nat.pow_succ',Nat.mul_assoc]
theorem room (hn:n+1≤6) : 5*limit n < base := by
  rw [lims];exact Nat.lt_of_le_of_lt (lim6 hn) (by decide)
theorem weight {x u v : Nat} (hx:bounded x u) (h:u≤v) : bounded x v :=
  fun i=>Nat.le_trans (hx i) h

theorem prices (hk:bounded k 511) (hn:n≤6) (r:Nat) :
    bounded (kernel n r*k) (limit n) := by
  induction n generalizing r with
  | zero =>
    rw [kernel,Nat.one_mul];exact hk
  | succ n ih =>
    cases r with
    | zero =>
      rw [kernel,Nat.mul_comm]
      exact weight (shiftBound hk _) (by unfold limit;have p : 0<5^(n+1):=Nat.pow_pos (by decide);omega)
    | succ r =>
      rw [step,←lims]
      exact (spread n (channel n r k) (fun j=>ih (by omega) _) (room hn)).1

theorem shared (hk:bounded k 511) (hn:n+1≤6) :
    bounded (box n*k) (limit n) ∧
    cell (box (n+1)*k) = fun i=>levy n 3 i (fun _=>box n*k) := by
  have bh : ∀ l ≤ 6, bounded (box l*k) (limit l) := by
    intro l hl
    induction l with
    | zero => rw [box,Nat.one_mul];exact hk
    | succ l ih =>
      rw [broad,←lims];have p:=room hl
      exact weight (spread l (fun _=>box l*k) (fun _=>ih (by omega)) (show 3*limit l<base by omega)).1
        (by omega)
  have e:=bh n (by omega)
  rw [broad];have p:=room hn
  exact ⟨e,funext (spread n (fun _=>box n*k) (fun _=>e) (show 3*limit n<base by omega)).2⟩

theorem local5 (hk:bounded k 511) (hn:n+1≤6) (r i:Nat) :
    cell (kernel (n+1) (r+1)*k) i = levy n 5 i (channel n r k) := by
  rw [step]
  exact (spread n (channel n r k) (fun _=>prices hk (by omega) _) (room hn)).2 i


def cost (n k o x : Nat) := cell k (o+key n x)
def income (n k o x r : Nat) :=
 total (List.range (3^n)) (fun t => if dist n x t ≤ r then cost n k o t else 0)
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
theorem cost_step (n k o j t:Nat) (ht:t<3^n) :
    cost (n+1) k o (j*3^n+t) = cost n k (o+j*5^n) t := by
  have pos:0<3^n:=Nat.pow_pos (by decide)
  unfold cost
  rw [key,Nat.add_comm (j*3^n) t,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ht,
      Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt ht,Nat.zero_add]
  congr 1;omega
theorem entire (hk:bounded k 511) (hn:n≤6) (o : Nat) :
    total (List.range (3^n)) (cost n k o) = cell (box n*k) (o+top n) := by
  induction n generalizing o with
  | zero =>
    rw [box,top,Nat.one_mul,Nat.pow_zero,show List.range 1=[0] from rfl]
    simp only [cost,key,total_cons,total_nil,Nat.add_zero]
  | succ n ih =>
    rw [bank,(shared hk hn).2]
    let f := fun j=>cell (box n*k*pp (j*5^n)) (o+top (n+1))
    have e:total (List.range 3) f = total (List.range 3) (fun j=> f (2-j)) := by
      rw [show List.range 3=[0,1,2] from rfl]
      simp only [total_cons,total_nil,show (2:Nat)-0=2 from rfl,show (2:Nat)-1=1 from rfl,
       Nat.sub_self,Nat.add_zero]
      omega
    change _=total (List.range 3) f;rw [e]
    apply total_eq;intro j hj
    have a: j<3 := List.mem_range.mp hj
    have eq : o+top (n+1)=o+j*5^n+top n+(2-j)*5^n := by
      rw [top,Nat.sub_mul]; have e:=Nat.mul_le_mul_right (5^n) (show j≤2 by omega);omega
    dsimp only [f]
    rw [eq,dshift,←ih (by omega)]
    apply total_eq;intro t ht;exact cost_step _ _ _ _ _ (List.mem_range.mp ht)

theorem budget (hk:bounded k 511) (hn:n≤6) :
    total (List.range (3^n)) (cost n k 0) = bill n k := by
  simpa only [Nat.zero_add,bill] using entire hk hn 0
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
theorem at0 (hx:x<3^n) (o k:Nat) :
    income n k o x 0 ≤ cell (kernel n 0*k) (o+top n+key n x) := by
  have kz : kernel n 0=pp (top n) := by cases n with
    | zero=>rfl
    | succ n=>rw [kernel]
  rw [kz,Nat.mul_comm,show o+top n+key n x=o+key n x+top n by omega,dshift]
  unfold income
  apply Nat.le_trans (spike _ List.nodup_range x _ ?_)
  · split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  intro t ht ne
  apply if_neg; intro h
  exact ne (OldTwelve.Rich.identical hx (List.mem_range.mp ht) (Nat.eq_zero_of_le_zero h)).symm

end K3.OldPacket
