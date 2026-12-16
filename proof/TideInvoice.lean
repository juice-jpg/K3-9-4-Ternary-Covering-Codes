import TideSurge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTide
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1400000
open K3.OldPacket
variable {m i j c n q u x y z b p r o k v s : Nat}

structure Bounded (n x b:Nat) : Prop where
 lim : bounded x b
 stop : ∀ i,3^n≤i → cell x i=0
def layer (n:Nat) (f:Nat→Nat) := total (List.range 3) (fun j=>f j*pp (j*3^n))

theorem sole {f:Nat→Nat} (h:∀j,Bounded n (f j) b) (i j:Nat)
    (ne : j≠i/3^n) : cell (f j*pp (j*3^n)) i=0 := by
  by_cases lt:i<j*3^n
  · exact belowShift _ lt
  have ja:j≤i/3^n:= (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr (by omega)
  have e: (j+1)*3^n≤i:=(Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mp (by omega)
  rw [Nat.succ_mul] at e
  rw [show i=i-j*3^n+j*3^n by omega]
  rw [dshift,(h j).stop _ (by omega)]

theorem compose {f:Nat→Nat} (h:∀ j,Bounded n (f j) b) (lim:3*b<base) :
    Bounded (n+1) (layer n f) b ∧
    ∀j<3,∀ i<3^n,cell (layer n f) (i+j*3^n)=cell (f j) i := by
  have e:=(pile (m:=3) (fun j=> f j*pp (j*3^n)) (fun j=>shiftBound (h j).lim _) lim).2
  have u (i:Nat) :
      cell (layer n f) i ≤cell (f (i/3^n)*pp ((i/3^n)*3^n)) i:=by
    rw [layer,e]
    exact spike _ List.nodup_range _ _ (fun j _ ne=>sole h i j ne)
  constructor
  · constructor
    · exact fun i=>Nat.le_trans (u i) (shiftBound (h _).lim _ _)
    intro i hi
    rw [layer,e]
    have y:3≤i/3^n := (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mpr (by rwa [Nat.pow_succ'] at hi)
    have z:=total_eq (List.range 3) (fun j=>cell (f j*pp (j*3^n)) i) (fun _=>0)
      (fun j m=>sole h i j (by have w:=List.mem_range.mp m;omega))
    rw [z,total_const,Nat.mul_zero]
  · intro j hj i hi
    have z:=(u (i+j*3^n))
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hi,Nat.zero_add,dshift] at z
    apply Nat.le_antisymm z
    rw [layer,e]
    have v:=term_le_total (List.mem_range.mpr hj)
      (fun l=>cell (f l*pp (l*3^n)) (i+j*3^n))
    rw [dshift] at v;exact v

def invoice (s:Nat) : Nat→Nat
 | 0=>0
 | n+1=> layer n (fun j=>invoice s n+panel (3^n) (T s n j))
theorem taxPanel (s n j:Nat) : Bounded n (panel (3^n) (T s n j)) 262143 := by
  have h:=taxSmall s n j
  have e:T s n j<base:=by unfold base;omega
  constructor
  · intro i;rw [dpanel _ _ _ e];split <;> omega
  intro i g;rw [dpanel _ _ _ e,if_neg (by omega)]
theorem mult (n s:Nat) (hn:n≤8) :
    Bounded n (invoice s n) (n*262143) ∧
    ∀ x<3^n,cell (invoice s n) x=duty s n x := by
  induction n with
  | zero =>
    simp only [invoice,duty ,Nat.zero_mul]
    exact ⟨⟨fun i=>by simp [cell],fun i _=>by simp [cell]⟩,fun x _=>by simp [cell]⟩
  | succ n ih =>
    obtain ⟨b,g⟩:=ih (by omega)
    have l : n*262143+262143<base:=by unfold base;omega
    have h(j:Nat):Bounded n (invoice s n+panel (3^n) (T s n j)) (n*262143+262143) := by
      obtain ⟨v,r⟩:=OldPacket.block b.lim (taxPanel s n j).lim l
      exact ⟨v,fun i u=>by rw [r,b.stop _ u,(taxPanel s n j).stop _ u]⟩
    obtain ⟨p,c⟩:=compose h (by unfold base;omega)
    rw [invoice,Nat.succ_mul]
    refine ⟨p,?_⟩
    intro x hx
    have sm:x/3^n<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
    have rem:x%3^n<3^n:=Nat.mod_lt _ (Nat.pow_pos (by decide))
    have fix:x=x%3^n+x/3^n*3^n:=by rw [Nat.mul_comm (x/3^n),Nat.mod_add_div]
    conv=> lhs;arg 2;rw [fix]
    rw [duty,c _ (by omega) _ rem,(OldPacket.block b.lim (taxPanel s n (x/3^n)).lim l).2,
        g _ rem,dpanel _ _ _ (Nat.lt_of_le_of_lt (taxSmall _ _ _) (by decide)),if_pos rem]



def board (n p s r:Nat) := wave n p n r + invoice s n
theorem boardCell (hp:bounded p 511) (hn:n≤8) (s r:Nat) :
    bounded (board n p s r) half ∧ ∀ x<3^n, cell (board n p s r) x=cell (wave n p n r) x+duty s n x := by
  have g:=room8 hn
  obtain ⟨b,e⟩:=mult n s hn
  obtain ⟨m,h⟩:=OldPacket.block (waveBound hp hn n r) b.lim (by unfold base;omega)
  refine ⟨weight m (by unfold half;omega),?_⟩
  intro x hx
  rw [board,h,e _ hx]
theorem carry {xs:List Nat} (hp:bounded p 511) (hn:n≤8) (g:Good n xs)
   (chk:fit (3^n) (board n p s r) b=true) (size:b<half) :
   total xs (fun x=>cell (wave n p n r) x) + total xs (duty s n) ≤ xs.length*b := by
  obtain ⟨m,h⟩:=boardCell hp hn s r
  rw [←total_add,←total_const]
  apply total_le
  intro x hx
  rw [←h _ (g _ hx)];exact accepted chk m size _

#print axioms carry
end K3.OldTide
