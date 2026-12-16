import FairDistance
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
open K3.OldCut (flag shared atLeast)
def Valid (n:Nat):Prop:=n=5 ∨ n=6
theorem Valid.lim (v:Valid n): n≤6 := by unfold Valid at v;omega
theorem Valid.cap (v:Valid n) : 5^n*255+n*262143 ≤ half-1 := by
  rcases v with rfl|rfl <;> decide
theorem Valid.key (v:Valid n) (hx:x<3^n) : key n x<5^6 :=
  Nat.lt_of_lt_of_le (keyBound _ _ hx) (Nat.pow_le_pow_right (by decide) v.lim)
def live (n:Nat) : Nat :=
  let b:=panel (5^n) half
  b ^^^ (b &&& OldCut.signed (invoice 0 n) 1)
theorem cheap (hk:bounded k 255) (hn:n≤6) (r:Nat) : bounded (kernel n r*k) (5^n*255) := by
  induction n generalizing r with
  | zero=>rw [kernel,Nat.one_mul];exact hk
  | succ n ih=>
    cases r with
    | zero=>
      rw [kernel,Nat.mul_comm]
      exact weight (shiftBound hk _) (by have p:0<5^(n+1):=Nat.pow_pos (by decide);omega)
    | succ r=>
      have t:5^n≤5^5:=Nat.pow_le_pow_right (by decide) (by omega)
      rw [step,Nat.pow_succ',Nat.mul_assoc]
      exact (spread n (channel n r k) (fun j=>ih (by omega) _)
        (by unfold base;omega)).1
def Allowed (n v:Nat) (xs:List Nat) := ∀ x∈xs, flag v (key n x)
theorem beginSet (e:Valid n) (g:Good n cs) : Allowed n (live n) cs := by
  intro x m
  have hx:=g x m
  have h:flag (panel (5^n) half) (key n x) := by
    rw [OldCut.limb,dpanel _ _ _ (by decide),if_pos (keyBound _ _ hx)];exact Nat.le_refl _
  obtain ⟨b,l⟩:=mult n 0 e.lim
  have p:¬flag (OldCut.signed (invoice 0 n) 1) (key n x) := by
    have r:n*262143≤half-1:=by have t:=e.lim;unfold half;omega
    rw [atLeast (weight b.lim r) (e.key hx) (by decide),l x hx,dutyForm _ _ _ hx]
    have eq:total (List.range n) (fun j=>T 0 j (byPlace x j))=total (List.range n) (fun _=>0):=by
      apply total_eq;intro j _
      have t:byPlace x j<3:=Nat.mod_lt _ (by decide)
      simp [T,t]
    rw [eq,total_const,Nat.mul_zero];decide
  unfold flag at *
  have f:(OldCut.signed (invoice 0 n) 1).testBit (24 * key n x + 23) = false:=by simpa using p
  unfold live
  rw [Nat.testBit_xor,Nat.testBit_and,h,f];rfl

def board (n k s r:Nat) := chargeShift n k r+invoice s n
def gain (n k s r x:Nat) := income n k 0 x r+duty s n x
def value (n k s r x:Nat) := influence n k r x+duty s n x
def earned (n k s r:Nat) (xs:List Nat):=total xs (gain n k s r)
def credit (n k s r:Nat) (xs:List Nat):=total xs (value n k s r)
def test (v y c:Nat) := c<half && (v &&& OldCut.signed y (c+1)==0)
def keep (v y request free:Nat) := v &&& OldCut.signed y (min half (request-free))

theorem chip (e:Valid n) (hk:bounded k 255) (r:Nat) :
    bounded (board n k s r) (half-1) ∧
    ∀x<3^n, cell (board n k s r) (key n x)=value n k s r x := by
  have g:bounded (chargeShift n k r) (5^n*255) := by
    intro i;rw [cShift];exact cheap hk e.lim _ _
  have u:=(mult n s e.lim).1.lim
  have cap:=e.cap
  obtain ⟨a,b⟩:=OldPacket.block g u (Nat.lt_of_le_of_lt cap (by decide))
  refine ⟨weight a cap,?_⟩
  intro x hx
  rw [board,b,cShift,(mult n s e.lim).2 x hx];rfl
theorem backing (e:Valid n) (hk:bounded k 255) (hx:x<3^n) :
    gain n k s r x≤value n k s r x := Nat.add_le_add_right (reach (weight hk (by decide)) e.lim hx r) _
theorem bound (e:Valid n) (hk:bounded k 255)
    (g:Good n cs) (ok:Allowed n a cs) (l:test a (board n k s r) t=true) :
    earned n k s r cs≤cs.length*t ∧
    ∀ x∈cs,earned n k s r cs≤gain n k s r x+(cs.length-1)*t := by
  obtain ⟨h,c⟩:=chip (s:=s) e hk r
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at l
  have p (x:Nat) (m:x∈cs) : gain n k s r x≤t := by
    apply Nat.le_trans (backing e hk (g x m))
    rw [←c _ (g x m)]
    exact OldCut.quota (ok x m) h (e.key (g x m)) l.1 l.2
  have u (ds:List Nat) (w:ds⊆cs) : earned n k s r ds≤ds.length*t:=by
    rw [←total_const];exact total_le _ _ _ (fun _ m=>p _ (w m))
  refine ⟨u _ (List.Subset.refl _),?_⟩
  intro x hx
  have v:=u (cs.erase x) (fun _ m=>List.mem_of_mem_erase m)
  rw [List.length_erase_of_mem hx] at v
  rw [earned,total_perm (List.perm_cons_erase hx),total_cons]
  exact Nat.add_le_add_left v _
theorem survives (e:Valid n) (hk:bounded k 255)
    (g:Good n cs) (ok:Allowed n a cs) (p:∀x∈cs, i≤j+gain n k s r x) :
    Allowed n (keep a (board n k s r) i j) cs := by
  obtain ⟨h,c⟩:=chip (s:=s) e hk r
  intro x m
  apply shared (ok x m)
  rw [atLeast h (e.key (g _ m)) (Nat.min_le_left _ _),c _ (g _ m)]
  have l:=p x m
  have w:=backing (s:=s) (r:=r) e hk (g _ m)
  omega
#print axioms survives

theorem credits (e:Valid n) (hk:bounded k 255) (g:Good n cs) :
    earned n k s r cs≤credit n k s r cs :=
  total_le _ _ _ (fun _ h=>backing e hk (g _ h))

open K3.Thirteen (Loose)
structure Case (H M U Z:List Nat) : Prop where
  cover : Loose (H++M) U Z
  full : Enough 5 (H++M++U++Z)
theorem Case.good (B:Case H M U Z) : Good 5 (H++M++U++Z) :=
  One.append (One.append B.cover.good B.cover.mgood) B.cover.lgood
theorem Case.major (B:Case H M U Z) : Good 5 H :=
  fun _ h=>B.cover.good _ (List.mem_append.mpr (.inl h))
theorem Case.mid (B:Case H M U Z) : Good 5 M :=
  fun _ h=>B.cover.good _ (List.mem_append.mpr (.inr h))
theorem Case.due (B:Case H M U Z) (hk:bounded k 255) (s:Nat) :
    bill 5 k +4*load s 5 ≤ credit 5 k s 2 H + earned 5 k s 2 M + earned 5 k s 1 U + earned 5 k s 0 Z := by
  have g:=charge B.cover (weight hk (by decide))
  have l:=levy B.good B.full s
  have c:=credits (s:=s) (r:=2) (.inl rfl) hk B.major
  simp only [total_append] at g l
  unfold earned gain at c ⊢
  simp only [total_add] at c ⊢
  omega
#print axioms Case.due
end K3.Fair
