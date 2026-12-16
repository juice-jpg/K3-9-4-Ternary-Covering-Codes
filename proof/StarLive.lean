import FairSpread
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Star
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
theorem key_inject (hx:x<3^n) (hy:y<3^n) (e:key n x=key n y): x=y:=by
  induction n generalizing x y with
  | zero =>simp only [Nat.pow_zero] at *;omega
  | succ n ih=>
    obtain ⟨a,s,_,u,rfl⟩:=split1 hx
    obtain ⟨b,t,_,v,rfl⟩:=split1 hy
    rw [key,key,(dig_parts a u).1,(dig_parts a u).2,(dig_parts b v).1,(dig_parts b v).2] at e
    have j:=congrArg (fun x:Nat=>x%5^n) e
    simp only [Nat.mul_comm a _,Nat.mul_comm b _,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (keyBound _ _ u),Nat.mod_eq_of_lt (keyBound _ _ v)] at j
    have w:=ih u v j;subst t
    have q:=Nat.eq_of_mul_eq_mul_right (show 0<5^n from Nat.pow_pos (by decide)) (Nat.add_left_cancel e)
    rw [q]
def offset (x:Nat):=24*key 6 x+23
def zap (v y:Nat):=v ^^^ (v &&& (1 <<< offset y))
def bit (v y:Nat):=v.testBit (offset y)
theorem safeBit (hx:x<3^6) (hy:y<3^6) (e:x≠y) (u:flag a (key 6 x)) :
    flag (zap a y) (key 6 x):=by
  have q:offset y≠offset x:=by
    intro z;unfold offset at z;exact e (key_inject hx hy (by omega))
  change bit (zap a y) x=true
  change bit a x=true at u
  simp only [bit] at u ⊢
  rw [zap,Nat.testBit_xor,Nat.testBit_and,u,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [q]
def up (n:Nat) (f:Nat→Nat):=lift n id f
def adj : Nat→Nat→Nat
 | 0=> up 5 (up 4 (up 3 (up 2 (switch 0))))
 | 1=> up 5 (up 4 (up 3 (switch 1)))
 | 2=> up 5 (up 4 (switch 2))
 | 3=> up 5 (switch 3)
 | _=> switch 4
theorem stepIso (i:Nat) : Iso 6 (adj i):=by
  match i with
  | 0 => exact Iso.lifted idUnit (.lifted idUnit (.lifted idUnit (.lifted idUnit (switching 0))))
  | 1 => exact Iso.lifted idUnit (.lifted idUnit (.lifted idUnit (switching 1)))
  | 2 => exact Iso.lifted idUnit (.lifted idUnit (switching 2))
  | 3 => exact Iso.lifted idUnit (switching 3)
  | _+4 => exact switching 4
def act : List Nat→Nat→Nat
 | []=>id
 | i::js=>act js ∘ adj i
theorem isometry (g:List Nat) : Iso 6 (act g):=by
  induction g with
  | nil=>exact idIso _
  | cons x xs ih=>exact (stepIso x).seq ih
#print axioms safeBit
#print axioms isometry
structure Live (H C M U:List Nat) : Prop where
  fit : OldCut.Can H (C++M) U
  full : Enough 6 (H++(C++M)++U)
theorem Live.left (h:Live H C M U) : Good 6 C:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.mid (h:Live H C M U) : Good 6 M:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (h:Live H C M U) (I:Iso 6 f):Live (H.map f) (C.map f) (M.map f) (U.map f) := by
  have z:=h.fit.image I
  have w:=Fair.image (One.append (One.append h.fit.high h.fit.mid) h.fit.low) h.full I
  simp only [List.map_append] at z w
  exact ⟨z,w⟩
theorem Live.reorder (h:Live H C M U) (p:H.Perm X) : Live X C M U :=
  ⟨h.fit.reorder p,sameOrder h.full ((p.append_right (C++M)).append_right U)⟩
theorem Live.swap (h:Live H C M U) (p:(C++M).Perm (D++X)) : Live H D X U:=by
  refine ⟨⟨h.fit.high,(fun _ m=>h.fit.mid _ (p.mem_iff.mpr m)),h.fit.low,?_⟩,
    sameOrder h.full ((p.append_left H).append_right U)⟩
  intro x hx
  rcases h.fit.cover _ hx with q|⟨y,m,g⟩|q
  · exact .inl q
  · exact .inr (.inl ⟨y,p.mem_iff.mp m,g⟩)
  · exact .inr (.inr q)
theorem Live.claim (h:Live H C M U) (mx:x∈M):Live H (x::C) (M.erase x) U :=
  h.swap (((List.perm_cons_erase mx).append_left C).trans List.perm_middle)
theorem Live.budget (h:Live H C M U) (hk:bounded k 255) (s:Nat) :
    bill 6 k+4*load s 6≤credit 6 k s 3 H+credit 6 k s 2 C+earned 6 k s 2 M+earned 6 k s 1 U:=by
  have g:=OldCut.paid h.fit (weight hk (by decide))
  have l:=levy (One.append (One.append h.fit.high h.fit.mid) h.fit.low) h.full s
  have c:=credits (s:=s) (r:=2) (.inr rfl) hk h.left
  unfold OldCut.fixed OldCut.collects at g
  simp only [total_append] at g l
  unfold credit earned gain value at c ⊢
  simp only [total_add] at c ⊢
  omega
def Known (H C:List Nat) (m u a b:Nat) :=
  ∀ {M U},M.length=m → U.length=u → Live H C M U → Allowed 6 a M ∧ Allowed 6 b U
def Empty (H C:List Nat) (m u:Nat) := ∀ {M U},M.length=m → U.length=u → Live H C M U → False
theorem Known.start : Known H C m u (live 6) (live 6):=by
  intro M U _ _ g
  exact ⟨beginSet (.inr rfl) g.mid,beginSet (.inr rfl) g.fit.low⟩
theorem Known.claim (h:Known H C m u a b) (mx:0<m) (x:Nat):Known H (x::C) (m-1) u a b:=by
  intro M U n l g
  have t:Live H C (x::M) U:=g.swap List.perm_middle.symm
  obtain ⟨r,v⟩:=h (by rw [List.length_cons];omega : (x::M).length=m) l t
  exact ⟨(fun _ y=>r _ (List.mem_cons_of_mem _ y)),v⟩
theorem Known.without (h:Known H C m u a b) (hx:x<3^6) (r:Empty H (x::C) (m-1) u) :
    Known H C m u (zap a x) b:=by
  intro M U n l g
  obtain ⟨p,q⟩:=h n l g
  refine ⟨?_,q⟩
  intro y m
  apply safeBit (g.mid _ m) hx _ (p _ m)
  intro e;subst y
  exact r (by rw [List.length_erase_of_mem m,n]) l (g.claim m)
#print axioms Known.without
end K3.Fair.Star
