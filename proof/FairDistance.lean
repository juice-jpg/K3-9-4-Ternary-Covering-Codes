import ThirteenBalanced
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
def qty (i a x:Nat) : Nat := if byPlace x i=a then 1 else 0
def Enough (n:Nat) (cs:List Nat) := ∀ i<n,∀ a<3,4≤total cs (qty i a)
def Close (n x y z:Nat) : Nat := if dist n x z < dist n y z then 1 else 0
def Edge (n:Nat) (cs:List Nat) := ∀ x<3^n,∀ y<3^n,dist n x y=1 → 4≤total cs (Close n x y)
theorem axis (hx:x<3^n) (hy:y<3^n) (e:dist n x y=1) :
    ∃ i<n,∃a<3,∀z<3^n,Close n x y z=qty i a z := by
  induction n generalizing x y with
  | zero=>cases e
  | succ n ih=>
    obtain ⟨a,x,h,r,rfl⟩:=split1 hx
    obtain ⟨b,y,g,s,rfl⟩:=split1 hy
    rw [dstep _ _ r s] at e
    by_cases ab:a=b
    · subst b
      obtain ⟨i,t,c,u,f⟩:=ih r s (by simpa using e)
      refine ⟨i,by omega,c,u,?_⟩
      intro z hz
      obtain ⟨d,v,_,w,rfl⟩:=split1 hz
      have j:=One.lowPlace (dig n d v) t
      rw [(dig_parts d w).2] at j
      unfold Close qty at *
      simp only [dstep _ _ r w,dstep _ _ s w,Nat.add_lt_add_iff_right,←j]
      exact f _ w
    · have eq:=OldTwelve.Rich.identical r s (by rw [if_neg ab] at e;omega)
      subst y
      refine ⟨n,by omega,a,h,?_⟩
      intro z hz
      obtain ⟨d,v,hd,w,rfl⟩:=split1 hz
      rw [Close,qty,dstep _ _ r w,dstep _ _ r w,byPlace,(dig_parts d w).1,Nat.mod_eq_of_lt hd]
      split <;> split <;> split <;> split <;> omega
theorem enoughEdge (g:Good n cs) (h:Enough n cs) : Edge n cs := by
  intro x hx y hy e
  obtain ⟨i,t,a,b,p⟩:=axis hx hy e
  rw [total_eq _ _ (qty i a) (fun _ m=>p _ (g _ m))]
  exact h _ t _ b
theorem imageEdge (g:Good n cs) (h:Edge n cs) (I:Iso n f) : Edge n (cs.map f) := by
  intro x hx y hy e
  obtain ⟨r,u,rfl⟩:=I.onto _ hx
  obtain ⟨s,v,rfl⟩:=I.onto _ hy
  rw [I.dists _ _ u v] at e
  have t:total (cs.map f) (Close n (f r) (f s))=total cs (Close n r s) := by
    change ((cs.map f).map _).sum=(cs.map _).sum
    rw [List.map_map]
    apply congrArg List.sum;apply List.map_inj_left.mpr;intro z m
    rw [Function.comp_apply,Close,Close,I.dists _ _ u (g _ m),I.dists _ _ v (g _ m)]
  rw [t];exact h _ u _ v e
theorem image (g:Good n cs) (h:Enough n cs) (I:Iso n f) : Enough n (cs.map f) := by
  have z:=imageEdge g (enoughEdge g h) I
  have gg: Good n (cs.map f):=by
    intro x m;obtain ⟨y,my,rfl⟩:=List.mem_map.mp m;exact I.valid _ (g _ my)
  intro i hi a ha
  cases n with
  | zero=>omega
  | succ n=>
    obtain ⟨f,J,t⟩:=One.liftPlace (n:=n) (show i≤n by omega)
    obtain ⟨b,c,w⟩:=Tangent.wheel ha
    have r:0<3^n:=Nat.pow_pos (by decide)
    have p:=imageEdge gg z J _ (dbnd ha r) _ (dbnd w.second r) (by rw [dstep _ _ r r,if_neg w.ab,OldTwelve.Rich.same])
    apply Nat.le_trans p
    change (((cs.map _).map f).map _).sum≤((cs.map _).map _).sum
    rw [List.map_map (l:=cs.map _)]
    apply Nat.le_of_eq;apply congrArg List.sum;apply List.map_inj_left.mpr;intro v m
    rw [Function.comp_apply]
    have e:=t v (gg _ m)
    obtain ⟨d,u,_,k,q⟩:=split1 (J.valid _ (gg _ m))
    rw [q,(dig_parts d k).1] at e
    rw [qty,←e,Close,q,dstep _ _ r k,dstep _ _ r k]
    have ne:=w.ab
    split <;> split <;> split <;> split <;> omega
#print axioms image

theorem sameOrder (h:Enough n cs) (e:cs.Perm ds) : Enough n ds := by
  intro i hi a ha
  rw [←total_perm e];exact h i hi a ha
theorem floor (e:Enough n cs) (hi:i<n) (g:Nat→Nat) :
    4*(g 0+g 1+g 2)≤total cs (fun x=>g (byPlace x i)) := by
  let tax:=fun j x=>qty i j x*g j
  have earn (j:Nat) (hj:j<3) : 4*g j≤total cs (tax j):=by
    unfold tax
    rw [total_mul];exact Nat.mul_le_mul_right _ (e i hi j hj)
  rw [Nat.mul_add,Nat.mul_add]
  have u:=Nat.add_le_add (Nat.add_le_add (earn 0 (by decide)) (earn 1 (by decide))) (earn 2 (by decide))
  rw [←total_add,←total_add] at u
  apply Nat.le_trans u;apply Nat.le_of_eq;apply total_eq
  intro x _
  have j:byPlace x i<3:=Nat.mod_lt _ (by decide)
  rcases (show byPlace x i=0 ∨ byPlace x i=1 ∨ byPlace x i=2 by omega) with p|p|p <;> simp [tax,qty,p]
theorem levy (g:Good n cs) (e:Enough n cs) (s:Nat) :
    4*load s n≤total cs (duty s n) := by
  rw [total_eq cs _ _ (fun x m=>dutyForm s n x (g x m))]
  rw [total_swap _ _ (fun x i=>T s i (byPlace x i)),load,←total_lmul]
  apply total_le;intro i m;exact floor e (List.mem_range.mp m) (T s i)
#print axioms levy
end K3.Fair
