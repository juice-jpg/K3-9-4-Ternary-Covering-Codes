import InletGate
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Lagoon
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
structure Live (x:Nat) (M L:List Nat):Prop where
 high:x<3^7
 mid:Good 7 M
 low:Good 7 L
 m:M.length=5
 l:L.length=8
 rich:∀i<7,∀a<3,4≤qty i a x+hits M i a+hits L i a
 depth:∀i<7,∀a<3,qty i a x=0→7≤2*hits M i a+hits L i a
 cover:∀t<3^7,dist 7 x t≤4 ∨ (∃ y∈M, dist 7 y t≤3) ∨ (∃ z∈L,dist 7 z t≤2)
theorem Live.image (B:Live x M L)(I:Iso 7 f) : Live (f x) (M.map f) (L.map f):=by
  have im {C:List Nat}(g:Good 7 C) : Good 7 (C.map f):=by
    intro w h;obtain ⟨y,m,rfl⟩:=List.mem_map.mp h;exact I.valid _ (g _ m)
  refine ⟨I.valid _ B.high,im B.mid,im B.low,by rw [List.length_map,B.m],by rw [List.length_map,B.l],?_,?_,?_⟩
  · intro i hi a ha
    obtain ⟨j,hj,b,hb,t⟩:=backward I hi ha
    rw [t _ B.high,hits,hits,recall B.mid t,recall B.low t]
    exact B.rich _ hj _ hb
  · intro i hi a ha
    obtain ⟨j,hj,b,hb,t⟩:=backward I hi ha
    rw [t _ B.high,hits,hits,recall B.mid t,recall B.low t]
    exact B.depth _ hj _ hb
  intro t ht
  obtain ⟨w,hw,rfl⟩:=I.onto _ ht
  rcases B.cover _ hw with h|⟨a,ma,h⟩|⟨a,ma,h⟩
  · exact .inl (by rwa [I.dists _ _ B.high hw])
  · exact .inr (.inl ⟨_,List.mem_map_of_mem ma,by rwa [I.dists _ _ (B.mid _ ma) hw]⟩)
  exact .inr (.inr ⟨_,List.mem_map_of_mem ma,by rwa [I.dists _ _ (B.low _ ma) hw]⟩)
theorem Live.rearrange (B:Live x M L)(h:M.Perm C):Live x C L:=by
  refine ⟨B.high,fun _ m=>B.mid _ (h.mem_iff.mpr m),B.low,h.length_eq.symm.trans B.m,B.l,?_,?_,?_⟩
  · intro i hi a ha;rw [hits,←total_perm h];exact B.rich _ hi _ ha
  · intro i hi a ha;rw [hits,←total_perm h];exact B.depth _ hi _ ha
  intro t ht
  rcases B.cover t ht with n|⟨u,hu,n⟩|n
  · exact .inl n
  · exact .inr (.inl ⟨_,h.mem_iff.mp hu,n⟩)
  exact .inr (.inr n)

def small (v:Quad):=[v.b,v.c,v.d]
def point (m i a x:Nat) (C:List Nat) :=
 if m=0 then 4-qty i a x-hits C i a else
 if qty i a x=0 then 7-2*hits C i a else 0
def bill (m x:Nat)(C:List Nat)(s:Nat):=total (List.range 7) (fun i=>
 point m i 0 x C*T s i 0+point m i 1 x C*T s i 1+point m i 2 x C*T s i 2)
theorem charge {D:List Nat} (g:Good 7 D) (m s:Nat)
    (q:∀i<7,∀a<3,point m i a x C≤hits D i a):bill m x C s ≤total D (duty s 7):=by
  rw [total_eq D _ _ (fun y z=>dutyForm s 7 y (g y z)),total_swap _ _ (fun y i=>T s i (byPlace y i))]
  apply total_le;intro i mi
  change _≤toll D s i
  rw [price]
  have k:=q i (List.mem_range.mp mi)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (k 0 (by decide))) (Nat.mul_le_mul_right _ (k 1 (by decide)))) (Nat.mul_le_mul_right _ (k 2 (by decide)))
theorem middle (B:Live x (C++M) L): Good 7 M:=fun _ m=>B.mid _ (List.mem_append.mpr (.inr m))
theorem Live.levy (B:Live x (C++M) L)(s t:Nat):
    bill 0 x C s + bill 1 x C t ≤
    (total M (duty s 7)+2*total M (duty t 7)) + (total L (duty s 7)+total L (duty t 7)):=by
  have p:=charge (x:=x) (C:=C) (One.append (middle B) B.low) 0 s (by
    intro i hi a ha;have r:=B.rich i hi a ha
    simp only [point,hits,total_append,if_true] at r ⊢
    omega)
  have q:=charge (x:=x) (C:=C) (One.append (One.append (middle B) (middle B)) B.low) 1 t (by
    intro i hi a ha
    by_cases k:qty i a x=0
    · have r:=B.depth i hi a ha k
      simp only [point,Nat.one_ne_zero,if_false,if_pos k,hits,total_append] at r ⊢
      omega
    simp [point,k])
  simp only [total_append] at p q
  omega
def take (C:List Nat)(k r:Nat):=total C (fun y=>cell (wave 7 k 7 r) y)
theorem Live.paid (B:Live x (C++M) L)(hk:bounded k 511):
    due 7 k≤ cell (wave 7 k 7 4) x+take C k 3+take M k 3+take L k 2:=by
  let gain:=fun r y t=>if dist 7 y t≤r then cell k t else 0
  have eq {P:List Nat} (g:Good 7 P) (r:Nat):
      take P k r=total (List.range (3^7)) (fun t=>total P (fun y=>gain r y t)):=by
    rw [take,←total_swap P _ (gain r)]
    exact total_eq _ _ _ (fun _ m=>shore hk (by decide:7≤8) (g _ m) r)
  have a:take (C++M) k 3=take C k 3+take M k 3:=total_append _ _ _
  rw [Nat.add_assoc (cell _ x) _ _,←a,funds hk (by decide:7≤8),shore hk (by decide:7≤8) B.high,
    eq B.mid,eq B.low,←total_add,←total_add]
  apply total_le;intro v mv
  have via {y r:Nat} {xs:List Nat}(m:y∈xs)(h:dist 7 y v≤r):cell k v≤total xs (fun z=>gain r z v):=by
    have g:=term_le_total m (fun z=>gain r z v)
    rwa [show gain r y v=cell k v from if_pos h] at g
  rcases B.cover _ (List.mem_range.mp mv) with m|⟨y,h,t⟩|⟨y,h,t⟩
  · rw [if_pos m];omega
  · have g:=via h t;omega
  have g:=via h t;omega
structure Price where
 k:Nat
 s:Nat
 t:Nat
 m:Nat
 l:Nat
def off (d:Price) := OldTide.board 7 d.k d.s 2+OldTide.invoice d.t 7
def power (d:Price) := OldTide.board 7 d.k d.s 3+OldTide.invoice d.t 7+OldTide.invoice d.t 7
def panel7 := panel 2187 half
theorem within (hx:x<3^7): flag panel7 x:=by
  rw [OldCut.limb,panel7,dpanel _ _ _ (by decide),if_pos hx];exact Nat.le_refl _
variable {d₀:Price}
theorem ceilingL (ok:bounded d₀.k 511)(g:Good 7 L)
    (f:fit 2187 (off d₀) d₀.l=true)(sl:d₀.l<half):
    take L d₀.k 2+total L (duty d₀.s 7)+total L (duty d₀.t 7)≤L.length*d₀.l:=by
  have s:=(mult 7 d₀.s (by decide)).1.lim
  have u:=mult 7 d₀.t (by decide)
  have a:=OldPacket.block (OldPacket.block (waveBound (i:=7) ok (by decide) 7 2) s (by decide)).1 u.1.lim (by decide)
  have l:=accepted f (weight a.1 (by decide)) sl
  rw [take,←total_add,←total_add,←total_const]
  apply total_le;intro x h
  have k:=l x
  rw [off,OldTide.board,a.2,(OldPacket.block (waveBound (i:=7) ok (by decide) 7 2) s (by decide)).2,(mult 7 d₀.s (by decide)).2 _ (g _ h),u.2 _ (g _ h)] at k
  exact k
theorem ceilingM (ok:bounded d₀.k 511)(g:Good 7 M) (mask:∀w∈M,flag p w)
    (f:p &&& OldCut.signed (power d₀) (d₀.m+1)=0)(sm:d₀.m<half):
    take M d₀.k 3+total M (duty d₀.s 7)+2*total M (duty d₀.t 7)≤M.length*d₀.m:=by
  have s:=(mult 7 d₀.s (by decide)).1.lim
  have u:=mult 7 d₀.t (by decide)
  have a:=OldPacket.block (OldPacket.block (waveBound (i:=7) ok (by decide) 7 3) s (by decide)).1 u.1.lim (by decide)
  have b:=OldPacket.block a.1 u.1.lim (by decide)
  have bnd:bounded (power d₀) (half-1):=weight b.1 (by decide)
  rw [Nat.two_mul,←Nat.add_assoc,take,←total_add,←total_add,←total_add,←total_const]
  apply total_le;intro x h
  have k:=OldCut.quota (mask _ h) bnd (by have t:=g _ h;omega) sm f
  rw [power,OldTide.board,b.2,a.2,(OldPacket.block (waveBound (i:=7) ok (by decide) 7 3) s (by decide)).2,(mult 7 d₀.s (by decide)).2 _ (g _ h),u.2 _ (g _ h)] at k
  exact k
def ready (x:Nat) (C:List Nat) (p:Nat) (d:Price) :=
  (d.k &&& panel 2187 511 == d.k) && decide (d.l<half ∧ d.m<half) &&
  fit 2187 (off d) d.l && (p &&& OldCut.signed (power d) (d.m+1) == 0) &&
  decide (cell (wave 7 d.k 7 4) x+take C d.k 3 + (5-C.length)*d.m+8*d.l <
    due 7 d.k + bill 0 x C d.s+bill 1 x C d.t)
theorem paid (B:Live x (C++M) L)(d:Price)(mask:∀w∈M, flag p w)
    (h:ready x C p d=true) : False:=by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨sig,sl,sm⟩,low⟩,mid⟩,z⟩:=h
  have k:=clean (p:=511) sig (by decide)
  have a:=B.levy d.s d.t;have t:=B.paid k
  have l:=ceilingL k B.low low sl
  have m:=ceilingM k (middle B) mask mid sm
  rw [B.l] at l
  have r:=B.m;rw [List.length_append] at r
  rw [show 5-C.length=M.length by omega] at z
  omega
def Empty (v:Quad):=∀{M L},Live v.a (small v++M) L→False
theorem finish (b:Price)(h:ready v.a (small v) panel7 b=true):Empty v:=by
  intro M L B
  exact paid B b (fun _ m=>within (middle B _ m)) h
#print axioms finish
inductive Catalogue where
 | leaf (b c d:Nat)
 | cut (z:Nat) (a b:Catalogue)
def num (v:Quad):= (v.b*2187+v.c)*2187+v.d
def shows (v:Quad):Catalogue→Bool
 | .leaf b c d => v.a==0 && v.b==b && v.c==c && v.d==d
 | .cut z l r => if num v<z then shows v l else shows v r
def Verified (p:Catalogue):=∀v:Quad,shows v p=true→Empty v
theorem Verified.leaf (ok:Empty ⟨0,b,c,d⟩):Verified (.leaf b c d):=by
  intro v h
  cases v
  simp only [shows,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.1.1,h.1.1.2,h.1.2,h.2]
  exact ok
theorem Verified.cut {l r:Catalogue} (p:Verified l)(q:Verified r):Verified (.cut z l r):=by
  intro v h
  rw [shows] at h;split at h
  · exact p _ h
  exact q _ h

end K3.Fair.Lagoon
