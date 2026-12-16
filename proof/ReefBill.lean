import LagoonArrow
import SheetRank
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Reef
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
open K3.Fair.Lagoon (Price off power panel7 within ceilingL ceilingM take)
structure Live (M L:List Nat):Prop where
 mid:Good 7 M
 low:Good 7 L
 m:M.length=8
 l:L.length=6
 rich:∀i<7,∀a<3,4≤hits M i a+hits L i a
 depth:∀i<7,∀a<3,7≤2*hits M i a+hits L i a
 cover:∀t<3^7,(∃ y∈M, dist 7 y t≤3) ∨ (∃ z∈L,dist 7 z t≤2)
theorem Live.image (B:Live M L)(I:Iso 7 f) : Live (M.map f) (L.map f):=by
  have im {C:List Nat}(g:Good 7 C) : Good 7 (C.map f):=by
    intro w h;obtain ⟨y,m,rfl⟩:=List.mem_map.mp h;exact I.valid _ (g _ m)
  refine ⟨im B.mid,im B.low,by rw [List.length_map,B.m],by rw [List.length_map,B.l],?_,?_,?_⟩
  · intro i hi a ha
    obtain ⟨j,hj,b,hb,t⟩:=backward I hi ha
    rw [hits,hits,recall B.mid t,recall B.low t]
    exact B.rich _ hj _ hb
  · intro i hi a ha
    obtain ⟨j,hj,b,hb,t⟩:=backward I hi ha
    rw [hits,hits,recall B.mid t,recall B.low t]
    exact B.depth _ hj _ hb
  intro t ht
  obtain ⟨w,hw,rfl⟩:=I.onto _ ht
  rcases B.cover _ hw with ⟨a,ma,h⟩|⟨a,ma,h⟩
  · exact .inl ⟨_,List.mem_map_of_mem ma,by rwa [I.dists _ _ (B.mid _ ma) hw]⟩
  exact .inr ⟨_,List.mem_map_of_mem ma,by rwa [I.dists _ _ (B.low _ ma) hw]⟩
theorem Live.rearrange (B:Live M L)(h:M.Perm C):Live C L:=by
  refine ⟨fun _ m=>B.mid _ (h.mem_iff.mpr m),B.low,h.length_eq.symm.trans B.m,B.l,?_,?_,?_⟩
  · intro i hi a ha;rw [hits,←total_perm h];exact B.rich _ hi _ ha
  · intro i hi a ha;rw [hits,←total_perm h];exact B.depth _ hi _ ha
  intro t ht
  rcases B.cover t ht with ⟨u,hu,n⟩|n
  · exact .inl ⟨_,h.mem_iff.mp hu,n⟩
  exact .inr n
def point (m i a:Nat) (C:List Nat) :=
 if m=0 then 4-hits C i a else 7-2*hits C i a
def bill (m:Nat)(C:List Nat)(s:Nat):=total (List.range 7) (fun i=>
 point m i 0 C*T s i 0+point m i 1 C*T s i 1+point m i 2 C*T s i 2)
theorem charge {D:List Nat} (g:Good 7 D) (m s:Nat)
    (q:∀i<7,∀a<3,point m i a C≤hits D i a):bill m C s ≤total D (duty s 7):=by
  rw [total_eq D _ _ (fun y z=>dutyForm s 7 y (g y z)),total_swap _ _ (fun y i=>T s i (byPlace y i))]
  apply total_le;intro i mi
  change _≤toll D s i
  rw [price]
  have k:=q i (List.mem_range.mp mi)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (k 0 (by decide))) (Nat.mul_le_mul_right _ (k 1 (by decide)))) (Nat.mul_le_mul_right _ (k 2 (by decide)))
theorem middle (B:Live (C++M) L): Good 7 M:=fun _ m=>B.mid _ (List.mem_append.mpr (.inr m))
theorem Live.levy (B:Live (C++M) L)(s t:Nat):
    bill 0 C s + bill 1 C t ≤
    (total M (duty s 7)+2*total M (duty t 7)) + (total L (duty s 7)+total L (duty t 7)):=by
  have p:=charge (C:=C) (One.append (middle B) B.low) 0 s (by
    intro i hi a ha;have r:=B.rich i hi a ha
    simp only [point,hits,total_append,if_true] at r ⊢
    omega)
  have q:=charge (C:=C) (One.append (One.append (middle B) (middle B)) B.low) 1 t (by
    intro i hi a ha
    have r:=B.depth i hi a ha
    simp only [point,Nat.one_ne_zero,if_false,hits,total_append] at r ⊢
    omega)
  simp only [total_append] at p q
  omega

theorem Live.paid (B:Live (C++M) L)(hk:bounded k 511):
    due 7 k≤take C k 3+take M k 3+take L k 2:=by
  let gain:=fun r y t=>if dist 7 y t≤r then cell k t else 0
  have eq {P:List Nat} (g:Good 7 P) (r:Nat):
      take P k r=total (List.range (3^7)) (fun t=>total P (fun y=>gain r y t)):=by
    rw [take,←total_swap P _ (gain r)]
    exact total_eq _ _ _ (fun _ m=>shore hk (by decide:7≤8) (g _ m) r)
  have a:take (C++M) k 3=take C k 3+take M k 3:=total_append _ _ _
  rw [←a,funds hk (by decide:7≤8),eq B.mid,eq B.low,←total_add]
  apply total_le;intro v mv
  have via {y r:Nat} {xs:List Nat}(m:y∈xs)(h:dist 7 y v≤r):cell k v≤total xs (fun z=>gain r z v):=by
    have g:=term_le_total m (fun z=>gain r z v)
    rwa [show gain r y v=cell k v from if_pos h] at g
  rcases B.cover _ (List.mem_range.mp mv) with ⟨y,h,t⟩|⟨y,h,t⟩
  · have g:=via h t;omega
  have g:=via h t;omega
def ready (C:List Nat) (p:Nat) (d:Price) :=
  (d.k &&& panel 2187 511 == d.k) && decide (d.l<half ∧ d.m<half) &&
  fit 2187 (off d) d.l && (p &&& OldCut.signed (power d) (d.m+1) == 0) &&
  decide (take C d.k 3 + (8-C.length)*d.m+6*d.l <
    due 7 d.k + bill 0 C d.s+bill 1 C d.t)

theorem paid (B:Live (C++M) L)(d:Price)(mask:∀w∈M, flag p w)
    (h:ready C p d=true) : False:=by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨sig,sl,sm⟩,low⟩,mid⟩,z⟩:=h
  have k:=clean (p:=511) sig (by decide)
  have a:=B.levy d.s d.t;have t:=B.paid k
  have l:=ceilingL k B.low low sl
  have m:=ceilingM k (middle B) mask mid sm
  rw [B.l] at l
  have r:=B.m;rw [List.length_append] at r
  rw [show 8-C.length=M.length by omega] at z
  omega

def Risk (v:Quad):=∃M L,Live (row v++M) L
def Empty (v:Quad):=¬ Risk v
theorem finish (b:Price)(h:ready (row v) panel7 b=true):Empty v:=by
  rintro ⟨M,L,B⟩
  exact paid B b (fun _ m=>within (middle B _ m)) h
#print axioms finish
inductive Catalogue where
 | leaf (b c d:Nat)
 | cut (z:Nat) (a b:Catalogue)
def num (v:Quad):= (v.b*2187+v.c)*2187+v.d
def shows (v:Quad):Catalogue→Bool
 | .leaf b c d => v.a==0 && v.b==b && v.c==c && v.d==d
 | .cut z l r => if num v<z then shows v l else shows v r
def Verified (A:Quad→Prop)(p:Catalogue):=∀v:Quad,shows v p=true→A v
variable {A:Quad→Prop}
theorem Verified.leaf (ok:A ⟨0,b,c,d⟩):Verified A (.leaf b c d):=by
  intro v h
  cases v
  simp only [shows,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1.1.1,h.1.1.2,h.1.2,h.2]
  exact ok
theorem Verified.cut {l r:Catalogue} (p:Verified A l)(q:Verified A r):Verified A (.cut z l r):=by
  intro v h
  rw [shows] at h;split at h
  · exact p _ h
  exact q _ h

theorem Verified.change {W:Quad→Prop} {t:Catalogue} (h:Verified A t)
    (f:∀q,A q→W q) : Verified W t:=fun q g=>f q (h _ g)
def Admits (A:Quad→Prop) (q:Quad):=Risk q→A q
theorem Empty.admits (e:Empty v) {A:Quad→Prop}:Admits A v:=fun h=>False.elim (e h)
theorem Verified.admits {t:Catalogue} (h:Verified Empty t){A:Quad→Prop}:
    Verified (Admits A) t := h.change fun _ e=>e.admits

end K3.Fair.Reef
