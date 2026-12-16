import InletPlace
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fjord
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.Fair.Cove (H3)
open K3.Fair.Inlet (counts)
variable {n m a b c d x y z w i j t s l r k p q u : Nat} {cs ds H M C D P V U : List Nat} {f:Nat→Nat}
variable {v:Quad}
def large (v:Quad) := [v.a,v.b,v.d]
def minHits (mode h:Nat) :=
 if mode=0 then Cove.need h else
 if mode=1 then (if h=0 then 2 else 1) else
 if h=0 then 1 else 0
def quota (mode:Nat)(v:Quad)(i a:Nat) := minHits mode (hits (H3 v) i a)-qty i a v.d
def Demand (mode:Nat)(v:Quad)(C:List Nat):=∀i<6,∀a<3,quota mode v i a≤hits C i a
structure Live (v:Quad) (P V U:List Nat):Prop where
 fit : OldCut.Can (large v) (v.c::(P++V)) U
 good : GoodQ 729 v
 all : Demand 0 v (P++V++U)
 pit : Demand 1 v P
 mate : Demand 2 v V
def Empty (v:Quad):=∀{P V U:List Nat},P.length=4→V.length=1→U.length=5→Live v P V U→False

theorem three (g:GoodQ 729 v):Good 6 (H3 v):=by
  intro x m;simp only [H3,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact g.1
  · exact g.2.1
  · exact g.2.2.1
theorem Demand.move (h:Demand m v C)(g:GoodQ 729 v)(gC:Good 6 C) (I:Iso 6 f):
    Demand m (v.app f) (C.map f):=by
  intro i hi a ha
  obtain ⟨j,hj,b,hb,e⟩:=backward I hi ha
  change minHits m (total ((H3 v).map f) (qty i a)) - qty i a (f v.d) ≤ total (C.map f) (qty i a)
  rw [recall (three g) e,e _ g.2.2.2,recall gC e]
  exact h _ hj _ hb
theorem Live.pgood (B:Live v P V U) : Good 6 P:= by
  intro x m;exact B.fit.mid _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m)))
theorem Live.vgood (B:Live v P V U) : Good 6 V:= by
  intro x m;exact B.fit.mid _ (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr m)))
theorem Live.image (B:Live v P V U)(I:Iso 6 f):Live (v.app f) (P.map f) (V.map f) (U.map f):=by
  have g:=B.good
  have r:=B.fit.image I
  have e:=B.all.move g (One.append (One.append B.pgood B.vgood) B.fit.low) I
  simp only [List.map_cons,List.map_append] at r e
  exact ⟨r,⟨I.valid _ g.1,I.valid _ g.2.1,I.valid _ g.2.2.1,I.valid _ g.2.2.2⟩,
    e,B.pit.move g B.pgood I,B.mate.move g B.vgood I⟩
def dutyAmt (m:Nat)(v:Quad)(s:Nat):=total (List.range 6) (fun i=>
 quota m v i 0 * T s i 0 +quota m v i 1 * T s i 1 +quota m v i 2 * T s i 2)
theorem Demand.levy (h:Demand m v C) (g:Good 6 C) (s:Nat) :
    dutyAmt m v s≤total C (duty s 6):=by
  rw [total_eq C _ _ (fun x t=>dutyForm s 6 x (g x t)),total_swap _ _ (fun x i=>T s i (byPlace x i))]
  apply total_le
  intro i mi
  change _≤toll C s i
  rw [price]
  have k:=h i (List.mem_range.mp mi)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (k 0 (by decide))) (Nat.mul_le_mul_right _ (k 1 (by decide)))) (Nat.mul_le_mul_right _ (k 2 (by decide)))
def take (C:List Nat) (k r:Nat) := total C (fun x=>cell (wave 6 k 6 r) x)
theorem Live.paid (B:Live v P V U)(hk:bounded k 511):
    due 6 k ≤ take (large v) k 3+take (v.c::(P++V)) k 2+take U k 1:=by
  let gain:=fun r x t=>if dist 6 x t≤r then cell k t else 0
  have eq {L:List Nat} (g:Good 6 L) (r:Nat) :
      take L k r=total (List.range (3^6)) (fun t=>total L (fun x=>gain r x t)) := by
    rw [take,← total_swap L _ (gain r)]
    exact total_eq _ _ _ (fun _ m=>shore hk (by decide : 6≤8) (g _ m) r)
  rw [funds hk (by decide : 6≤8),eq B.fit.high,eq B.fit.mid,eq B.fit.low,←total_add,←total_add]
  apply total_le;intro t mt
  have via {y r : Nat} {xs : List Nat} (m:y∈xs) (h:dist 6 y t≤r):
      cell k t ≤ total xs (fun z=>gain r z t) := by
    have g:=term_le_total m (fun z=>gain r z t)
    rwa [show gain r y t=cell k t from if_pos h] at g
  rcases B.fit.cover _ (List.mem_range.mp mt) with ⟨y,m,h⟩|⟨y,m,h⟩|⟨y,m,h⟩
  · have g:=via m h;omega
  · have g:=via m h;omega
  · have g:=via m h;omega

def grid (k s t:Nat) := OldTide.board 6 k s 2+OldTide.invoice t 6
theorem roll (hk:bounded k 511) (g:Good 6 C) (ok:fit 729 (grid k s t) m=true) (sl:m<half):
    take C k 2+total C (duty s 6)+total C (duty t 6)≤C.length*m:=by
  have b:=OldTide.waveBound (p:=k) hk (i:=6) (by decide) 6 2
  have i:=(OldTide.mult 6 s (by decide)).1.lim
  have j:=OldTide.mult 6 t (by decide)
  have a:=OldPacket.block (OldPacket.block b i (by decide)).1 j.1.lim (by decide)
  have d:=accepted ok (weight a.1 (by decide)) sl
  rw [take,←total_add,←total_add,←total_const]
  apply total_le
  intro x mx
  have z:=d x
  rw [grid,OldTide.board,a.2,(OldTide.mult 6 t (by decide)).2 _ (g _ mx)] at z
  rw [←(OldTide.boardCell hk (by decide:6≤8) s 2).2 _ (g _ mx)]
  exact z
structure Bill where
 k:Nat
 s:Nat
 t:Nat
 u:Nat
 p:Nat
 v:Nat
 l:Nat
def ready (v:Quad)(B:Bill):=
 (B.k &&& panel 729 511 == B.k) && decide (B.p<half ∧ B.v<half ∧ B.l<half) &&
 fit 729 (grid B.k B.s B.t) B.p &&
 fit 729 (grid B.k B.s B.u) B.v &&
 fit 729 (OldTide.board 6 B.k B.s 1) B.l &&
 decide (take (large v) B.k 3+cell (wave 6 B.k 6 2) v.c + 4*B.p+B.v+5*B.l <
    due 6 B.k + dutyAmt 0 v B.s + dutyAmt 1 v B.t + dutyAmt 2 v B.u)
theorem finish (B:Bill)(h:ready v B=true):Empty v:=by
  intro P V U l m n L
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨sig,sp,sv,sl⟩,p⟩,q⟩,r⟩,z⟩:=h
  have hk:=clean (p:=511) sig (by decide)
  have e:=L.paid hk
  have t0:=L.all.levy (One.append (One.append L.pgood L.vgood) L.fit.low) B.s
  have t1:=L.pit.levy L.pgood B.t
  have t2:=L.mate.levy L.vgood B.u
  have f:=roll hk L.pgood p sp
  have g:=roll hk L.vgood q sv
  have l0:=carry hk (by decide:6≤8) L.fit.low r sl
  rw [l] at f;rw [m] at g;rw [n] at l0
  simp only [take,total_cons,total_append] at t0 e f g z
  omega
#print axioms finish
inductive Catalogue where
 | leaf (b c d:Nat)
 | cut (z:Nat) (a b:Catalogue)
def num (v:Quad):= (v.b*729+v.c)*729+v.d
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

end K3.Fair.Fjord
