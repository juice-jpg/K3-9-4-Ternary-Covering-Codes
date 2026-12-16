import TideInvoice
import FairZone
import SixBill
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Cove
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1400000
open K3.OldPacket K3.OldSheet K3.OldTide
variable {n m a b c d x y z i j t s l r k p q u : Nat} {cs ds H M C D : List Nat} {f:Nat→Nat}
variable {v:Quad}
def need (a:Nat) := if a<2 then 5-a else 4-a
def req (H:List Nat) (i a:Nat) := need (hits H i a)
def dueTax (H:List Nat) (s:Nat) := total (List.range 8) (fun i=> req H i 0*T s i 0 + req H i 1*T s i 1 +req H i 2*T s i 2)
structure Live (H M:List Nat):Prop where
  high : Good 8 H
  mid : Good 8 M
  len : M.length=11
  needM : ∀ i<8,∀ a<3,req H i a≤hits M i a
  cover : ∀ t<3^8, (∃ x∈H,dist 8 x t≤4) ∨ (∃ x∈M,dist 8 x t≤3)

theorem Live.image (B:Live H M) (I:Iso 8 f):Live (H.map f) (M.map f):=by
  have good {C:List Nat} (g:Good 8 C):Good 8 (C.map f):=by
    intro x m;obtain ⟨y,h,rfl⟩:=List.mem_map.mp m;exact I.valid _ (g _ h)
  refine ⟨good B.high,good B.mid,by rw [List.length_map,B.len],?_,?_⟩
  · intro i hi a ha
    obtain ⟨j,hj,b,hb,t⟩:=backward I hi ha
    rw [req,hits,hits,recall B.high t,recall B.mid t]
    exact B.needM _ hj _ hb
  intro t ht
  obtain ⟨v,hv,rfl⟩:=I.onto _ ht
  rcases B.cover _ hv with ⟨x,m,g⟩|⟨x,m,g⟩
  · exact .inl ⟨_,List.mem_map_of_mem m,by rw [I.dists _ _ (B.high _ m) hv];assumption⟩
  · exact .inr ⟨_,List.mem_map_of_mem m,by rw [I.dists _ _ (B.mid _ m) hv];assumption⟩

theorem Live.reorder (B:Live H M) (e:H.Perm C) : Live C M := by
  refine ⟨(fun _ h=>B.high _ (e.mem_iff.mpr h)),B.mid,B.len,?_,?_⟩
  · intro i hi a ha;rw [req,hits,←total_perm e];exact B.needM _ hi _ ha
  intro t ht
  rcases B.cover _ ht with ⟨x,m,h⟩|g
  · exact .inl ⟨x,e.mem_iff.mp m,h⟩
  · exact .inr g

theorem Live.levy (B:Live H M) (s:Nat) : dueTax H s≤total M (duty s 8):=by
  rw [total_eq M _ _ (fun x m=>dutyForm s 8 x (B.mid x m)),total_swap _ _ (fun x i=>T s i (byPlace x i))]
  apply total_le
  intro i mi
  change _≤toll M s i
  rw [price]
  have h:=B.needM i (List.mem_range.mp mi)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (h 0 (by decide))) (Nat.mul_le_mul_right _ (h 1 (by decide)))) (Nat.mul_le_mul_right _ (h 2 (by decide)))

def collected (H:List Nat) (p r:Nat) := total H (fun x=>cell (wave 8 p 8 r) x)
theorem Live.paid (B:Live H M) (hk:bounded k 511) :
    due 8 k ≤ collected H k 4 + collected M k 3 := by
  let gain:=fun r x t=>if dist 8 x t≤r then cell k t else 0
  have take {L:List Nat} (g:Good 8 L) (r:Nat) :
      collected L k r=total (List.range (3^8)) (fun t=>total L (fun x=>gain r x t)) := by
    rw [collected,← total_swap L _ (gain r)]
    exact total_eq _ _ _ (fun _ m=>shore hk (by decide : 8≤8) (g _ m) r)
  rw [funds hk (by decide : 8≤8),take B.high,take B.mid,←total_add]
  apply total_le;intro t mt
  have via {y r : Nat} {xs : List Nat} (m:y∈xs) (h:dist 8 y t≤r):
      cell k t ≤ total xs (fun z=>gain r z t) := by
    have g:=term_le_total m (fun z=>gain r z t)
    rwa [show gain r y t=cell k t from if_pos h] at g
  rcases B.cover _ (List.mem_range.mp mt) with ⟨y,m,h⟩|⟨y,m,h⟩
  · have g:=via m h;omega
  · have g:=via m h;omega
structure Offer where
  coins:Nat
  tax:Nat
  lim:Nat
def H3 (v:Quad) := [v.a,v.b,v.c]
def billOk (v:Quad) (d:Offer) :=
 let k:=d.coins
 (k &&& panel 6561 511 == k) && decide (d.lim < half) &&
 fit 6561 (OldTide.board 8 k d.tax 3) d.lim &&
 decide (collected (H3 v) k 4+11*d.lim<due 8 k+dueTax (H3 v) d.tax)
def Empty (v:Quad):=∀{M:List Nat},Live (H3 v) M→False
theorem closeBill (d:Offer) (t:billOk v d=true) : Empty v := by
  intro M B
  simp only [billOk,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  obtain ⟨⟨⟨sig,sl⟩,v0⟩,e⟩:=t
  have hk:=clean (p:=511) sig (by decide)
  have z:=carry hk (by decide : 8≤8) B.mid v0 sl
  rw [B.len] at z
  have l:=B.levy d.tax
  have g:=B.paid hk
  unfold collected at g e
  omega
#print axioms closeBill
end K3.Fair.Cove
