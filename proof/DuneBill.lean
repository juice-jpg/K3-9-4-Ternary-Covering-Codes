import CobaltEnd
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
namespace Dune
open K3.Fair.Lagoon (Price off power ceilingM ceilingL within panel7 take)
def costAt (s i:Nat) :=
 let x:=T s i 0
 let y:=T s i 1
 let z:=T s i 2
 3*(x+y+z)-max x (max y z)
def cost (s:Nat):=total (List.range 7) (costAt s)
theorem needed (B:Live M L)(s:Nat): cost s ≤ total M (duty s 7):=by
  rw [total_eq M _ _ (fun y z=>dutyForm s 7 y (B.mid y z)),
      total_swap _ _ (fun y i=>T s i (byPlace y i))]
  apply total_le
  intro i h
  have p:=Marks.exact233 B i (List.mem_range.mp h)
  change costAt s i ≤ toll M s i
  rw [price]
  unfold costAt;dsimp only
  have e:=Nat.le_max_left (T s i 0) (max (T s i 1) (T s i 2))
  have j:=Nat.le_trans (Nat.le_max_left (T s i 1) (T s i 2)) (Nat.le_max_right (T s i 0) _)
  have k:=Nat.le_trans (Nat.le_max_right (T s i 1) (T s i 2)) (Nat.le_max_right (T s i 0) _)
  rcases p with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> omega
theorem deep (B:Live (C++M) L)(t:Nat):
    bill 1 C t ≤ 2*total M (duty t 7) + total L (duty t 7):=by
  have q:=charge (C:=C) (One.append (One.append (middle B) (middle B)) B.low) 1 t (by
    intro i hi a ha
    have r:=B.depth i hi a ha
    simp only [point,Nat.one_ne_zero,if_false,hits,total_append] at r ⊢
    omega)
  simp only [total_append] at q
  omega
def side (d:Price):Price:=⟨d.k,d.t,0,d.m,d.l⟩
def auditPrice (C:List Nat) (p:Nat) (d:Price):=
  (d.k &&& panel 2187 511 == d.k) && decide (d.l<half ∧ d.m<half) &&
  fit 2187 (off (side d)) d.l && (p &&& OldCut.signed (power d) (d.m+1) == 0) &&
  decide (take C d.k 3 + total C (duty d.s 7) + (8-C.length)*d.m+6*d.l <
    due 7 d.k + cost d.s + bill 1 C d.t)
theorem finish (B:Live (C++M) L)(d:Price)(mask:∀w∈M, flag p w)
    (h:auditPrice C p d=true):False:=by
  simp only [auditPrice,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨sig,sl,sm⟩,low⟩,mid⟩,z⟩:=h
  have k:=clean (p:=511) sig (by decide)
  have u:=needed B d.s;rw [total_append] at u
  have a:=deep B d.t;have t:=B.paid k
  have l:=ceilingL (d₀:=side d) k B.low low sl
  have m:=ceilingM k (middle B) mask mid sm
  simp only [side,B.l] at l
  have r:=B.m;rw [List.length_append] at r
  rw [show 8-C.length=M.length by omega] at z
  omega
#print axioms needed
#print axioms finish
end Dune
end K3.Fair.Reef
