import CoveBridge
import CovePrices
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Bay
open K3.OldSheet
variable {n i j:Nat}
theorem classify (F:Facts cs) (g:group cs I a=3)(dr:quiet cs I a):
    Cove.flat (liftH cs I a) ∧
    ∃x y z,(liftH cs I a).Perm [x,y,z] ∧ Cove.trio (dist 8 x y) (dist 8 x z) (dist 8 y z):=by
  have l: (liftH cs I a).length=3:=(highSize _ _ _).trans g
  obtain ⟨a0,b0,c0,e⟩:∃a0 b0 c0,liftH cs I a=[a0,b0,c0]:=by
    generalize liftH cs I a=w at *
    match w with
    | []=>simp at l
    | [_]=>simp at l
    | [_,_]=>simp at l
    | a::b::c::w=>
      simp only [List.length_cons] at l
      rw [List.length_eq_zero_iff.mp (by omega: w.length=0)]
      exact ⟨_,_,_,rfl⟩
  obtain ⟨x,y,z,sort,m⟩:=Cove.arrange a0 b0 c0
  rw [←e] at m
  have v:=(lift F g dr).reorder m
  have p:Cove.Pass ⟨x,y,z,x⟩:=by
    by_cases h:Cove.Pass ⟨x,y,z,x⟩
    · exact h
    exact False.elim (Cove.result (v:=⟨x,y,z,x⟩) ⟨rfl,sort,⟨_,v⟩,h⟩)
  refine ⟨?_,x,y,z,m,p.2⟩
  intro i hi b hb
  rw [Fair.hits,total_perm m];exact p.1 i hi b hb

theorem noStack (sh:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3)
    (j:J≠I)(hb:b<3) : overlap cs I J a b≤2:=by
  obtain ⟨x,y,z,B⟩:=unpack ⟨sh,cov⟩ g
  have t:overlap cs I J a b≤3:=by
    rw [B.piece];unfold on;split<;>split<;>split<;>omega
  by_cases d:overlap cs I J a b=3
  · obtain ⟨i,hi,k⟩:=source I J j
    have u:=(classify B.F g (quietOf B.F g j d)).1 i hi b hb
    rwa [imageSome I J k b] at u
  omega
#print axioms noStack
#print axioms classify
end Bay
end K3.Fair.Ridge
