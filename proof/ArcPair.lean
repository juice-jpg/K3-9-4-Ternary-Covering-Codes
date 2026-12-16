import ArcLight
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Arc
variable {P:Col→Prop}
theorem alignedVoid (D:Aligned cs I a x y z P)(h:P K)(hc:c<3)(n:6≤group cs K c):
    overlap cs I K a c=0 ∧ group cs K c=6:=by
  have r:digit x K≠c:=by intro e;have t:=(D.A K h).size;rw [e] at t;omega
  have f:=D.score K h c hc r;omega
theorem turn (cs:List Nat)(I J:Col)(a b:Nat):overlap cs J I b a=overlap cs I J a b:=by
  apply total_eq;intro i _;exact Nat.mul_comm _ _
theorem six (F:Facts cs)(ga:group cs I a=3)(gb:group cs J b=3)
    (ij:I≠J)(ha:a<3)(hb:b<3)(r:remote I J K)(hc:c<3)(n:overlap cs I K a c=0):
    6≤group cs K c:=by
  have p:=(K3.Bridge.fullCross cs F.shape F.cover).2.1 I K a c (Ne.symm r.1) ha hc n
  by_cases v:group cs K c=5
  · have t:=Seven.balanced F.shape F.cover (Ne.symm r.1) ha hc n (by omega) J b (Ne.symm ij) (Ne.symm r.2) hb
    dsimp only at t;omega
  omega
structure Pair (cs:List Nat)(I J:Col)(a b:Nat):Prop where
  F:Facts cs
  ij:I≠J
  ha:a<3
  hb:b<3
  A:group cs I a=3
  B:group cs J b=3
namespace Pair
variable (D:Pair cs I J a b)
include D
theorem swap:Pair cs J I b a:=⟨D.F,Ne.symm D.ij,D.hb,D.ha,D.B,D.A⟩
theorem meet : 2≤overlap cs I J a b ∧ overlap cs I J a b≤3:=by
  have m:=D.F.meet D.ij D.ha D.hb D.A D.B
  have n:=Pivot.noSingle D.F.shape D.F.cover D.ij D.A D.B
  have p:=part_split cs I J a b
  have g:=D.B
  omega
theorem gap (r:remote I J K)(hc:c<3)(n:overlap cs I K a c=0):6≤group cs K c:=
  six D.F D.A D.B D.ij D.ha D.hb r hc n
theorem clear (n:∀L,remote I J L→∀d<3,group cs L d≠3):Bright cs I a (remote I J):=by
  refine fun K r=>⟨r.1,?_⟩
  intro c hc
  exact ⟨by have t:=D.F.low K c hc;have q:=n K r c hc;omega,D.gap r hc⟩
theorem hollow (h:overlap cs I J a b=2)(r:remote I J K)(hc:c<3)
    (n:overlap cs I K a c=0)(m:overlap cs J K b c=0):7≤group cs K c:=by
  have cap:NoTriple cs I J K a b c:=by
    intro u p
    by_cases e:digit u I=a
    · exact .inr (.inr (disjoint_imp n u p e))
    exact .inl e
  have e:=(K3.Bridge.fullCross cs D.F.shape D.F.cover).2.2 I J K a b c D.ij r.1 r.2 D.ha D.hb hc cap
  dsimp only [twice] at e;have t:=D.A;have s:=D.B;omega
theorem another (h:overlap cs I J a b=2):∃K,remote I J K ∧ ∃c<3,group cs K c=3:=by
  by_cases p:∃K,remote I J K ∧ ∃c<3,group cs K c=3
  · exact p
  have d:=D.swap.clear (fun L r d t u=>p ⟨L,⟨r.2,r.1⟩,d,t,u⟩)
  obtain ⟨x,y,z,B⟩:=unpack D.F D.B
  obtain ⟨K,r,c,hc,n⟩:=absent D.F D.A D.ij
  have e:=D.gap r hc n
  have v:overlap cs J K b c=0 ∧ group cs K c=6:=by
    rcases d.alignment B (by rw [seven (Ne.symm D.ij)];decide) with q|q|q <;>
      exact alignedVoid q ⟨r.2,r.1⟩ hc e
  have w:=D.hollow h r hc n v.1;omega
theorem otherOverlap (k:K≠I)(hc:c<3)(g:group cs K c=3) :2≤overlap cs I K a c:=
  (Pair.meet ⟨D.F,Ne.symm k,D.ha,hc,D.A,g⟩).1
theorem equalOnly (r:remote I J K)(hc:c<3)(g:group cs K c=3):overlap cs I J a b=2:=by
  obtain ⟨u,v,p⟩:=Tangent.wheel D.hb
  have s:=firstSum (cs:=cs) p J
  rw [D.F.shape.2.2,D.B] at s
  obtain ⟨x,y,z,T⟩:=unpack D.F D.A
  have k:=overlapSum T J p
  have e:=D.meet
  by_cases f:overlap cs I J a b=2
  · exact f
  have j {d:Nat}:=six (c:=d) D.F D.A g (Ne.symm r.1) D.ha hc (K:=J) ⟨Ne.symm D.ij,Ne.symm r.2⟩
  have y0:=j p.second (by omega);have y1:=j p.third (by omega)
  omega
end Pair
#print axioms Pair.another
end Arc
end K3.Fair.Ridge
