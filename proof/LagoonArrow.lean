import LagoonProject
import LagoonEnd
import BayArrow
import Repaired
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
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open K3.Fair.Fan K3.Fair.Pivot
variable {I J K:Col}
structure Cabin (cs:List Nat)(I J:Col)(a b x:Nat)(M L:List Nat):Prop where
  F:Facts cs
  g:group cs I a=3
  A:Arrow cs I a J b x
  rearrange:(x::(M++L)).Perm cs
  yes:∀u∈M,node I J a b u=1
  no:∀u∈L,node I J a b u=0
theorem openCabin (F:Facts cs)(g:group cs I a=3)(A:Arrow cs I a J b x):
    ∃M L,Cabin cs I J a b x M L:=by
  let f:=fun y=>node I J a b y==1
  let tail:=cs.erase x
  refine ⟨_,_,F,g,A,((List.filter_append_perm f tail).cons x).trans (List.perm_cons_erase A.mx).symm,?_,?_⟩
  · intro y m;exact beq_iff_eq.mp (List.mem_filter.mp m).2
  intro y m
  obtain ⟨e,l⟩:=List.mem_filter.mp m
  have u:y∈cs:=List.mem_of_mem_erase e
  have v:y≠x:=fun h=>F.shape.2.1.not_mem_erase (h ▸ e)
  have t:=A.unique u
  simp only [f,Bool.not_eq_true',beq_eq_false_iff_ne] at l
  by_cases a₀:digit y I=a
  · by_cases b₀:digit y J=b
    · exact False.elim (v (t a₀ b₀))
    simp [node,on,a₀,b₀] at l
  by_cases b₀:digit y J=b
  · simp [node,on,a₀,b₀] at l
  simp [node,on,a₀,b₀]
namespace Cabin
variable (Z:Cabin cs I J a b x M L)
include Z
theorem ha:a<3:=Z.A.ax ▸ val x I
theorem both:node I J a b x=2:=by simp [node,on,Z.A.ax,Z.A.bx]
theorem size : M.length=5 ∧ L.length=8:=by
  have n:total cs (node I J a b)=group cs I a+group cs J b:=
    total_add cs (fun y=>on y I a) (fun y=>on y J b)
  rw [Z.g,Z.A.size,←total_perm Z.rearrange,total_cons,Z.both,total_append,
    total_eq _ _ (fun _=>1) Z.yes,total_eq L _ (fun _=>0) Z.no,total_const,total_const] at n
  have q:=Z.rearrange.length_eq
  rw [Z.F.shape.2.2,List.length_cons,List.length_append] at q
  omega
theorem scoreAt (ki:K≠I)(kj:K≠J)(hc:c<3)(z:digit x K≠c):
    7≤group cs K c+overlap cs I K a c+overlap cs J K b c:=by
  have p:NoTriple cs I J K a b c:=by
    intro y m
    by_cases u:digit y I=a
    · by_cases v:digit y J=b
      · rw [Z.A.unique m u v];exact .inr (.inr z)
      exact .inr (.inl v)
    exact .inl u
  have m:=(K3.Bridge.fullCross cs Z.F.shape Z.F.cover).2.2 I J K a b c Z.A.diff ki kj Z.ha Z.A.good hc p
  have u:=Rim.stronger cs Z.F.shape Z.F.cover I J K a b c Z.A.diff ki kj Z.ha Z.A.good hc p
  have g:=Ridge.Arc.uniqueColumn Z.F.shape Z.F.cover Z.g K ki c hc
  have t:=Z.g;have s:=Z.A.size;have h:=Z.A.count
  dsimp only [twice] at m u
  omega
theorem totalAt (h:∀y,byPlace (rest I J y) i=digit y K) (c:Nat):
  qty i c (rest I J x)+hits (M.map (rest I J)) i c+hits (L.map (rest I J)) i c=group cs K c:=by
  rw [group,←total_perm Z.rearrange,total_cons,total_append]
  simp only [hits,total,List.map_map,Function.comp_def,qty,h,on,Nat.add_assoc]
theorem twoAt (h:∀y,byPlace (rest I J y) i=digit y K) (c:Nat):
    overlap cs I K a c+overlap cs J K b c=2*qty i c (rest I J x)+hits (M.map (rest I J)) i c:=by
  have r:overlap cs I K a c+overlap cs J K b c=
      total cs (fun y=>node I J a b y * on y K c):=by
    simp only [node,Nat.add_mul,total_add,overlap]
  have l:total L (fun y=>node I J a b y*on y K c)=0:=by
    rw [total_eq _ _ (fun _=>0) (by intro y m;rw [Z.no y m,Nat.zero_mul]),total_const,Nat.mul_zero]
  rw [r,←total_perm Z.rearrange,total_cons,total_append,Z.both,l,Nat.add_zero,
     total_eq M _ (fun y=>on y K c) (by intro y m;rw [Z.yes y m,Nat.one_mul])]
  simp only [hits,total,List.map_map,Function.comp_def,qty,h,on]
end Cabin
namespace Cabin
variable (Z:Cabin cs I J a b x M L)
include Z
theorem live : Live (rest I J x) (M.map (rest I J)) (L.map (rest I J)):=by
  have im {U:List Nat} : Good 7 (U.map (rest I J)):=by
    intro u m;obtain ⟨y,_,rfl⟩:=List.mem_map.mp m;exact restSmall _ _ _
  refine ⟨restSmall _ _ _,im,im,by rw [List.length_map,Z.size.1],by rw [List.length_map,Z.size.2],?_,?_,?_⟩
  · intro i hi c hc
    obtain ⟨K,ki,_,h⟩:=location Z.A.diff hi
    rw [Z.totalAt h]
    exact Ridge.Arc.uniqueColumn Z.F.shape Z.F.cover Z.g K ki c hc
  · intro i hi c hc r
    obtain ⟨K,ki,kj,h⟩:=location Z.A.diff hi
    have z:digit x K≠c:=by intro u;simp [qty,h,u] at r
    have n:=Z.scoreAt ki kj hc z
    have t:=Z.twoAt h c
    have p:=Z.totalAt h c
    omega
  intro t ht
  obtain ⟨u,m,d⟩:=mixed Z.F.shape.1 Z.F.cover Z.A.diff Z.ha Z.A.good t ht
  obtain ⟨y,mc,rfl⟩:=List.mem_map.mp m
  change dist 7 (rest I J y) t<3+node I J a b y at d
  rcases List.mem_cons.mp (Z.rearrange.mem_iff.mpr mc) with rfl|m
  · rw [Z.both] at d
    left;omega
  rcases List.mem_append.mp m with m|m
  · rw [Z.yes _ m] at d
    exact .inr (.inl ⟨_,List.mem_map_of_mem m,by omega⟩)
  rw [Z.no _ m] at d
  exact .inr (.inr ⟨_,List.mem_map_of_mem m,by omega⟩)
end Cabin
#print axioms Cabin.live
open K3.Fair.Fan K3.Fair.Pivot
variable {I J K:Col}
theorem noThree (sh:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3):False:=by
  obtain ⟨J,j,b,_,gb,o⟩:=Ridge.Bay.mustArrow sh cov g
  obtain ⟨x,m,i,k⟩:=witness o
  obtain ⟨M,L,D⟩:=openCabin ⟨sh,cov⟩ g (b:=b) (x:=x) (J:=J) ⟨Ne.symm j,gb,o,m,i,k⟩
  exact forbidden D.live
theorem allFour (sh:Shape14 cs)(cov:Covers 9 4 cs): MinGroup cs 4:=by
  intro I a ha
  have r:=(K3.Bridge.fullCross cs sh cov).1 I a ha
  have t:group cs I a ≠ 3:=noThree (I:=I) (a:=a) sh cov
  omega
#print axioms noThree
#print axioms allFour
#check allFour
theorem profiles (sh:Shape14 cs) (cov:Covers 9 4 cs)(I:Col):
    ∃a b c,Tangent.Wheel a b c ∧ group cs I a=4 ∧
      ((group cs I b=4 ∧ group cs I c=6) ∨ (group cs I b=5 ∧ group cs I c=5)):=by
  have g:=allFour sh cov
  obtain ⟨p,h⟩:=choose_four sh.2.2 g
  obtain ⟨a,m⟩:=h I
  obtain ⟨b,c,w⟩:=Tangent.wheel a
  have e:=firstSum (cs:=cs) w I
  rw [sh.2.2,m] at e
  have k:=g I b w.second
  have j:=g I c w.third
  by_cases r:group cs I b≤group cs I c
  · exact ⟨_,_,_,w,m,by omega⟩
  exact ⟨_,_,_,w.swap,m,by omega⟩
#print axioms profiles
def NoThin (n:Nat):Prop:=∀{cs:List Nat},Shape14 cs→Covers 9 4 cs→∀(i j:Col)(a b:Nat),
 i≠j→a<3→b<3→group cs i a=4→group cs j b=4→overlap cs i j a b=n→False
theorem lower15Via (p:NoThin 0)(q:NoThin 1)(r:K3.R17):LowerBound 9 4 15:=by
  apply Bridge.reduce14 _ r
  intro cs sh co
  refine ⟨allFour sh co,?_⟩
  intro i j a b d h k g u
  have p₀:overlap cs i j a b≠0:=p sh co i j a b d h k g u
  have p₁:overlap cs i j a b≠1:=q sh co i j a b d h k g u
  omega
#print axioms lower15Via
#check lower15Via
end K3.Fair.Lagoon
