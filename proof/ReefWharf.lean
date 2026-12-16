import ReefBill
import SevenBalance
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
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open K3.Fair.Lagoon (node rest restSmall location mixed)
variable {I J K:Col}
structure Wharf (cs:List Nat)(I J:Col)(a b:Nat)(M L:List Nat):Prop where
  sh:Shape14 cs
  cov:Covers 9 4 cs
  ij:I≠J
  ha:a<3
  hb:b<3
  zero:overlap cs I J a b=0
  sum:group cs I a+group cs J b=8
  rearrange:(M++L).Perm cs
  yes:∀u∈M,node I J a b u=1
  no:∀u∈L,node I J a b u=0
theorem wharf (sh:Shape14 cs)(cov:Covers 9 4 cs)(ij:I≠J)(ha:a<3)(hb:b<3)
 (z:overlap cs I J a b=0)(s:group cs I a+group cs J b=8):∃M L,Wharf cs I J a b M L:=by
  let g:=fun y=>node I J a b y==1
  refine ⟨_,_,sh,cov,ij,ha,hb,z,s,List.filter_append_perm g cs,?_,?_⟩
  · intro y m;exact beq_iff_eq.mp (List.mem_filter.mp m).2
  intro y m
  obtain ⟨u,l⟩:=List.mem_filter.mp m
  simp only [g,Bool.not_eq_true',beq_eq_false_iff_ne] at l
  by_cases a₀:digit y I=a
  · simp [node,on,a₀,disjoint_imp z _ u a₀] at l
  by_cases b₀:digit y J=b
  · simp [node,on,a₀,b₀] at l
  simp [node,on,a₀,b₀]
namespace Wharf
variable (Z:Wharf cs I J a b M L)
include Z
theorem size : M.length=8 ∧ L.length=6:=by
  have n:total cs (node I J a b)=group cs I a+group cs J b:=
    total_add cs (fun y=>on y I a) (fun y=>on y J b)
  rw [Z.sum,←total_perm Z.rearrange,total_append,
    total_eq _ _ (fun _=>1) Z.yes,total_eq L _ (fun _=>0) Z.no,total_const,total_const] at n
  have q:=Z.rearrange.length_eq
  rw [Z.sh.2.2,List.length_append] at q
  omega
theorem totalAt (h:∀y,byPlace (rest I J y) i=digit y K) (c:Nat):
    hits (M.map (rest I J)) i c+hits (L.map (rest I J)) i c=group cs K c:=by
  rw [group,←total_perm Z.rearrange,total_append]
  simp only [hits,total,List.map_map,Function.comp_def,qty,h,on]
theorem twoAt (h:∀y,byPlace (rest I J y) i=digit y K) (c:Nat):
    K3.twice cs I J K a b c=hits (M.map (rest I J)) i c:=by
  have r:overlap cs I K a c+overlap cs J K b c=
      total cs (fun y=>node I J a b y * on y K c):=by
    simp only [node,Nat.add_mul,total_add,overlap]
  have l:total L (fun y=>node I J a b y*on y K c)=0:=by
    rw [total_eq _ _ (fun _=>0) (by intro y m;rw [Z.no y m,Nat.zero_mul]),total_const,Nat.mul_zero]
  rw [K3.twice,Z.zero,Nat.zero_add,r,←total_perm Z.rearrange,total_append,l,Nat.add_zero,
     total_eq M _ (fun y=>on y K c) (by intro y m;rw [Z.yes y m,Nat.one_mul])]
  simp only [hits,total,List.map_map,Function.comp_def,qty,h,on]
theorem live : Live (M.map (rest I J)) (L.map (rest I J)):=by
  have im {U:List Nat} : Good 7 (U.map (rest I J)):=by
    intro u m;obtain ⟨y,_,rfl⟩:=List.mem_map.mp m;exact restSmall _ _ _
  have e:=Seven.balanced Z.sh Z.cov Z.ij Z.ha Z.hb Z.zero Z.sum
  refine ⟨im,im,by rw [List.length_map,Z.size.1],by rw [List.length_map,Z.size.2],?_,?_,?_⟩
  · intro i hi c hc
    obtain ⟨K,ki,kj,h⟩:=location Z.ij hi
    rw [Z.totalAt h]
    exact (e K c ki kj hc).2.2.1
  · intro i hi c hc
    obtain ⟨K,ki,kj,h⟩:=location Z.ij hi
    have d:=(e K c ki kj hc).2.2.2.2
    have t:=Z.twoAt h c
    have p:=Z.totalAt h c
    omega
  intro t ht
  obtain ⟨u,m,d⟩:=mixed Z.sh.1 Z.cov Z.ij Z.ha Z.hb t ht
  obtain ⟨y,mc,rfl⟩:=List.mem_map.mp m
  change dist 7 (rest I J y) t<3+node I J a b y at d
  rcases List.mem_append.mp (Z.rearrange.mem_iff.mpr mc) with m|m
  · rw [Z.yes _ m] at d
    exact .inl ⟨_,List.mem_map_of_mem m,by omega⟩
  rw [Z.no _ m] at d
  exact .inr ⟨_,List.mem_map_of_mem m,by omega⟩
end Wharf
theorem noEight (done:∀{q:Quad},Empty q) (h:Live M L):False:=by
  have l:=h.m
  match M with
  | a::b::c::d::t=>exact done (q:=⟨a,b,c,d⟩) ⟨t,L,h⟩
  | [] | [_] | [_,_] | [_,_,_] =>simp at l
theorem noDisjoint (done:∀{q:Quad},Empty q):Lagoon.NoThin 0:=by
  intro cs sh cov I J a b ij ha hb g k e
  obtain ⟨M,L,h⟩:=wharf sh cov ij ha hb e (by omega)
  exact noEight done h.live
#print axioms noDisjoint
end K3.Fair.Reef
