import RiverFinish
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
def Bright (cs:List Nat) (I:Col)(a:Nat)(P:Col→Prop):Prop :=
  ∀K,P K→K≠I ∧ ∀b<3,4≤group cs K b ∧ (overlap cs I K a b=0→6≤group cs K b)
def Sparks (cs:List Nat)(I:Col)(a x:Nat)(P:Col→Prop)(K:Col):Prop:=
  P K ∧ Arrow cs I a K (digit x K) x
structure Aligned (cs:List Nat)(I:Col)(a x y z:Nat)(P:Col→Prop):Prop where
  B:Trio cs I a x y z
  sky:Bright cs I a P
  A:∀K,P K→Arrow cs I a K (digit x K) x
  score:∀K,P K→∀ c<3,digit x K≠c→group cs K c+overlap cs I K a c=6
  uniq:∀{L d r},Arrow cs I a L d r→r=x

theorem rare (B:Trio cs I a x y z)(dr:Bright cs I a P)
    (A:Arrow cs I a J b x)(Z:Arrow cs I a K c x)(k:K≠J)(p0:P K):
    prod cs (part I a J b) (part I a K c)≤1:=by
  obtain ⟨v,w,p⟩:=Tangent.wheel Z.good
  have sk:=Ne.symm Z.diff
  have b0:=seen A B sk k p.second (by rw [Z.bx];exact p.ab) ((dr _ p0).2 _ p.second).1
  have b1:=seen A B sk k p.third (by rw [Z.bx];exact p.ac) ((dr _ p0).2 _ p.third).1
  have b2:=Spread.sumProd (K:=K) A p
  have sum:=firstSum (cs:=cs) p K
  have t:=overlapSum B K p
  have e:=Z.count
  rw [B.F.shape.2.2,Z.size] at sum;omega
theorem charge (B:Trio cs I a x y z)(dr:Bright cs I a P)(k:P K)(h:b<3):
    5≤group cs K b+overlap cs I K a b ∧
    (group cs K b+overlap cs I K a b=5→∃w∈[x,y,z],Arrow cs I a K b w):=by
  have d:=(dr K k).2 b h
  refine ⟨by omega,?_⟩
  intro s
  have t:overlap cs I K a b=1:=by omega
  obtain ⟨w,m,i,j⟩:=witness t
  exact ⟨w,by simpa using B.only m i,Ne.symm (dr K k).1,by omega,t,m,i,j⟩
theorem select (B:Trio cs I a x y z)(dr:Bright cs I a P) (K:Col)(k:P K):
    ∃b,∃w∈[x,y,z],Arrow cs I a K b w:=by
  have s:=sum_groups cs K
  rw [B.F.shape.2.2] at s
  have t:=split_overlaps cs I K a
  rw [B.size] at t
  have u:=charge B dr k (b:=0) (by decide);have v:=charge B dr k (b:=1) (by decide)
  have w:=charge B dr k (b:=2) (by decide)
  by_cases l:group cs K 0+overlap cs I K a 0=5
  · exact ⟨0,u.2 l⟩
  by_cases m:group cs K 1+overlap cs I K a 1=5
  · exact ⟨1,v.2 m⟩
  exact ⟨2,w.2 (by omega)⟩
namespace Bright
variable (D:Bright cs I a P)
include D
theorem sparse (B:Trio cs I a x y z):Sparse cs (Sparks cs I a x P) (wing I a x):=by
  exact ⟨fun _ _ _ _=>part_le _ _ _ _ _,fun _ t=>t.2.width,
    fun _ _ s t h=>rare B D s.2 t.2 (Ne.symm h) t.1⟩
theorem limit (B:Trio cs I a x y z)(m:3≤many (Sparks cs I a x P)):
    many (fun i=>Sparks cs I a y P i ∧ ¬Sparks cs I a x P i)≤1 ∧
    (4≤many (Sparks cs I a x P)→many (fun i=>Sparks cs I a y P i ∧ ¬Sparks cs I a x P i)=0):=by
  refine (D.sparse B).large ((D.sparse B.swap).restrict (fun _ u=>u.1)) B.F.shape.2.1 m ?_
  intro i j t u
  have d:j≠i:=by intro w;subst j;exact t.2 u
  exact t.1.2.different u.2 (Ne.symm B.xy) B.F B.size d
theorem cover (B:Trio cs I a x y z)(k:P K):
    Sparks cs I a x P K ∨ Sparks cs I a y P K ∨ Sparks cs I a z P K:=by
  obtain ⟨b,w,m,h⟩:=select B D K k
  rw [←h.bx] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl
  · exact .inl ⟨k,h⟩
  · exact .inr (.inl ⟨k,h⟩)
  exact .inr (.inr ⟨k,h⟩)
theorem mass (B:Trio cs I a x y z):
    many P≤many (Sparks cs I a x P)+many (Sparks cs I a y P)+many (Sparks cs I a z P):=by
  have q:=subadd (P:=P) (Q:=Sparks cs I a x P)
       (R:=fun K=>Sparks cs I a y P K ∨ Sparks cs I a z P K) (fun _ h=>D.cover B h)
  have p:=union (Sparks cs I a y P) (Sparks cs I a z P)
  omega
theorem landslide (B:Trio cs I a x y z)(n:7≤many P)(m:3≤many (Sparks cs I a x P)):
    7≤many (Sparks cs I a x P):=by
  let X:=Sparks cs I a x P
  let Y:=fun i=>Sparks cs I a y P i ∧ ¬X i
  let Z:=fun i=>Sparks cs I a z P i ∧ ¬X i
  have t:=subadd (P:=P) (Q:=X) (R:=fun i=>Y i ∨ Z i) (by
    intro j h;by_cases l:X j
    · exact .inl l
    rcases D.cover B h with u|u|u
    · exact .inl u
    · exact .inr (.inl ⟨u,l⟩)
    exact .inr (.inr ⟨u,l⟩))
  have p:=union Y Z
  have h:=D.limit B m;have j:=D.limit B.flip m
  change many Y≤1 ∧ (4≤many X→many Y=0) at h
  change many Z≤1 ∧ (4≤many X→many Z=0) at j
  change 7≤many X
  omega
theorem same (B:Trio cs I a x y z)(m:7≤many (Sparks cs I a x P)) (U:Arrow cs I a K b w):w=x:=by
  let Q:=fun L=>Sparks cs I a x P L ∧ K≠L
  by_cases e:w=x
  · exact e
  have h:=(D.sparse B).restrict (Q:=Q) (fun _ u=>u.1)
  have v:=h.three B.F.shape.2.1 (fun _ _=>part_le _ _ _ _ _) U.width
    (fun l u=>U.different u.1.2 e B.F B.size (Ne.symm u.2))
  have b:=subadd (P:=Sparks cs I a x P) (Q:=Q) (R:=fun L=>K=L) (by
    intro i p;by_cases q:K=i
    · exact .inr q
    exact .inl ⟨p,q⟩)
  have n:=single (P:=fun L=>K=L) (fun _ _ e f=>e.symm.trans f)
  omega
theorem align (B:Trio cs I a x y z)(n:7≤many P)(m:3≤many (Sparks cs I a x P)):Aligned cs I a x y z P:=by
  have t:=D.landslide B n m
  have A (K:Col)(k:P K):Arrow cs I a K (digit x K) x:=by
    obtain ⟨b,w,_,u⟩:=select B D K k
    rw [←u.bx] at u
    rwa [D.same B t u] at u
  refine ⟨B,D,A,?_,fun u=>D.same B t u⟩
  intro K k c hc o
  have v:=A _ k
  obtain ⟨d,e,h⟩:=Tangent.wheel (val x K)
  have bound (u:Nat)(hu:u<3)(l:digit x K≠u):6≤group cs K u+overlap cs I K a u:=by
    have e:=charge B D k hu
    by_cases f:group cs K u+overlap cs I K a u=5
    · obtain ⟨w,_,r⟩:=e.2 f
      rw [D.same B t r] at r
      exact False.elim (l r.bx)
    omega
  have l:=bound d h.second h.ab
  have r:=bound e h.third h.ac
  have g:=overlapSum B K h
  have p:=firstSum (cs:=cs) h K
  rw [v.size,B.F.shape.2.2] at p
  rw [v.count] at g
  have a0:=h.first;have a1:=h.second;have a2:=h.third;have b0:=h.ab;have b1:=h.ac;have b2:=h.bc
  rcases (show c=d ∨ c=e by omega) with rfl|rfl <;>omega
theorem alignment (B:Trio cs I a x y z)(n:7≤many P):
    Aligned cs I a x y z P ∨ Aligned cs I a y x z P ∨ Aligned cs I a z x y P:=by
  have t:=D.mass B
  by_cases p:3≤many (Sparks cs I a x P)
  · exact .inl (D.align B n p)
  by_cases q:3≤many (Sparks cs I a y P)
  · exact .inr (.inl (D.align B.swap n q))
  exact .inr (.inr (D.align B.flip.swap n (by omega)))
end Bright
#print axioms Bright.alignment
end Arc
end K3.Fair.Ridge
