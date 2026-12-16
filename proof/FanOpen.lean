import SpireBridge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fan
set_option maxHeartbeats 24000000
open K3.Double K3.Fair.Pivot K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
theorem one (m:x∈cs)(n:cs.Nodup):total cs (mark x)=1:=by
  induction cs with
  |nil=>simp at m
  |cons a cs ih=>
    obtain ⟨h,u⟩:=List.nodup_cons.mp n
    rw [total_cons]
    rcases List.mem_cons.mp m with e|v
    · subst a
      have t:total cs (mark x)=0:=by
        rw [total_eq _ _ (fun _=>0) (by
          intro y w
          have g:y≠x:=by intro f;subst y;exact h w
          simp [mark,g]),total_const,Nat.mul_zero]
      simp [t,mark]
    have d:a≠x:=by intro f;subst a;exact h v
    rw [ih v u];simp [mark,d]
theorem dot (m:x∈cs)(n:cs.Nodup)(f:Nat→Nat):total cs (fun y=>mark x y*f y)=f x:=by
  rw [total_eq _ _ (fun y=>mark x y*f x) (by
    intro y _
    by_cases e:y=x
    · subst y;rfl
    simp [mark,e]),total_mul,one m n,Nat.one_mul]
def part (I:Col)(a:Nat)(J:Col)(b:Nat)(w:Nat):=(1-on w I a)*on w J b
def prod (cs:List Nat)(P Q:Nat→Nat):=total cs (fun w=>P w*Q w)
theorem part_split (cs:List Nat)(I J:Col)(a b:Nat):
    total cs (part I a J b)+overlap cs I J a b=group cs J b:=by
  rw [group,overlap,←total_add]
  apply total_eq;intro w _
  unfold part on;split <;> split <;>decide
theorem part_le (w:Nat)(I J:Col)(a b:Nat):part I a J b w≤1:=by
  unfold part on;split <;> split <;>decide
theorem part_hit (w:Nat)(I J:Col)(a b:Nat):part I a J b w=1 ↔ digit w I≠a ∧ digit w J=b:=by
  unfold part on;split <;> split <;>omega
theorem part_comm (cs:List Nat)(I J K:Col)(a b c:Nat):
   prod cs (part I a J b) (part I a K c)=prod cs (part I a K c) (part I a J b):=by
  apply total_eq;intro w _;apply Nat.mul_comm
theorem p_over (h:NoTriple cs I J K a b c):
   prod cs (part I a J b) (part I a K c)=overlap cs J K b c:=by
  apply total_eq;intro w m
  have t:=h w m
  unfold part on;split <;> split <;> split <;> first|decide|omega
structure Trio (cs:List Nat)(I:Col)(a x y z:Nat):Prop where
  F:Facts cs
  size:group cs I a=3
  mx:x∈cs
  my:y∈cs
  mz:z∈cs
  ax:digit x I=a
  ay:digit y I=a
  az:digit z I=a
  xy:x≠y
  xz:x≠z
  yz:y≠z
namespace Trio
variable (B:Trio cs I a x y z)
include B
theorem good:a<3:=B.ax ▸ val x I
theorem flip:Trio cs I a x z y:=⟨B.F,B.size,B.mx,B.mz,B.my,B.ax,B.az,B.ay,B.xz,B.xy,Ne.symm B.yz⟩
theorem swap:Trio cs I a y x z:=⟨B.F,B.size,B.my,B.mx,B.mz,B.ay,B.ax,B.az,Ne.symm B.xy,B.yz,B.xz⟩
theorem hit (w:Nat)(m:w∈cs):mark x w+mark y w+mark z w=on w I a:=by
  have le:∀v∈cs,mark x v+mark y v+mark z v≤on v I a:=by
    intro v _
    have b:=B.xy;have c:=B.xz;have d:=B.yz
    by_cases t:v=x
    · subst v;simp [mark,on,b,c,B.ax]
    by_cases u:v=y
    · subst v;simp [mark,on,t,d,B.ay]
    by_cases g:v=z
    · subst v;simp [mark,on,t,u,B.az]
    simp [mark,t,u,g]
  have t:=B.F.shape.2.1
  apply flat (f:=fun w=>mark x w+mark y w+mark z w) (g:=fun w=>on w I a) le _ w m
  rw [total_add,total_add,one B.mx t,one B.my t,one B.mz t]
  exact B.size.symm
theorem only (m:w∈cs)(h:digit w I=a):w=x ∨ w=y ∨ w=z:=by
  have t:=B.hit w m
  simp only [mark,on,if_pos h] at t
  split at t<;>split at t<;>split at t<;>omega
theorem piece (J:Col)(b:Nat):overlap cs I J a b=on x J b+on y J b+on z J b:=by
  have u:=B.F.shape.2.1
  unfold overlap
  rw [total_eq _ _ (fun w=>mark x w*on w J b+mark y w*on w J b+mark z w*on w J b) (by
    intro w m;rw [←B.hit w m,Nat.add_mul,Nat.add_mul]),total_add,total_add,dot B.mx u,dot B.my u,dot B.mz u]
theorem dis (e:¬(digit x J=b ∧ digit x K=c))(f:¬(digit y J=b ∧ digit y K=c))
    (g:¬(digit z J=b ∧ digit z K=c)):NoTriple cs I J K a b c:=by
  intro w m
  by_cases d:digit w I=a
  · rcases B.only m d with rfl|rfl|rfl <;> omega
  exact .inl d
theorem debt (ij:I≠J)(ki:K≠I)(kj:K≠J)(hb:b<3)(hc:c<3)
    (cap:NoTriple cs I J K a b c):
    let n:=overlap cs I J a b+overlap cs I K a c+prod cs (part I a J b) (part I a K c)
    let s:=3+group cs J b+group cs K c
    1≤n ∧ (s≤13→2≤n) ∧ (s≤12→3≤n) ∧ (s≤11→4≤n):=by
  have t:=(K3.Bridge.fullCross cs B.F.shape B.F.cover).2.2 I J K a b c ij ki kj B.good hb hc cap
  have g:=Rim.stronger cs B.F.shape B.F.cover I J K a b c ij ki kj B.good hb hc cap
  rw [p_over cap]
  have q:=B.size
  dsimp only [twice] at t g ⊢;omega
end Trio
structure Arrow (cs:List Nat) (I:Col) (a:Nat) (J:Col) (b x:Nat) : Prop where
  diff:I≠J
  size:group cs J b=4
  count:overlap cs I J a b=1
  mx:x∈cs
  ax:digit x I=a
  bx:digit x J=b
namespace Arrow
variable (A:Arrow cs I a J b x)
include A
theorem width: total cs (part I a J b)=3:=by
  have t:=part_split cs I J a b
  rw [A.size,A.count] at t;omega
theorem good:b<3:=A.bx ▸ val x J
theorem unique (m:w∈cs)(u:digit w I=a)(v:digit w J=b):w=x:=by
  have s:overlap cs I J (digit x I) (digit x J)=1:=by rw [A.ax,A.bx,A.count]
  have t:=(pinpoint s A.mx).2 w m
  by_cases e:w=x
  · exact e
  simp [mark,e,on,A.ax,A.bx,u,v] at t
theorem awayOther (B:Arrow cs I a K c y)(h:x≠y):NoTriple cs I J K a b c:=by
  intro w m
  by_cases u:digit w I=a
  · by_cases v:digit w J=b
    · exact .inr (.inr (fun r=>h ((A.unique m u v).symm.trans (B.unique m u r))))
    exact .inr (.inl v)
  exact .inl u
theorem different (B:Arrow cs I a K c y)(h:x≠y)(F:Facts cs)(g:group cs I a=3)(kj:K≠J):
    2≤prod cs (part I a J b) (part I a K c):=by
  have d:=A.awayOther B h
  have r:=val x I
  rw [A.ax] at r
  have j:=Ne.symm B.diff
  have t:=(K3.Bridge.fullCross cs F.shape F.cover).2.2 I J K a b c A.diff j kj r A.good B.good d
  have u:=Rim.stronger cs F.shape F.cover I J K a b c A.diff j kj r A.good B.good d
  dsimp only [twice] at t u
  rw [p_over d]
  have e:=A.count;have f:=B.count;have m:=A.size;have n:=B.size
  omega
theorem lower (F:Facts cs)(g:group cs I a=3)(ki:K≠I)(kj:K≠J)
    (hc:c<3)(off:digit x K≠c)(n:overlap cs I K a c=1):
    6≤group cs K c+prod cs (part I a J b) (part I a K c) :=by
  have d:NoTriple cs I J K a b c:=by
    intro w m
    by_cases u:digit w I=a
    · by_cases v:digit w J=b
      · rw [A.unique m u v];exact .inr (.inr off)
      exact .inr (.inl v)
    exact .inl u
  have r:=val x I;rw [A.ax] at r
  have t:=(K3.Bridge.fullCross cs F.shape F.cover).2.2 I J K a b c A.diff ki kj r A.good hc d
  have u:=Rim.stronger cs F.shape F.cover I J K a b c A.diff ki kj r A.good hc d
  dsimp only [twice] at t u
  rw [p_over d]
  have e:=A.count;have m:=A.size;have gw:=F.low K c hc
  have h:group cs K c≠3:=fun h=>noSingle F.shape F.cover (Ne.symm ki) g h n
  omega
end Arrow
structure Spread (cs:List Nat)(I:Col)(a:Nat)(K:Col):Prop where
  out:K≠I
  every:∀c<3,overlap cs I K a c=1
namespace Spread
variable (P:Spread cs I a K)
include P
theorem full (F:Facts cs)(g:group cs I a=3)(h:c<3):4≤group cs K c:=by
  have u:=F.low K c h
  have t:=P.every c h
  by_cases v:group cs K c=3
  · exact False.elim (noSingle F.shape F.cover (Ne.symm P.out) g v t)
  omega
theorem build (m:x∈cs)(v:digit x I=a)(g:group cs K (digit x K)=4):
    Arrow cs I a K (digit x K) x:=⟨Ne.symm P.out,g,P.every _ (val _ _),m,v,rfl⟩
omit P in
theorem sumProd (P':Arrow cs I a J b x)(t:Tangent.Wheel u v w):
    prod cs (part I a J b) (part I a K u)+prod cs (part I a J b) (part I a K v)+
    prod cs (part I a J b) (part I a K w)=3:=by
  rw [prod,prod,prod,←total_add,←total_add,←P'.width]
  apply total_eq;intro d _
  have z:=val d K
  have a0:=t.first;have a1:=t.second;have a2:=t.third
  have s:=t.ab;have r:=t.ac;have q:=t.bc
  unfold part on
  split <;> split <;>split <;>split <;>split <;>first | decide|omega
theorem rare (F:Facts cs)(g:group cs I a=3)(k:K≠J)(Y:Arrow cs I a J b x)
    (Z:Arrow cs I a K c x):
    prod cs (part I a J b) (part I a K c)≤1:=by
  obtain ⟨v,w,p⟩:=Tangent.wheel Z.good
  have b0:=Y.lower F g P.out k p.second (by rw [Z.bx];exact p.ab) (P.every v p.second)
  have b1:=Y.lower F g P.out k p.third (by rw [Z.bx];exact p.ac) (P.every w p.third)
  have b2:=sumProd (K:=K) Y p
  have sum:=firstSum (cs:=cs) p K
  rw [F.shape.2.2,Z.size] at sum;omega
end Spread
end K3.Fair.Fan
