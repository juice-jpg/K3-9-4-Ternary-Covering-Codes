import FanCount
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fan
set_option maxHeartbeats 24000000
open K3.Double K3.Fair.Pivot K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
def choose (cs:List Nat)(K:Col):Nat:=if group cs K 0=4 then 0 else if group cs K 1=4 then 1 else 2
def active (cs:List Nat)(I J:Col)(x:Nat)(K:Col):Prop:=remote I J K ∧ digit x K=choose cs K
def outer (cs:List Nat)(I:Col)(a:Nat)(K:Col):Nat→Nat:=part I a K (choose cs K)
structure Range (cs:List Nat)(I J:Col)(a x y z:Nat):Prop where
  core:Trio cs I a x y z
  ij:I≠J
  split:∀K,remote I J K→Spread cs I a K
structure Crown (cs:List Nat)(I J:Col)(a x y z:Nat):Prop where
  core:Trio cs I a x y z
  ij:I≠J
  shape:∀K,remote I J K→Stand cs x y z K
theorem Trio.wheel (B:Trio cs I a x y z)(Q:Spread cs I a K):
    Tangent.Wheel (digit x K) (digit y K) (digit z K):=by
  have u:=Q.every _ (val x K);have v:=Q.every _ (val y K)
  rw [B.piece] at u v
  have xy:digit x K≠digit y K:=by
    intro t;simp [on,t] at u <;>omega
  have xz:digit x K≠digit z K:=by
    intro t;simp [on,t] at u <;>omega
  have yz:digit y K≠digit z K:=by
    intro t;simp [on,t] at v <;>omega
  exact ⟨val _ _,val _ _,val _ _,xy,xz,yz⟩
namespace Range
variable (D:Range cs I J a x y z)
include D
theorem flip:Range cs I J a x z y:=⟨D.core.flip,D.ij,D.split⟩
theorem swap:Range cs I J a y x z:=⟨D.core.swap,D.ij,D.split⟩
theorem four (r:remote I J K):group cs K (choose cs K)=4:=by
  have t:=fun c h=>(D.split K r).full D.core.F D.core.size (c:=c) h
  have u:=t 0 (by decide);have v:=t 1 (by decide);have w:=t 2 (by decide)
  have q:=sum_groups cs K;rw [D.core.F.shape.2.2] at q
  unfold choose;split <;> first|assumption|split <;>omega
theorem wing (h:active cs I J x K):Arrow cs I a K (choose cs K) x:=
  ⟨Ne.symm h.1.1,D.four h.1,(D.split _ h.1).every _ (h.2 ▸ val x K),D.core.mx,D.core.ax,h.2⟩
theorem family:Sparse cs (active cs I J x) (outer cs I a):=by
  refine ⟨fun i _ w _=>part_le _ _ _ _ _,fun i p=>(D.wing p).width,?_⟩
  intro i j p q h
  exact (D.split _ q.1).rare D.core.F D.core.size (Ne.symm h) (D.wing p) (D.wing q)
theorem opp (s:active cs I J y K)(t:active cs I J x L):
    2≤prod cs (outer cs I a K) (outer cs I a L):=by
  have k:=D.swap.wing s
  have l:=D.wing t
  have d:L≠K:=by
    intro e;subst L
    exact D.core.xy (k.unique D.core.mx D.core.ax t.2)
  exact k.different l (Ne.symm D.core.xy) D.core.F D.core.size d
theorem cover (r:remote I J K):active cs I J x K ∨ active cs I J y K ∨ active cs I J z K:=by
  have u:=D.core.wheel (D.split K r)
  have d:choose cs K<3:=by unfold choose;split<;>first|decide|split<;>decide
  have v:=u.first;have w:=u.second;have t:=u.third;have p:=u.ab;have q:=u.ac;have b:=u.bc
  simp only [active,r,true_and];omega
theorem totalCount:7≤many (active cs I J x)+many (active cs I J y)+many (active cs I J z):=by
  have q:=subadd (P:=remote I J) (Q:=active cs I J x)
       (R:=fun K=>active cs I J y K ∨ active cs I J z K) (fun _ r=>D.cover r)
  have p:=subadd (P:=fun K=>active cs I J y K ∨ active cs I J z K)
       (Q:=active cs I J y) (R:=active cs I J z) (fun _ r=>r)
  rw [seven D.ij] at q
  omega
theorem winner (t:3≤many (active cs I J x)):∀K,remote I J K→active cs I J x K:=by
  have f:=D.family
  have d:=D.core.F.shape.2.1
  have a:=f.large D.swap.family d t (fun _ _=>D.opp)
  have b:=f.large D.flip.swap.family d t (fun _ _=>D.flip.opp)
  have n:=D.totalCount
  have h:4≤many (active cs I J x):=by omega
  have l:=a.2 h;have m:=b.2 h
  intro K r
  rcases D.cover r with p|p|p
  · exact p
  · have x1:=term_le_total (present K).1 (fun j=>tag (active cs I J y j))
    change tag (active cs I J y K)≤many (active cs I J y) at x1
    rw [goodTag p,l] at x1;omega
  have x1:=term_le_total (present K).1 (fun j=>tag (active cs I J z j))
  change tag (active cs I J z K)≤many (active cs I J z) at x1
  rw [goodTag p,m] at x1;omega
end Range
theorem Sparse.restrict {P Q:Col→Prop} {A:Col→Nat→Nat}(D:Sparse cs P A)(t:∀i,Q i→P i):
    Sparse cs Q A:=⟨fun i p=>D.thin _ (t i p),fun i p=>D.each _ (t i p),
    fun i j p q=>D.rare _ _ (t i p) (t j q)⟩
theorem Range.forbid (D:Range cs I J a x y z) (h:∀L,remote I J L→active cs I J x L)
    (U:Arrow cs I a K b w) (e:w≠x) : False:=by
  let P:=fun L=>remote I J L ∧ K≠L
  have f:=D.family.restrict (Q:=P) (fun l u=>h l u.1)
  have bound:=f.three D.core.F.shape.2.1 (fun _ _=>part_le _ _ _ _ _) U.width
    (fun l u=>U.different (D.wing (h l u.1)) e D.core.F D.core.size (Ne.symm u.2))
  have m:=subadd (P:=remote I J) (Q:=P) (R:=fun L=>K=L) (by
    intro i p;by_cases q:K=i
    · exact .inr q
    exact .inl ⟨p,q⟩)
  have n:=single (P:=fun L=>K=L) (fun _ _ e f=>e.symm.trans f)
  rw [seven D.ij] at m;omega
theorem Range.crown (D:Range cs I J a x y z)(t:3≤many (active cs I J x)):
    Crown cs I J a x y z:=by
  have g:=D.winner t
  refine ⟨D.core,D.ij,?_⟩
  intro k r
  have A:=D.wing (g k r)
  have u:=A.size
  rw [←A.bx] at u
  have P:=D.split _ r
  have T:=D.core
  have q:=T.wheel P
  have e:=P.full T.F T.size q.second
  have b:=P.full T.F T.size q.third
  have ne:group cs k (digit y k)≠4:=fun h=>D.forbid g (P.build T.my T.ay h) (Ne.symm T.xy)
  have nz:group cs k (digit z k)≠4:=fun h=>D.forbid g (P.build T.mz T.az h) (Ne.symm T.xz)
  have l:=firstSum (cs:=cs) q k
  rw [T.F.shape.2.2] at l
  exact ⟨q.ab,q.ac,q.bc,u,by omega,by omega⟩
theorem Range.select (D:Range cs I J a x y z):
    Crown cs I J a x y z ∨ Crown cs I J a y x z ∨ Crown cs I J a z x y:=by
  have n:=D.totalCount
  by_cases p:3≤many (active cs I J x)
  · exact .inl (D.crown p)
  by_cases q:3≤many (active cs I J y)
  · exact .inr (.inl (D.swap.crown q))
  exact .inr (.inr (D.flip.swap.crown (by omega)))
namespace Crown
variable (D:Crown cs I J a x y z)
include D
theorem flip:Crown cs I J a x z y:=⟨D.core.flip,D.ij,fun _ t=>(D.shape _ t).flip⟩
theorem spread (h:remote I J K):Spread cs I a K:=by
  refine ⟨h.1,?_⟩
  intro c hc
  have p:=D.shape K h
  have b:=p.xy;have s:=p.xz;have t:=p.yz
  have r:=val x K;have u:=val y K;have v:=val z K
  rw [D.core.piece]
  unfold on;split <;> split <;> split <;> first |decide|omega
theorem range:Range cs I J a x y z:=⟨D.core,D.ij,fun _ r=>D.spread r⟩
theorem wrong (U:Arrow cs I a K b w) (e:w≠x):False:=by
  have H:∀L,remote I J L→active cs I J x L:=by
    intro l r
    have g:=D.shape l r
    have f:=D.range.four r
    have m:choose cs l<3:=by unfold choose;split <;>first|decide|split<;>decide
    have sy:choose cs l≠digit y l:=fun t=>by rw [t,g.gy] at f;omega
    have sz:choose cs l≠digit z l:=fun t=>by rw [t,g.gz] at f;omega
    have p:=val x l;have q:=val y l;have s:=val z l
    have xy:=g.xy;have xz:=g.xz;have yz:=g.yz
    exact ⟨r,by omega⟩
  exact D.range.forbid H U e
end Crown
#print axioms Range.select
#print axioms Crown.wrong
end K3.Fair.Fan
