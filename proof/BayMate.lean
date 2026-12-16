import BayRank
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
variable {T:Slice cs} {C H M U P V:List Nat}
structure Doublet (cs:List Nat) (I J:Col) (a b w v:Nat) : Prop where
  E:Calm cs I a
  j:J≠I
  h:overlap cs I J a b=2
  mw:w∈cs
  mv:v∈cs
  ow:digit w I≠a
  ov:digit v I≠a
  rw:digit w J=b
  rv:digit v J=b
  wv:w≠v
  only:∀t∈cs,digit t I≠a→digit t J=b→t=w ∨ t=v

theorem pairOff (E:Calm cs I a)(j:J≠I)(h:overlap cs I J a b=2)
   (m:w∈cs)(o:digit w I≠a)(g:digit w J=b):∃v,Doublet cs I J a b w v:=by
  have e:=E.tint j (g ▸ val w J: b<3)
  have p:=part_split cs I J a b
  have u:total cs (part I a J b)=2:=by omega
  have q (x:Nat) (_m:x∈cs):part I a J b x≤1:=by
    rw [part,on,on];split<;>split<;>decide
  have t (x:Nat):part I a J b x=1 ↔ (digit x I≠a ∧ digit x J=b):=by
    by_cases i:digit x I=a <;> by_cases j:digit x J=b <;>simp [part,on,i,j]
  obtain ⟨x,mx,y,my,xy,px,py,l⟩:=alloc E.F.shape.2.1 u q
  obtain ⟨ex,dx⟩:=(t x).mp px
  obtain ⟨ey,dy⟩:=(t y).mp py
  rcases l w m ((t _).mpr ⟨o,g⟩) with rfl|rfl
  · exact ⟨_,E,j,h,m,my,o,ey,g,dy,xy,fun z n f r=>l _ n ((t _).mpr ⟨f,r⟩)⟩
  exact ⟨_,E,j,h,m,mx,o,ex,g,dx,Ne.symm xy,fun z n f r=>Or.symm (l _ n ((t _).mpr ⟨f,r⟩))⟩

namespace Doublet
variable (D:Doublet cs I J a b w v)
include D
theorem flip:Doublet cs I J a b v w:=⟨D.E,D.j,D.h,D.mv,D.mw,D.ov,D.ow,D.rv,D.rw,Ne.symm D.wv,
    fun _ m p q=>Or.symm (D.only _ m p q)⟩
theorem good:b<3:= D.rw ▸ val w J
theorem size:group cs J b=4:=by have g:=D.E.tint D.j D.good;have t:=D.h;omega
theorem proj (o:overlap cs I K a c=0) :
   overlap cs K J c b=on w K c+on v K c:=by
  have h (t:Nat) (m:t∈cs) : on t K c*on t J b = mark w t*on t K c+mark v t*on t K c:=by
    by_cases k:t=w
    · subst t;simp [mark,D.wv,D.rw,on]
    by_cases n:t=v
    · subst t;simp [mark,Ne.symm D.wv,D.rv,on]
    have e:digit t K=c→digit t J≠b:=by
      intro d r
      have z:digit t I≠a:=fun q=>disjoint_imp o _ m q d
      exact (D.only t m z r).elim k n
    simp only [mark,if_neg k,if_neg n,Nat.zero_mul,Nat.zero_add,on]
    split<;>split<;>omega
  rw [overlap,total_eq _ _ _ h,total_add,dot D.mw D.E.F.shape.2.1,dot D.mv D.E.F.shape.2.1]
theorem either (r:remote I J K)(hc:c<3) (o:overlap cs I K a c=0):
    digit w K=c ∨ digit v K=c:=by
  have z:=D.E.toll D.j r.1 r.2 D.good hc o
  rw [D.h,D.proj o] at z
  change 1≤on w K c+on v K c at z
  unfold on at z; split at z<;>split at z<;>omega
theorem meet (r:remote I J K): missing cs I a w K ∨ missing cs I a v K:=by
  obtain ⟨c,hc,o⟩:=(D.E.row r.1).2
  rcases D.either r hc o with t|t
  · exact .inl (by rwa [missing,t])
  exact .inr (by rwa [missing,t])
end Doublet
def Light (cs:List Nat)(I J:Col)(a w:Nat) := degree0 cs I a w≤4 ∨ ∀L,remote I J L→missing cs I a w L
structure Chosen (cs:List Nat)(I J K:Col)(a b c w v:Nat):Prop where
  pair:Doublet cs I J a b w v
  localK:remote I J K
  k:digit w K=c
  non:digit v K≠c
  pit:overlap cs I K a c=0
  light:Light cs I J a w
theorem selectOf (D:Doublet cs I J a b w v)(r:remote I J K)
    (t:missing cs I a w K)(s:¬missing cs I a v K)(l:Light cs I J a w):
    Chosen cs I J K a b (digit w K) w v:=by
  refine ⟨D,r,rfl,?_,t,l⟩
  intro e
  apply s;rw [missing,e];exact t
theorem openPit (g:degree0 cs I a w≤4) (J:Col) :
    ∃K,remote I J K ∧ ¬missing cs I a w K:=by
  by_cases t:∃K,remote I J K ∧ ¬missing cs I a w K
  · exact t
  have l:total cols (fun _=>1)≤degree0 cs I a w+total cols (fun L=>if L=I then 1 else 0)+total cols (fun L=>if L=J then 1 else 0):=by
    rw [degree0,←total_add,←total_add];apply total_le;intro L _
    by_cases f:L=I
    · rw [if_pos f];omega
    by_cases u:L=J
    · rw [if_pos u];omega
    have d:missing cs I a w L:=by
      by_cases k:missing cs I a w L
      · exact k
      exact False.elim (t ⟨L,⟨f,u⟩,k⟩)
    unfold missing at d
    rw [hit0,if_neg f,if_pos d];omega
  have one (L:Col):total cols (fun X=>if X=L then 1 else 0)=1:=(present L).2
  rw [total_const,one I,one J] at l
  have z:cols.length=9:=rfl;omega
theorem decideSide (D:Doublet cs I J a b w v)(m:degree0 cs I a w≤4):
   ∃K c t u, Chosen cs I J K a b c t u:=by
  by_cases p:∃K,remote I J K ∧ missing cs I a w K ∧ ¬missing cs I a v K
  · obtain ⟨K,r,t,s⟩:=p
    exact ⟨_,_,_,_,selectOf D r t s (.inl m)⟩
  have l:∀L,remote I J L→missing cs I a v L:=by
    intro L r
    rcases D.meet r with f|f
    · by_cases e:missing cs I a v L
      · exact e
      exact False.elim (p ⟨_,r,f,e⟩)
    exact f
  obtain ⟨K,r,s⟩:=openPit m J
  exact ⟨_,_,_,_,selectOf D.flip r (l K r) s (.inr l)⟩
theorem Calm.extract (E:Calm cs I a) : ∃J K b c w v,Chosen cs I J K a b c w v:=by
  obtain ⟨w,m,o,g,J,j,h⟩:=E.select
  obtain ⟨v,D⟩:=pairOff E j h m o rfl
  obtain ⟨K,c,t,u,B⟩:=decideSide D g
  exact ⟨_,_,_,_,_,_,B⟩
end Bay
end K3.Fair.Ridge
