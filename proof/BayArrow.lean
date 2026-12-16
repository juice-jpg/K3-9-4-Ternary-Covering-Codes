import BaySlice
import FjordEnd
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
namespace Cluster
def castQ (T:Slice cs)(x y z w:Nat):Quad:=⟨T.rest x,T.rest y,T.rest z,T.rest w⟩
theorem inPlace (H:∀t,byPlace (T.rest t) i=digit t L)(P:List Nat)(d:Nat):
    Fair.hits (P.map T.rest) i d = total P (fun t=>on t L d):=by
  simp [Fair.hits,total,List.map_map,Function.comp_def,qty,on,H]
theorem absent (m:t∈T.miss) : on t T.k T.c=0:=by
  have u:=beq_iff_eq.mp (List.mem_filter.mp m).2
  unfold Slice.digits CrossBridge.tally at u
  omega
variable (R:Cluster T x y z w v)
include R
theorem rating (H:∀t,byPlace (T.rest t) i=digit t L)(d:Nat) :
    Fair.hits (Cove.H3 (castQ T x y z w)) i d = overlap cs T.i L T.a d:=by
  rw [R.B.piece]
  simp only [Fair.hits,Cove.H3,castQ,total_cons,total_nil,qty,on,H];omega
theorem first (A:T.alone.Perm (z::(P++[v]))) :
    ([x,y,w]++(z::(P++[v]))++T.miss).Perm cs :=
  ((R.doubles.symm.append A.symm).append_right _).trans T.partition
theorem record (A:T.alone.Perm (z::(P++[v])))(L:Col)(d:Nat) :
    group cs L d = overlap cs T.i L T.a d + on w L d + total P (fun t=>on t L d) +
        on v L d + total T.miss (fun t=>on t L d):=by
  rw [R.B.piece,group,←total_perm (R.first A)]
  simp only [total_cons,total_nil,total_append];omega
theorem gate (A:T.alone.Perm (z::(P++[v])))(L:Col)(d:Nat) :
    overlap cs T.k L T.c d ≤ on w L d + total P (fun t=>on t L d):=by
  let f:=fun t=>on t T.k T.c * on t L d
  have e:total T.miss f=0:=by
    rw [total_eq _ _ (fun _=>0) (by
       intro t m;exact (congrArg (· * on t L d) (absent m)).trans (Nat.zero_mul _)),total_const,Nat.mul_zero]
  have j:total P f ≤ total P (fun t=>on t L d):=by
    apply total_le; intro t _;by_cases m:digit t T.k=T.c <;>simp [f,on,m]
  have r:on x T.k T.c=0:=if_neg (R.off R.B.mx R.B.ax)
  have s:on y T.k T.c=0:=if_neg (R.off R.B.my R.B.ay)
  have u:on z T.k T.c=0:=if_neg (R.off R.B.mz R.B.az)
  have g:on w T.k T.c=1:=if_pos R.D.k
  have m:on v T.k T.c=0:=if_neg R.D.non
  change total cs f≤_
  rw [←total_perm (R.first A),total_append,e]
  dsimp only [f] at *
  simp only [total_cons,total_append,total_nil,r,s,u,g,m,Nat.zero_mul,Nat.one_mul];omega
end Cluster
namespace Cluster
variable (R:Cluster T x y z w v)
include R
theorem live (A:T.alone.Perm (z::(P++[v]))) :
    Fjord.Live (castQ T x y z w) (P.map T.rest) [T.rest v] T.C6:=by
  refine ⟨?_,⟨restGood _ _,restGood _ _,restGood _ _,restGood _ _⟩,?_,?_,?_⟩
  · have b:=middle ((T.proj R.B.F.shape.1 R.B.F.cover).reorder (R.doubles.map T.rest)) (A.map T.rest)
    simp only [List.map_cons,List.map_append,List.map_nil] at b
    exact b
  · intro i hi d hd
    obtain ⟨L,u,h⟩:=T.coordinate hi
    have k:=R.record A L d
    have t:=R.D.pair.E.tint u.1 hd
    rw [Fjord.quota,R.rating h]
    change Cove.need _ -qty i d (T.rest w) ≤ _
    have q:qty i d (T.rest w)=on w L d:=by simp [qty,on,h]
    have r:qty i d (T.rest v)=on v L d:=by simp [qty,on,h]
    have e:=inPlace h P d; have f:=inPlace h T.miss d
    unfold Fair.hits at e f
    rw [q,Fair.hits,total_append,total_append,e,total_cons,total_nil,r,Slice.C6,f,Cove.need]
    split<;>omega
  · intro i hi d hd
    obtain ⟨L,u,h⟩:=T.coordinate hi
    have k:=R.gate A L d
    have t:=R.D.pair.E.toll u.1 T.ki (Ne.symm u.2.2) hd T.C R.D.pit
    have q:qty i d (T.rest w)=on w L d:=by simp [qty,on,h]
    rw [Fjord.quota,R.rating h,inPlace h]
    change Fjord.minHits 1 _-qty i d (T.rest w) ≤ _
    rw [q];omega
  · intro i hi d hd
    obtain ⟨L,u,h⟩:=T.coordinate hi
    rw [Fjord.quota,R.rating h]
    by_cases z:overlap cs T.i L T.a d=0
    · rcases R.D.pair.either ⟨u.1,u.2.1⟩ hd z with p|p <;>
        simp [Fjord.minHits,z,castQ,Fair.hits,total_cons,total_nil,qty,h,p]
    simp [Fjord.minHits,z]
theorem two : Fjord.Duplex 6 (Cove.H3 (castQ T x y z w)):=by
  intro i hi
  obtain ⟨L,u,h⟩:=T.coordinate hi
  obtain ⟨b,hb,s⟩:=(R.D.pair.E.row u.1).1
  exact ⟨b,hb,(R.rating h b).trans s⟩
end Cluster
namespace Cluster
variable (R:Cluster T x y z w v)
include R
theorem short :
    Inlet.counts 6 (Cove.H3 (castQ T x y z w)) (T.rest w) 0≤3 ∨
    Inlet.counts 6 (Cove.H3 (castQ T x y z w)) (T.rest w) 0=6:=by
  let f:=fun L:Col=>if L=T.k then 0 else hit0 cs T.i T.a w L
  have eq: Inlet.counts 6 (Cove.H3 (castQ T x y z w)) (T.rest w) 0 =
      total (List.range 6) (fun i=>f (slot T i)):=by
    apply total_eq;intro i mi
    have t:=slotInfo T (List.mem_range.mp mi)
    rw [Inlet.loadAt,t.2,R.rating t.2]
    simp only [f,if_neg t.1.2.2,hit0,if_neg t.1.1]
  rw [eq]
  rcases R.D.light with l|l
  · have h:total cols f + 1=degree0 cs T.i T.a w:=by
      have u:total cols (fun L=>if L=T.k then 1 else 0)=1:=(present _).2
      rw [←u,←total_add]
      apply total_eq;intro L _
      by_cases k:L=T.k
      · subst L
        simp only [f,if_pos rfl,hit0,if_neg T.ki,R.D.k,R.D.pit,Nat.zero_add]
      simp [f,k]
    have t:=tallyBy T f;left;omega
  right
  rw [total_eq _ _ (fun _=>1) (by
    intro i mi
    have u:=(slotInfo T (List.mem_range.mp mi)).1
    have m:=l _ ⟨u.1,u.2.1⟩
    unfold missing at m
    simp only [f,if_neg u.2.2,hit0,if_neg u.1,if_pos m]),total_const,List.length_range]
end Cluster
theorem Cluster.impossible (R:Cluster T x y z w v):False:=by
  obtain ⟨P,A,hP⟩:=R.alone
  exact Fjord.blocked (R.live A) (by rw [List.length_map,hP]) rfl
    (by rw [Slice.C6,List.length_map,R.sizes.2.2]) R.two R.short

theorem mustArrow (sh:Shape14 cs)(cov:Covers 9 4 cs)(g:group cs I a=3):
    ∃J,J≠I ∧ ∃b<3, group cs J b=4 ∧ overlap cs I J a b=1:=by
  by_cases t:∃J,J≠I ∧ ∃b<3, group cs J b=4 ∧ overlap cs I J a b=1
  · exact t
  have Q:quiet cs I a:=fun J j b hb e h=> t ⟨J,j,b,hb,e,h⟩
  obtain ⟨_,_,_,_,_,_,D⟩:=Calm.extract ⟨⟨sh,cov⟩,g,Q⟩
  obtain ⟨_,_,_,_,R⟩:=D.make
  exact False.elim R.impossible
#print axioms mustArrow
#check mustArrow
end Bay
end K3.Fair.Ridge
