import CoveFinish
import InletEight
import FjordRule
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
variable {T:Slice cs} {C D H M U P V:List Nat}
structure Calm (cs:List Nat)(I:Col)(a:Nat):Prop where
 F:Facts cs
 g:group cs I a=3
 q:quiet cs I a
namespace Calm
variable (E:Calm cs I a)
include E
theorem good:a<3:=by obtain ⟨_,_,_,B⟩:=unpack E.F E.g;exact B.good
theorem base (j:J≠I)(hb:b<3):
    overlap cs I J a b≤2 ∧ 4≤group cs J b ∧ (group cs J b=4→overlap cs I J a b=2):=by
  have h:=noStack E.F.shape E.F.cover E.g j hb
  have t:=Arc.uniqueColumn E.F.shape E.F.cover E.g J j b hb
  refine ⟨h,t,?_⟩;intro e
  have u:=E.q J j b hb e
  have p:=(K3.Bridge.fullCross cs E.F.shape E.F.cover).2.1 I J a b (Ne.symm j) E.good hb
  have g:=E.g;omega
theorem tint (j:J≠I)(hb:b<3) :
    (overlap cs I J a b=2 ∧ group cs J b=4) ∨
    (overlap cs I J a b≤1 ∧ group cs J b=5):=by
  obtain ⟨u,v,t⟩:=Tangent.wheel hb
  have p:=E.base j hb
  have q:=E.base j t.second
  have r:=E.base j t.third
  have s:=firstSum (cs:=cs) t J
  obtain ⟨_,_,_,B⟩:=unpack E.F E.g
  have e:=overlapSum B J t
  rw [E.F.shape.2.2] at s
  omega
theorem row (j:J≠I) :
    (∃b<3,overlap cs I J a b=2) ∧ (∃c<3,overlap cs I J a c=0):=by
  have p:=E.tint j (by decide:0<3)
  have q:=E.tint j (by decide:1<3)
  have r:=E.tint j (by decide:2<3)
  have s:=sum_groups cs J
  have e:=split_overlaps cs I J a
  rw [E.g] at e
  rw [E.F.shape.2.2] at s
  have t:overlap cs I J a 0=2 ∨ overlap cs I J a 1=2 ∨ overlap cs I J a 2=2:=by omega
  have k:overlap cs I J a 0=0 ∨ overlap cs I J a 1=0 ∨ overlap cs I J a 2=0:=by omega
  constructor
  · rcases t with h|h|h <;>exact ⟨_,by decide,h⟩
  · rcases k with h|h|h <;>exact ⟨_,by decide,h⟩
theorem lone (j:J≠I) (hb:b<3) (hc:c<3)
    (p:overlap cs I J a b=0)(q:overlap cs I J a c=0):b=c:=by
  have z:=split_overlaps cs I J a
  rw [E.g] at z
  have m:=(E.base j (by decide:0<3)).1
  have n:=(E.base j (by decide:1<3)).1
  have u:=(E.base j (by decide:2<3)).1
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> omega
theorem toll (j:J≠I) (k:K≠I)(kj:K≠J)(hb:b<3)(hc:c<3)
   (o:overlap cs I K a c=0):
   Fjord.minHits 1 (overlap cs I J a b) ≤ overlap cs K J c b :=by
  have t:=E.tint j hb
  have g:=E.tint k hc
  have l:=E.g
  have z:=Seven.balanced E.F.shape E.F.cover (Ne.symm k) E.good hc o (by omega) J b j (Ne.symm kj) hb
  dsimp only [twice] at z
  unfold Fjord.minHits
  simp only [Nat.one_ne_zero,if_false,if_true]; split<;>omega
end Calm
def missing (cs:List Nat)(I:Col)(a w:Nat)(L:Col) := overlap cs I L a (digit w L)=0
def hit0 (cs:List Nat)(I:Col)(a w:Nat)(L:Col) := if L=I then 0 else if overlap cs I L a (digit w L)=0 then 1 else 0
def degree0 (cs:List Nat)(I:Col)(a w:Nat) := total cols (hit0 cs I a w)
def site (I:Col)(i:Nat) := exch 8 I ⟨i%8,by have h:=Nat.mod_lt i (by decide:0<8);omega⟩
theorem siteInfo (I:Col)(hi:i<8) :
    site I i≠I ∧ ∀x,byPlace (cast8 I x) i=digit x (site I i):=by
  have e:site I i=exch 8 I ⟨i,by omega⟩:=congrArg (exch 8 I) (Fin.ext (Nat.mod_eq_of_lt hi))
  rw [e]
  refine ⟨?_,castHit I hi⟩
  intro p
  have g:=Ordered.exch_inj 8 I (p.trans (Ordered.exch_first _ _).symm)
  have h:=congrArg Fin.val g;change i=8 at h;omega
theorem siteFull (I:Col) : (I::(List.range 8).map (site I)).Perm cols:=by
  apply Inlet.full
  · apply List.nodup_cons.mpr
    constructor
    · intro h;obtain ⟨i,m,e⟩:=List.mem_map.mp h;exact (siteInfo I (List.mem_range.mp m)).1 e
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i j mi mj e z
    have r:=congrArg Fin.val (Ordered.exch_inj 8 I z)
    change i%8=j%8 at r
    rw [Nat.mod_eq_of_lt (List.mem_range.mp mi),Nat.mod_eq_of_lt (List.mem_range.mp mj)] at r
    exact e r
  · exact fun _ _=>(present _).1
  rw [List.length_cons,List.length_map,List.length_range];rfl

theorem siteCt (I:Col)(a w:Nat)(cs:List Nat) (s:Nat) :
    Inlet.counts 8 (liftH cs I a) (cast8 I w) s=
    total (List.range 8) (fun i=>if overlap cs I (site I i) a (digit w (site I i))=s then 1 else 0):=by
  apply total_eq;intro i hi
  have t:=(siteInfo I (List.mem_range.mp hi)).2
  rw [Inlet.loadAt,t,imageSome _ _ t]

theorem degreeEq (I:Col)(a w:Nat)(cs:List Nat):
   degree0 cs I a w=Inlet.counts 8 (liftH cs I a) (cast8 I w) 0:=by
  rw [degree0,←total_perm (siteFull I),total_cons,hit0,if_pos rfl,Nat.zero_add,siteCt]
  have u:total ((List.range 8).map (site I)) (hit0 cs I a w) =
      total (List.range 8) (fun i=>hit0 cs I a w (site I i)):=by simp [total,Function.comp_def]
  rw [u];apply total_eq;intro i mi
  rw [hit0,if_neg (siteInfo I (List.mem_range.mp mi)).1]

theorem Calm.select (E:Calm cs I a):∃w∈cs,digit w I≠a ∧ degree0 cs I a w ≤4 ∧
   ∃J,J≠I ∧ overlap cs I J a (digit w J)=2:=by
  have e:=lift E.F E.g E.q
  obtain ⟨_,m,t,s⟩:=Inlet.force e ((highSize _ _ _).trans E.g)
  obtain ⟨w,mw,rfl⟩:=List.mem_map.mp m
  obtain ⟨mem,off⟩:=List.mem_filter.mp mw
  simp [chooseIn] at off
  refine ⟨w,mem,off,by rwa [degreeEq],?_⟩
  rw [siteCt] at t
  by_cases r:∃J,J≠I ∧ overlap cs I J a (digit w J)=2
  · exact r
  rw [total_eq _ _ (fun _=>0) (by
    intro i mi
    exact if_neg (fun u=>r ⟨_,(siteInfo I (List.mem_range.mp mi)).1,u⟩)),total_const,Nat.mul_zero] at t
  omega
end Bay
end K3.Fair.Ridge
