import RimPrices
import RelaxedBridge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Rim
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
open Relaxed (redact preserves)
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open Tariff (Slice)
theorem projection (T:Slice cs) (sh:Shape14 cs) (cov:Covers 9 4 cs) : Quota T.A6 T.B6 T.C6:=by
  have q:=shell (turn_good T.i T.j T.k cs) (turn_cover sh.1 cov T.i T.j T.k)
  rw [List.map_map] at q
  have s : Safe (cs.map T.rest) := q
  have p:=s.reorder (T.partition.symm.map T.rest)
  rw [List.map_append,List.map_append] at p
  exact p
#print axioms projection
def Better : Prop := ∀ cs,Shape14 cs → Covers 9 4 cs →
  ∀(i j k:Col)(a b c:Nat),i≠j → k≠i → k≠j → a<3 → b<3 → c<3 → NoTriple cs i j k a b c →
    twice cs i j k a b c=3 → 12≤group cs i a+group cs j b+group cs k c
theorem improve (stop: ∀{H M U}, OldCut.Can H M U → Quota H M U → H.length=3 → M.length=5 → U.length=6 → False):
    Better:=by
  intro cs sh cov i j k a b c ij ki kj ha hb hc cap t
  let T:Slice cs:=⟨i,j,k,a,b,c,ij,ki,kj,ha,hb,hc,cap⟩
  have q:=projection T sh cov
  have fit:=T.proj sh.1 cov
  have v : T.A6.length=CrossBridge.number cs T.digits 2:=by
    rw [Slice.A6,List.length_map,Slice.doubles,T.count]
  have w : T.B6.length=CrossBridge.number cs T.digits 1:=by
    rw [Slice.B6,List.length_map,Slice.alone,T.count]
  have total:T.A6.length+T.B6.length+T.C6.length=14:=by
    rw [Slice.A6,Slice.B6,Slice.C6,List.length_map,List.length_map,List.length_map,
      ←List.length_append,←List.length_append,T.partition.length_eq,sh.2.2]
  have cl:=CrossBridge.classify cap
  have old:=(K3.Bridge.fullCross cs sh cov).2.2 i j k a b c ij ki kj ha hb hc cap
  change T.A6.length=CrossBridge.number cs (CrossBridge.tally i j k a b c) 2 at v
  change T.B6.length=CrossBridge.number cs (CrossBridge.tally i j k a b c) 1 at w
  dsimp only at cl old
  by_cases h:12≤group cs i a+group cs j b+group cs k c
  · exact h
  exact False.elim (stop fit q (by omega) (by omega) (by omega))
#print axioms improve
theorem stronger : Better:=improve noThree
#print axioms stronger
#check stronger
end K3.Fair.Rim
