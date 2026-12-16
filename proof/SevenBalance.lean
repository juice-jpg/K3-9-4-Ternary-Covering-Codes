import RelaxedBridge
import SevenPrices
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Seven
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
open Relaxed (redact preserves)
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open Tariff (Slice)
section Disjoint
variable {I J K L:Col}
theorem dis3 (o:overlap cs I J a b=0) : NoTriple cs I J K a b c :=by
  intro t u
  by_cases h: digit t I=a
  · exact .inr (.inl (disjoint_imp o t u h))
  · exact .inl h
theorem count (m:MinGroup cs 3) (cross:Cross cs) (ij:I≠J) (ha:a<3) (hb:b<3)
    (o:overlap cs I J a b=0) (w:group cs I a+group cs J b=8)
    (li:L≠I) (lj:L≠J) (hd:d<3) :
    15≤3*twice cs I J L a b d+2*group cs L d:=by
  have h:=cross I J L a b d ij li lj ha hb hd (dis3 o)
  dsimp only at h
  have x:=Double.disjoint_le o L d
  have y:=m L d hd
  omega

theorem more (T:Slice cs) (o:overlap cs T.i T.j T.a T.b=0) (d:Nat) (l:Col):
    twice cs T.i T.j l T.a T.b d≤subgroup cs T.digits 2 l d+subgroup cs T.digits 1 l d:=by
  rw [twice,o,Nat.zero_add]
  unfold overlap subgroup
  rw [←total_add,←total_add]
  apply total_le
  intro x hx
  have h:=disjoint_imp o x hx
  simp only [Slice.digits,CrossBridge.tally,on]
  split <;> split <;> split <;> split <;> first | decide | omega
theorem includeAll (T:Slice cs) (l:Col) (d:Nat):
    group cs l d=subgroup cs T.digits 2 l d+subgroup cs T.digits 1 l d+subgroup cs T.digits 0 l d:=by
  unfold group subgroup
  rw [←total_add,←total_add]
  apply total_eq
  intro x hx
  have h:T.digits x≤2:=no3 T.cap x hx
  rcases (show T.digits x=0 ∨ T.digits x=1 ∨ T.digits x=2 by omega)with r|r|r<;> simp [r]
theorem allowance (T:Slice cs) (m:MinGroup cs 3) (cross:Cross cs)
    (o:overlap cs T.i T.j T.a T.b=0) (w:group cs T.i T.a+group cs T.j T.b=8):
    Quota T.A6 T.B6 T.C6:=by
  intro p hp d hd
  obtain ⟨l,⟨li,lj,lk⟩,j⟩:=T.coordinate hp
  have z:=count m cross T.ij T.A T.B o w li lj hd
  have b:=more T o d l
  have r:=includeAll T l d
  simp only [Slice.A6,Slice.B6,Slice.C6,Slice.alone,Slice.doubles,Slice.miss,multiset,
    total_append,Slice.piece T.digits T.rest p d l j]
  omega
theorem strengthened (stop: ∀ {H M U:List Nat}, OldCut.Can H M U → Quota H M U →
    H.length=3 → M.length=5 → U.length=6 → False)
    (sh:Shape14 cs) (cov:Covers 9 4 cs) (ij:I≠J) (ha:a<3) (hb:b<3)
    (o:overlap cs I J a b=0) (sum:group cs I a+group cs J b=8)
    (ki:K≠I) (kj:K≠J) (hc:c<3) :
    7≤twice cs I J K a b c+group cs K c:=by
  obtain ⟨mn,_,cross⟩:=K3.Bridge.fullCross cs sh cov
  have cap:NoTriple cs I J K a b c:=dis3 o
  have threshold:=count mn cross ij ha hb o sum ki kj hc
  have small:=Double.disjoint_le o K c
  have freq:=mn K c hc
  let T:Slice cs:=⟨I,J,K,a,b,c,ij,ki,kj,ha,hb,hc,cap⟩
  have q:=allowance T mn cross o sum
  have fit:=T.proj sh.1 cov
  have v : T.A6.length=CrossBridge.number cs T.digits 2:=by
    rw [Slice.A6,List.length_map,Slice.doubles,T.count]
  have w : T.B6.length=CrossBridge.number cs T.digits 1:=by
    rw [Slice.B6,List.length_map,Slice.alone,T.count]
  have total:T.A6.length+T.B6.length+T.C6.length=14:=by
    rw [Slice.A6,Slice.B6,Slice.C6,List.length_map,List.length_map,List.length_map,
      ←List.length_append,←List.length_append,T.partition.length_eq,sh.2.2]
  have cl:=CrossBridge.classify cap
  change T.A6.length=CrossBridge.number cs (CrossBridge.tally I J K a b c) 2 at v
  change T.B6.length=CrossBridge.number cs (CrossBridge.tally I J K a b c) 1 at w
  dsimp only at cl
  by_cases z:7≤twice cs I J K a b c+group cs K c
  · exact z
  exact False.elim (stop fit q (by omega) (by omega) (by omega))
def Balanced (cs:List Nat) (i j:Col)(a b:Nat):Prop:=
 ∀(k:Col)(d:Nat), k≠i → k≠j → d<3 →
   let h:=twice cs i j k a b d
   let g:=group cs k d
   1≤h ∧ h≤4 ∧ 4≤g ∧ g≤6 ∧ (h+g=7 ∨ h+g=8)
theorem balanced (sh:Shape14 cs) (cov:Covers 9 4 cs) (ij:I≠J) (ha:a<3) (hb:b<3)
    (o:overlap cs I J a b=0) (sum:group cs I a+group cs J b=8) :
    Balanced cs I J a b:=by
  intro k d ki kj hd
  have solve (c:Nat) (hc:c<3):7≤twice cs I J k a b c+group cs k c:=
    strengthened noThree sh cov ij ha hb o sum ki kj hc
  have u:=solve 0 (by decide)
  have v:=solve 1 (by decide)
  have w:=solve 2 (by decide)
  have z0:=Double.disjoint_le o k 0
  have z1:=Double.disjoint_le o k 1
  have z2:=Double.disjoint_le o k 2
  have z:=Double.disjoint_le o k d
  have q:=sum_groups cs k
  rw [sh.2.2] at q
  have i:=split_overlaps cs I k a
  have j:=split_overlaps cs J k b
  have r:= (K3.Bridge.fullCross cs sh cov).2.2 I J k a b d ij ki kj ha hb hd (dis3 o)
  dsimp only [twice] at r z z0 z1 z2 w v u ⊢
  rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;> omega
#print axioms balanced
#check balanced
end Disjoint
end K3.Fair.Seven
