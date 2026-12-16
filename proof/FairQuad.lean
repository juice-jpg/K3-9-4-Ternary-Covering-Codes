import FairEnd
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
open K3.Thirteen (Loose)
theorem spare {z:Nat} (B:Loose H U (z::Z)) : Loose H (U++Z) [z] where
 good:=B.good
 mgood:=One.append B.mgood (fun _ m=> B.lgood _ (List.mem_cons_of_mem _ m))
 lgood:=fun x m=> B.lgood _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp m)))
 cover:=by
   intro t ht
   rcases B.cover t ht with h|⟨x,m,d⟩|⟨x,m,d⟩
   · exact .inl h
   · exact .inr (.inl ⟨_,List.mem_append.mpr (.inl m),d⟩)
   rcases List.mem_cons.mp m with q|q
   · exact .inr (.inr ⟨_,List.mem_singleton.mpr q,d⟩)
   · exact .inr (.inl ⟨_,List.mem_append.mpr (.inr q),by omega⟩)
theorem oldGate (B:Loose H U Z) (len:H.length+U.length+Z.length=13) :
    5≤H.length ∧ (H.length=5→Z.length=0) := by
  constructor
  · by_cases h:H.length≤4
    · exact False.elim (Thirteen.A (One.fill B) (by rw [List.length_append];omega) h)
    · omega
  intro h
  by_cases v:Z.length=0
  · exact v
  obtain ⟨z,zs,rfl⟩:=OldTwelve.pickHead (xs:=Z) (by omega)
  rw [List.length_cons] at len
  exact False.elim (Thirteen.B (spare B) h (by rw [List.length_append];omega))
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
variable {e i j k l:Col} {bs:Mixed}
theorem toLoose (pr:Proper 5 bs) (caps:Caps 1 3 bs) (cov:mixedCover 5 bs) :
    Loose (lane 3 bs) (lane 2 bs) (lane 1 bs) where
  good:=laneGood pr
  mgood:=laneGood pr
  lgood:=laneGood pr
  cover:=by
    intro t ht
    obtain ⟨⟨x,k⟩,m,d⟩:=cov t ht
    have b:1≤k ∧ k≤3:=caps _ m
    change dist 5 x t<k at d
    rcases (show k=3 ∨ k=2 ∨ k=1 by omega) with rfl|rfl|rfl
    · exact .inl ⟨_,inLane.mpr m,by omega⟩
    · exact .inr (.inl ⟨_,inLane.mpr m,by omega⟩)
    · exact .inr (.inr ⟨_,inLane.mpr m,by omega⟩)
theorem projected4 (B:Tangent.Context cs) (caps:Caps 1 3 (take4 cs i j k l a b c d)) :
    let xs:=take4 cs i j k l a b c d
    Enough 5 (lane 3 xs++lane 2 xs++lane 1 xs) := by
  intro xs v hv q hq
  rw [total_append,total_append,laneRights xs caps]
  let t:Col:=⟨v,by omega⟩
  let t':=exch 8 i (exch 7 (second i j) (exch 6 (more i j k) (exch 5 (last i j k l) t)))
  apply Nat.le_trans (Tangent.balanced B t' q hq)
  apply Nat.le_of_eq
  simp only [group,xs,take4,total,List.map_map,Function.comp_def]
  apply congrArg List.sum;apply List.map_inj_left.mpr
  intro x _
  rw [qty,tail5,One.lowPlace _ hv]
  change (if digit x t'=q then 1 else 0)=(if digit (turn4 i j k l x) t=q then 1 else 0)
  simp only [turn4,turn,digit_rename,t']
def gate4 (t s:Nat) := 5≤t ∧ (t=5→18≤s) ∧ (s=16→7≤t)
theorem upto4 (pr:Proper 5 bs) (caps:Caps 1 3 bs) (cov:mixedCover 5 bs)
    (f:Enough 5 (lane 3 bs++lane 2 bs++lane 1 bs)) (n:bs.length=13)
    (v:total bs Prod.snd=13+s) : gate4 (num 3 bs) s := by
  have p:=toLoose pr caps cov
  have a:=laneLen 3 bs;have b:=laneLen 2 bs;have c:=laneLen 1 bs
  obtain ⟨m,u⟩:=sumFive caps
  obtain ⟨x,y⟩:=oldGate p (by omega)
  refine ⟨by omega,by omega,?_⟩
  intro k
  by_cases l:num 3 bs=6
  · exact False.elim (Four.blocked p f (by omega) (by omega) (by omega))
  omega

def twice4 (cs:List Nat) (i j k l:Col) (a b c d:Nat) :=
   twice cs i j k a b c + overlap cs i l a d + overlap cs j l b d + overlap cs k l c d
def ceiling4 (cs:List Nat) (i j k l:Col) (a b c d:Nat) :=
   ∀x∈cs, on x i a+on x j b+on x k c+on x l d≤2
theorem fourCase (B:Tangent.Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (li:l≠i) (lj:l≠j) (lk:l≠k) (ha:a<3) (hb:b<3) (hc:c<3) (hd:d<3)
    (v:ceiling4 cs i j k l a b c d) :
    gate4 (twice4 cs i j k l a b c d)
      (group cs i a+group cs j b+group cs k c+group cs l d) := by
  let xs:=take4 cs i j k l a b c d
  have caps:Caps 1 3 xs:=by
    intro t ht
    obtain ⟨x,m,rfl⟩:=List.mem_map.mp ht
    specialize v x m
    dsimp [increment,CrossBridge.tally];omega
  have w:total xs Prod.snd=13+(group cs i a+group cs j b+group cs k c+group cs l d):=by
    have p:total cs (fun _=>1)=13:=by rw [total_const,B.len]
    rw [←p]
    unfold group
    rw [←total_add,←total_add,←total_add,←total_add]
    simp only [xs,take4,total,List.map_map,Function.comp_def,increment,CrossBridge.tally]
  have t:num 3 xs=twice4 cs i j k l a b c d:=by
    unfold twice4 twice overlap
    rw [←total_add,←total_add,←total_add,←total_add,←total_add]
    simp only [num,xs,take4,total,List.map_map,Function.comp_def]
    apply congrArg List.sum;apply List.map_inj_left.mpr
    intro x h
    have v0:=v x h
    by_cases o:digit x i=a <;> by_cases p:digit x j=b <;> by_cases u:digit x k=c <;> by_cases t:digit x l=d <;>
      simp [increment,CrossBridge.tally,on,o,p,u,t] at v0 ⊢
  rw [←t]
  exact upto4 proper4 caps (project4 B.good B.cover ij ki kj li lj lk ha hb hc hd)
    (projected4 B caps) (by unfold xs take4;rw [List.length_map,B.len]) w
#print axioms fourCase
end K3.Fair
