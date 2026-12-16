import PairEarly
import CutQ3Cert
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tangent
set_option maxHeartbeats 12000000
open K3.OldCut K3.OldTwelve K3.Nine K3.Ten K3.Ordered K3.CrossBridge
variable {H M U:List Nat} {k n m u:Nat} {bs:Mixed}
theorem promote (B:Can H M U) (hm:M.length≤m) (eq:M.length+U.length=m+u) :
    ∃ M' U', M'.length=m ∧ U'.length=u ∧ Can H M' U' := by
  let j:=m-M.length
  have le:j≤U.length:=by unfold j;omega
  refine ⟨M++U.take j,U.drop j,?_,?_,B.high,?_,?_,?_⟩
  · rw [List.length_append,List.length_take,Nat.min_eq_left le];dsimp [j];omega
  · rw [List.length_drop];dsimp [j];omega
  · exact One.append B.mid (fun _ h=>B.low _ (List.mem_of_mem_take h))
  · exact fun _ h=>B.low _ (List.mem_of_mem_drop h)
  intro t ht
  rcases B.cover t ht with e|⟨y,r,d⟩|⟨y,r,d⟩
  · exact .inl e
  · exact .inr (.inl ⟨y,List.mem_append.mpr (.inl r),d⟩)
  rw [←List.take_append_drop j U] at r
  rcases List.mem_append.mp r with z|z
  · exact .inr (.inl ⟨y,List.mem_append.mpr (.inr z),by omega⟩)
  · exact .inr (.inr ⟨y,z,d⟩)
theorem none0 (B:Can H M U) (l:H.length=0) (r:M.length+U.length=13) : False := by
  obtain rfl:= List.length_eq_zero_iff.mp l
  apply Thirteen.Q0 (M++U) (One.append B.mid B.low) (by rwa [List.length_append])
  intro t ht
  rcases B.cover t ht with ⟨_,f,_⟩|⟨y,m,d⟩|⟨y,m,d⟩
  · cases f
  · exact ⟨_,List.mem_append.mpr (.inl m),d⟩
  · exact ⟨_,List.mem_append.mpr (.inr m),by omega⟩
theorem none1 (B:Can H M U) (l:H.length=1) (r:M.length+U.length=12) (b:M.length≤11) : False := by
  obtain ⟨h,rfl⟩:=List.length_eq_one_iff.mp l
  obtain ⟨M',U',m,u,C⟩:=promote (u:=1) B b r
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp u
  apply One.Q1 (h:=h) (u:=z) (M:=M')
  refine ⟨C.high _ (by simp),C.low _ (by simp),C.mid,m,?_⟩
  intro t ht
  rcases C.cover t ht with ⟨x,r,d⟩|e|⟨x,r,d⟩
  · rw [List.mem_singleton.mp r] at d; exact .inl d
  · exact .inr (.inr e)
  · rw [List.mem_singleton.mp r] at d;exact .inr (.inl d)
theorem fromMixed (g:Proper 6 bs) (p:Caps 2 4 bs) (c:mixedCover 6 bs) :
    Can (lane 4 bs) (lane 3 bs) (lane 2 bs) := by
  refine ⟨laneGood g,laneGood g,laneGood g,?_⟩
  intro t ht
  obtain ⟨⟨y,r⟩,m,d⟩:=c t ht
  have e:=p (y,r) m
  dsimp only at d e
  rcases (show r=4 ∨ r=3 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact .inl ⟨y,inLane.mpr m,by omega⟩
  · exact .inr (.inl ⟨y,inLane.mpr m,by omega⟩)
  · exact .inr (.inr ⟨y,inLane.mpr m,by omega⟩)


def gate (h s:Nat) := (h=0 → False) ∧ (h=1 → 14≤s) ∧ (h=2 → 12≤s) ∧ (h=3 → 12≤s)
theorem totals (p:Caps 2 4 bs) : num 4 bs + num 3 bs + num 2 bs=bs.length := by
  unfold num
  rw [←total_add,←total_add]
  have t:total bs (fun _=>1)=bs.length:=by rw [total_const,Nat.mul_one]
  rw [←t];apply total_eq;intro x h
  have e:=p x h
  split <;> split <;> split <;> omega
theorem amounts (p:Caps 2 4 bs) (g:Proper 6 bs) (c:mixedCover 6 bs) (n:bs.length=13) :
    gate (num 4 bs) (num 3 bs+2*num 4 bs) := by
  have s:=totals p
  have h:=fromMixed g p c
  have a:=laneLen 4 bs;have b:=laneLen 3 bs;have d:=laneLen 2 bs
  refine ⟨fun z=>none0 h (by omega) (by omega),?_,?_,?_⟩
  · intro e;apply Nat.le_of_not_gt;intro f
    exact none1 h (by omega) (by omega) (by omega)
  · intro e;apply Nat.le_of_not_gt;intro f
    obtain ⟨X,Y,l,r,v⟩:=promote (m:=7) (u:=4) h (by omega) (by omega)
    exact OldCut.twoSeven v (by omega) l r
  · intro e;apply Nat.le_of_not_gt;intro f
    obtain ⟨X,Y,l,r,v⟩:=promote (m:=5) (u:=5) h (by omega) (by omega)
    exact OldCut.Q3 v (by omega) l r

structure Context (cs:List Nat) : Prop where
  good : Good 9 cs
  cover : Covers 9 4 cs
  len : cs.length=13
  unique : cs.Nodup
variable {cs : List Nat} {i j k : Col} {a b c : Nat}
theorem triple (B : Context cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3) (none : NoTriple cs i j k a b c) :
    gate (twice cs i j k a b c) (group cs i a+group cs j b+group cs k c) := by
  let xs := take3 cs i j k a b c
  have caps : Caps 2 4 xs := by
    intro t h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    have e:=CrossBridge.no3 none x m
    dsimp only;omega
  have t4:num 4 xs=number cs (CrossBridge.tally i j k a b c) 2 := by
    simp only [num,xs,take3,number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  have t3:num 3 xs=number cs (CrossBridge.tally i j k a b c) 1 := by
    simp only [num,xs,take3,number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  obtain ⟨u,w⟩:=classify none
  have v:=amounts caps proper3 (project3 B.good B.cover ij ki kj ha hb hc)
    (by simp [xs,take3,B.len])
  rwa [t4,t3,w,u] at v
theorem eight (B:Context cs) : PairFloor cs 8 := by
  intro i j a b ij ha hb dis
  apply Nat.le_of_not_gt; intro n
  obtain ⟨k,ki,kj⟩:=Double.third_col i j
  have e (c:Nat) (hc:c<3) :
      4≤group cs k c ∧ (twice cs i j k a b c≤3 → 5≤group cs k c) := by
    have none : NoTriple cs i j k a b c := by
      intro x m
      by_cases h:digit x i=a
      · exact .inr (.inl (disjoint_imp dis x m h))
      · exact .inl h
    have bound:=Double.disjoint_le dis k c
    obtain ⟨u,v,w,z⟩:=triple B ij ki kj ha hb hc none
    rcases (show twice cs i j k a b c=0 ∨ twice cs i j k a b c=1 ∨ twice cs i j k a b c=2 ∨ twice cs i j k a b c=3 ∨ 4≤twice cs i j k a b c by omega) with f|f|f|f|f
    · exact False.elim (u f)
    · specialize v f;omega
    · specialize w f;omega
    · specialize z f;omega
    · omega
  have u:=e 0 (by decide);have v:=e 1 (by decide);have w:=e 2 (by decide)
  have x:=split_overlaps cs i k a
  have y:=split_overlaps cs j k b
  have z:=sum_groups cs k
  rw [B.len] at z
  unfold twice at u v w
  omega
theorem min3 (B:Context cs) : MinGroup cs 3 := by
  apply Double.min_three B.good B.cover (eight B) (by decide) (by rw [B.len];decide)
  intro i a ha same j ij b hb full
  have h:=Double.tight (eight B) ha same j ij b hb full
  have g:=split_overlaps cs j i b
  have e:overlap cs j i b a=2 := by
    unfold overlap
    suffices f:(total cs fun c=>on c j b*on c i a)=(total cs fun c=>on c i a*on c j b) from f.trans full
    exact total_eq _ _ _ (fun _ _=>Nat.mul_comm _ _)
  rw [B.len] at h
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
#print axioms triple
#print axioms eight
#print axioms min3
end K3.Tangent
