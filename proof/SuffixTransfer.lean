import SuffixA
import SuffixC
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Back
set_option maxHeartbeats 60000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
theorem Fit.raise (B:Fit D H U) (h:H.length≤m) (u:H.length+U.length=m+l) :
    ∃ M X,M.length=m ∧ X.length=l ∧ Fit D M X:=by
  let j:=m-H.length
  have e:j≤U.length:=by unfold j;omega
  refine ⟨H++U.take j,U.drop j,?_,?_,B.upper,?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_take,Nat.min_eq_left e];unfold j;omega
  · rw [List.length_drop];unfold j;omega
  · exact One.append B.medium (fun _ h=> B.low _ (List.mem_of_mem_take h))
  · exact fun _ h=>B.low _ (List.mem_of_mem_drop h)
  · intro t ht
    rcases B.fwd t ht with a|⟨y,r,d⟩|⟨y,r,d⟩
    · exact .inl a
    · exact .inr (.inl ⟨y,List.mem_append.mpr (.inl r),d⟩)
    rw [←List.take_append_drop j U] at r
    rcases List.mem_append.mp r with z|z
    · exact .inr (.inl ⟨y,List.mem_append.mpr (.inr z),by omega⟩)
    · exact .inr (.inr ⟨y,z,d⟩)
  · simp only [List.append_assoc,List.take_append_drop]
    simpa only [List.append_assoc] using B.rev
theorem levels (cs:List Nat) (f:Nat→Nat) :
    ((cs.filter (fun x=>f x==3))++(cs.filter (fun x=>f x==2))++
      (cs.filter (fun x=>f x != 3 && f x != 2))).Perm cs:=by
  let left:=cs.filter (fun x=>f x != 3)
  have a:=List.filter_append_perm (fun x=>f x==3) cs
  have b:=List.filter_append_perm (fun x=>f x==2) left
  have h:(left.filter (fun x=>f x==2))=(cs.filter (fun x=>f x==2)):=by
    rw [show left=cs.filter (fun x=>f x != 3) from rfl,List.filter_filter]
    apply List.filter_congr;intro y _;by_cases v:f y=2 <;> simp [v]
  have w:(left.filter (fun x=>!(f x==2)))=(cs.filter (fun x=>f x != 3 && f x != 2)):=by
    rw [show left=cs.filter (fun x=>f x != 3) from rfl,List.filter_filter]
    apply List.filter_congr;intro y _;simp [bne,Bool.and_comm]
  rw [h,w] at b;rw [List.append_assoc]
  exact (b.append_left _).trans a
theorem amount (f:Nat→Nat) (cs:List Nat) (k:Nat):
    (cs.filter (fun x=>f x==k)).length=CrossBridge.number cs f k:=by
  induction cs with
  | nil=>rfl
  | cons x xs ih=>by_cases e:f x=k <;> simp [List.filter_cons,CrossBridge.number,total_cons,e,ih,Nat.add_comm] at *
theorem place {p g:Nat→Nat} (gd:Good 5 (cs.map p)) (top:∀x∈cs,g x<4)
    (r:Safe (cs.map p)) (fwd:mixedCover 5 (cs.map (fun x=>(p x,1+g x)))) :
    ∃D H U,D.length=CrossBridge.number cs g 3 ∧ H.length=CrossBridge.number cs g 2 ∧
      D.length+H.length+U.length=cs.length ∧ Fit D H U:=by
  let A:=cs.filter (fun x=>g x==3)
  let B:=cs.filter (fun x=>g x==2)
  let C:=cs.filter (fun x=>g x != 3 && g x != 2)
  have z:(A++B++C).Perm cs:=levels _ _
  have ok (f:Nat→Bool):Good 5 ((cs.filter f).map p):=by
    intro y m;obtain ⟨x,u,rfl⟩:=List.mem_map.mp m;exact gd _ (List.mem_map_of_mem (List.mem_filter.mp u).1)
  refine ⟨A.map p,B.map p,C.map p,by rw [List.length_map];exact amount _ _ _,by rw [List.length_map];exact amount _ _ _,?_,
    ok _,ok _,ok _,?_,?_⟩
  · rw [List.length_map,List.length_map,List.length_map,←List.length_append,←List.length_append,z.length_eq]
  · intro y hy
    obtain ⟨b,m,d⟩:=fwd _ hy
    obtain ⟨x,v,rfl⟩:=List.mem_map.mp m
    change dist 5 (p x) y<1+g x at d
    have h:=top _ v
    by_cases u:g x=3
    · exact .inl ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨v,beq_iff_eq.mpr u⟩),by omega⟩
    by_cases w:g x=2
    · exact .inr (.inl ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨v,beq_iff_eq.mpr w⟩),by omega⟩)
    exact .inr (.inr ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨v,by simp [w,u]⟩),by omega⟩)
  · rw [←List.map_append,←List.map_append]
    exact r.reorder (z.map p).symm
def WeakFour : Prop := ∀ cs, Shape14 cs → Covers 9 4 cs →
  ∀ (i j k l : Col) (a b c d : Nat),
    i≠j → k≠i → k≠j → l≠i → l≠j → l≠k →
    a<3 → b<3 → c<3 → d<3 →
    let g := increment (tally i j k a b c) l d
    (∀ x ∈ cs, g x < 4) →
      (CrossBridge.number cs g 3 = 0 → 5 ≤ CrossBridge.number cs g 2) ∧
      (CrossBridge.number cs g 3 = 1 → 2 ≤ CrossBridge.number cs g 2)
theorem reverse4 (ok:Good 9 cs) (cov:Covers 9 4 cs) (i j k l:Col) :
    Good 5 (cs.map (tail5 i j k l)) ∧ Safe (cs.map (tail5 i j k l)):=by
  have g:Good 9 (cs.map (turn4 i j k l)):=by
    intro y m;obtain ⟨x,_,rfl⟩:=List.mem_map.mp m;exact renamed_bound _ _
  have r:=bound g (turn4_cover ok cov i j k l)
  constructor
  · intro y h;obtain ⟨_,_,rfl⟩:=List.mem_map.mp h
    exact Nat.mod_lt _ (by decide)
  simpa only [List.map_map,Function.comp_def,tail5] using r
theorem weak : WeakFour:=by
  intro cs s cov i j k l a b c d ij ki kj li lj lk ha hb hc hd
  let g:=increment (tally i j k a b c) l d
  intro t top
  obtain ⟨h,z⟩:=reverse4 s.1 cov i j k l
  have m:=project4 s.1 cov ij ki kj li lj lk ha hb hc hd
  obtain ⟨D,H,U,p,q,r,fit⟩:=place (g:=g) h top z m
  rw [s.2.2] at r
  change (CrossBridge.number cs g 3 = 0 → 5 ≤ CrossBridge.number cs g 2) ∧
      (CrossBridge.number cs g 3 = 1 → 2 ≤ CrossBridge.number cs g 2)
  constructor
  · intro e
    by_cases v:H.length≤4
    · obtain ⟨M,X,y,x,b⟩:=fit.raise (l:=10) v (by omega)
      have f:D=[]:=List.length_eq_zero_iff.mp (by omega)
      rw [f] at b
      exact False.elim (Four.reject b y x)
    omega
  intro e
  by_cases v:H.length≤1
  · obtain ⟨M,X,y,x,b⟩:=fit.raise (l:=12) v (by omega)
    exact False.elim (OneHigh.reject b (by omega) y x)
  omega
#print axioms weak
#check weak
end K3.Fair.Back
