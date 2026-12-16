import ElevenBlocksC
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldEleven
open K3.Nine
variable {bs : Mixed}
def Certificate (q a b c : Nat) : Prop :=
  ∃ l m : Nat, l≤m ∧ (1+q)*l + (10-2*q)*m < due a b c ∧
    ∀ z<729, benefit a b c z 1 ≤ l ∧ benefit a b c z 2 ≤ m

theorem certify (q a b c : Nat) (h : 1≤q) (k : q≤3)
    (ha : a<729) (hb : b<729) (hc : c<729) (ok : allowed q a b c)
    (test : go q 6 (pool q) 1=true) : Certificate q a b c := by
  let w := due a b c
  let l := low w
  let m := maxMid q w
  have check (z : Nat) (hz : z<729) :
      (benefit a b c z 1 ≤ l ∧ benefit a b c z 2 ≤ m) ∧ l ≤ m ∧ (1+q)*l+(10-2*q)*m<w := by
    obtain ⟨ys,len,sub,eq⟩ := produce q h k 6 a b c z ha hb hc hz ok
    have r := done q 6 1 _ ys test len sub
    rw [Nat.one_mul,eq] at r
    obtain ⟨u,v,s⟩ := valueCost a b c z
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq,u,v,s] at r
    exact ⟨r.1.1,r.1.2,r.2⟩
  exact ⟨l,m,(check 0 (by decide)).2.1,(check 0 (by decide)).2.2,fun z hz => (check z hz).1⟩

def large (bs : Mixed) : List Nat := (bs.filter (fun x => x.2==4)).map Prod.fst
theorem countLarge (bs : Mixed) : (large bs).length=num 4 bs := by
  induction bs with
  | nil => rfl
  | cons t ts ih =>
    by_cases b : t.2=4
    · simp only [large,List.filter_cons,beq_iff_eq,b,beq_self_eq_true,↓reduceIte,
        List.map_cons,List.length_cons,num_cons] at ih ⊢
      omega
    · simp [large,num_cons,b] at ih ⊢;exact ih
theorem highMem {p : Nat × Nat} (m : p ∈ bs) (hp : p.2=4) : p.1 ∈ large bs :=
  List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨m,beq_iff_eq.mpr hp⟩,rfl⟩

theorem chooseHigh (pr : Proper 6 bs) (h : 1≤num 4 bs) (r : num 4 bs≤3) :
    ∃ a b c : Nat, a<729 ∧ b<729 ∧ c<729 ∧ allowed (num 4 bs) a b c ∧
       ∀ z ∈ large bs, z=a ∨ z=b ∨ z=c := by
  have good : ∀ z ∈ large bs, z<729 := by
    intro z hz
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hz
    exact pr _ (List.mem_filter.mp m).1
  have e := countLarge bs
  cases eq : large bs with
  | nil => rw [eq,List.length_nil] at e;omega
  | cons a xs =>
    rw [eq] at good e
    have ha := good a (by simp)
    cases xs with
    | nil =>
      simp at e
      refine ⟨a,a,a,ha,ha,ha,by simp [allowed],?_⟩
      simp
    | cons b xs =>
      have hb := good b (by simp)
      cases xs with
      | nil =>
        simp at e
        refine ⟨a,b,b,ha,hb,hb,by simp [allowed,←e],?_⟩
        simp
      | cons c xs =>
        have hc := good c (by simp)
        have nil : xs=[] := List.eq_nil_of_length_eq_zero (by simp at e;omega)
        subst xs
        simp at e
        refine ⟨a,b,c,ha,hb,hc,by simp [allowed,←e],?_⟩
        simp

theorem zeroFee {x a b c t : Nat} (matchH : x=a ∨ x=b ∨ x=c) (inside : dist 6 x t<4) :
    fee a b c t=0 := by
  have lo : min (dist 6 a t) (min (dist 6 b t) (dist 6 c t)) < 4 := by
    rcases matchH with rfl|rfl|rfl <;> omega
  exact if_pos lo

def paid (a b c : Nat) (p : Nat × Nat) (t : Nat) :=
  if dist 6 p.1 t < p.2 then fee a b c t else 0
theorem charge (a b c : Nat) (cv : mixedCover 6 bs) :
    due a b c ≤ total bs (fun p => total (List.range 729) (paid a b c p)) := by
  rw [total_swap bs (List.range 729) (paid a b c)]
  apply total_le
  intro t ht
  obtain ⟨x,m,s⟩ := cv t (List.mem_range.mp ht)
  have v := term_le_total m (fun p => paid a b c p t)
  rwa [show paid a b c x t=fee a b c t by exact if_pos s] at v


theorem ticket (a b c l m : Nat) (p : Nat × Nat) (ok : 2≤p.2 ∧ p.2≤4)
    (lim : benefit a b c p.1 1 ≤ l ∧ benefit a b c p.1 2 ≤ m)
    (inH : p.2=4 → p.1=a ∨ p.1=b ∨ p.1=c) :
    total (List.range 729) (paid a b c p) ≤
      (if p.2=2 then 1 else 0)*l + (if p.2=3 then 1 else 0)*m := by
  rcases (show p.2=2 ∨ p.2=3 ∨ p.2=4 by omega) with k|k|k
  · suffices h : total (List.range 729) (paid a b c p) = benefit a b c p.1 1 by
      rw [h,k];simpa using lim.1
    apply total_eq;intro t _;unfold paid;rw [k];split <;> split <;> omega
  · suffices h : total (List.range 729) (paid a b c p) = benefit a b c p.1 2 by
      rw [h,k];simpa using lim.2
    apply total_eq;intro t _;unfold paid;rw [k];split <;> split <;> omega
  · have z : total (List.range 729) (paid a b c p)=total (List.range 729) (fun _ => 0) := by
      apply total_eq
      intro t _
      rw [paid,k]
      split
      · exact zeroFee (inH k) (by assumption)
      · rfl
    rw [z,total_const,Nat.mul_zero];exact Nat.zero_le _

theorem gap (l m p q r w : Nat) (lm : l≤m)
    (strict : (1+r)*l + (10-2*r)*m < w) (bound : w ≤ p*l+q*m)
    (size : p+q+r=11) : 11≤q+2*r := by
  by_cases yes : 11 ≤ q+2*r
  · exact yes
  let diff := 10-2*r-q
  have eqL : p=1+r+diff := by dsimp only [diff];omega
  have eqM : 10-2*r=q+diff := by dsimp only [diff];omega
  have monotone := Nat.mul_le_mul_left diff lm
  rw [eqL,Nat.add_mul] at bound
  rw [eqM,Nat.add_mul q] at strict
  omega
theorem blocked (pr : Proper 6 bs) (caps : Caps 2 4 bs) (cv : mixedCover 6 bs)
    (n : bs.length=11) (h : 1≤num 4 bs) (r : num 4 bs≤3)
    (test : go (num 4 bs) 6 (pool (num 4 bs)) 1=true) : 11 ≤ num 3 bs+2*num 4 bs := by
  obtain ⟨a,b,c,ha,hb,hc,ok,contains⟩ := chooseHigh pr h r
  obtain ⟨l,m,lm,strict,cap⟩ := certify _ _ _ _ h r ha hb hc ok test
  have per (p : Nat × Nat) (mem : p ∈ bs) :
      total (List.range 729) (paid a b c p) ≤
      (if p.2=2 then 1 else 0)*l + (if p.2=3 then 1 else 0)*m := by
    exact ticket a b c l m p (caps _ mem) (cap _ (pr _ mem))
      (fun k => contains _ (highMem mem k))
  have bound := Nat.le_trans (charge a b c cv) (total_le bs _ _ per)
  rw [total_add,total_mul,total_mul] at bound
  change due a b c ≤ num 2 bs*l + num 3 bs*m at bound
  have sz := (tally6 bs (fun p t => ⟨(caps _ t).1,Nat.le_trans (caps _ t).2 (by decide)⟩)).1
  have o : num 5 bs=0 := by
    unfold num
    rw [total_eq bs _ (fun _ => 0) (by
      intro t mt
      have q := caps t mt
      rw [if_neg (show t.2≠5 by omega)]),total_const,Nat.mul_zero]
  exact gap _ _ _ _ _ _ lm strict bound (by omega)
#print axioms blocked
end K3.OldEleven

namespace K3.OldEleven
open K3.Nine K3.Ten K3.Ordered K3.CrossBridge
variable {bs : Mixed}

def emptyProfiles : List Bundle :=
  (List.range 12).map fun m => ⟨0,11-m,m,0⟩
theorem excludeZero : Anomaly 6 emptyProfiles := by
  apply escalate (impossible_empty 5)
  decide +kernel

theorem localBound (pr : Proper 6 bs) (caps : Caps 2 4 bs) (cv : mixedCover 6 bs)
    (n : bs.length=11) (r : num 4 bs≤3) : 11 ≤ num 3 bs+2*num 4 bs := by
  by_cases h : 1≤num 4 bs
  · exact blocked pr caps cv n h r (testedAll _ h r)
  have z := digits bs (fun p t => ⟨Nat.le_trans (by decide : 1≤2) (caps _ t).1,(caps _ t).2⟩)
  have u := drop_low caps 1 (by decide)
  refine False.elim (excludeZero _ (relax caps) pr cv ?_)
  apply List.mem_map.mpr
  refine ⟨num 3 bs,List.mem_range.mpr (by omega),?_⟩
  change Bundle.mk 0 (11-num 3 bs) (num 3 bs) 0 = Bundle.mk (num 1 bs) (num 2 bs) (num 3 bs) (num 4 bs)
  congr 1 <;> omega

structure Context (cs : List Nat) : Prop where
  good : Good 9 cs
  cover : Covers 9 4 cs
  len : cs.length=11
variable {cs : List Nat} {i j k : Col} {a b c : Nat}

theorem triple (B : Context cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3)
    (none : NoTriple cs i j k a b c) (small : twice cs i j k a b c≤3) :
    11 ≤ group cs i a + group cs j b + group cs k c := by
  let xs := take3 cs i j k a b c
  have caps : Caps 2 4 xs := by
    intro t h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    have e := CrossBridge.no3 none x m
    dsimp only;omega
  have t4 : num 4 xs=number cs (CrossBridge.tally i j k a b c) 2 := by
    simp only [num,xs,take3,number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  have t3 : num 3 xs=number cs (CrossBridge.tally i j k a b c) 1 := by
    simp only [num,xs,take3,number,total,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_inj_left.mpr;intro x _
    split <;> split <;> omega
  obtain ⟨u,w⟩ := classify none
  have v := localBound (bs:=xs) proper3 caps (project3 B.good B.cover ij ki kj ha hb hc)
      (by simp [xs,take3,B.len]) (by omega)
  omega

theorem smallGroup (B : Context cs) (k : Col) : ∃ c<3, group cs k c ≤ 3 := by
  have m := sum_groups cs k
  have l := B.len
  rcases (show group cs k 0≤3 ∨ group cs k 1≤3 ∨ group cs k 2≤3 by omega) with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  · exact ⟨2,by decide,h⟩

theorem eight (B : Context cs) : PairFloor cs 8 := by
  intro i j a b ij ha hb dis
  obtain ⟨k,ki,kj⟩ := Double.third_col i j
  obtain ⟨c,hc,few⟩ := smallGroup B k
  have none : NoTriple cs i j k a b c := by
    intro x m
    by_cases h : digit x i=a
    · exact .inr (.inl (disjoint_imp dis x m h))
    · exact .inl h
  have n := triple B ij ki kj ha hb hc none (Nat.le_trans (Double.disjoint_le dis k c) few)
  omega

theorem min3 (B : Context cs) : MinGroup cs 3 := by
  apply Double.min_three B.good B.cover (eight B) (by decide) (by rw [B.len];decide)
  intro i a ha same j ij b hb full
  have w := Double.tight (eight B) ha same j ij b hb full
  rw [B.len] at w
  omega

#print axioms localBound
#print axioms triple
#print axioms min3
end K3.OldEleven

