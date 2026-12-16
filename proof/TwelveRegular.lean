import TwelveFive
import TwelveRich62
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve.Rich
open K3.Nine
variable {ms : List Nat} {a b c : Nat} {f : Nat → Plan}

def TwoEight (a b : Nat) (ms : List Nat) : Prop :=
  ∀ z<729, dist 6 a z≤3 ∨ dist 6 b z≤3 ∨ Hit 6 2 ms z

theorem selectZ (ha : a<729) (hb : b<729) (gm : Good 6 ms)
    (nm : ms.length=8) (cov : TwoEight a b ms) :
    ∃ c ∈ ms, useful6 (tag 6 a b c)=true := by
  by_cases h : dist 6 a b≤3
  · obtain ⟨z,m⟩ := List.exists_mem_of_length_pos (show 0<ms.length by omega)
    exact ⟨z,m,useful ha hb (gm _ m) (.inl h)⟩
  obtain ⟨_,_,_,_,u,v⟩ := decode (n:=6) (by decide) ha hb ha
  rcases cov _ (midSmall 6 a b ha hb) with e|e|⟨z,m,d⟩
  · omega
  · omega
  rw [symm] at d
  exact ⟨z,m,useful ha hb (gm _ m) (.inr d)⟩

theorem cannot (test : go (use6 f) 6 opts 1 0=true) (ha : a<729) (hb : b<729)
    (gm : Good 6 ms) (nm : ms.length=8) (cov : TwoEight a b ms) : False := by
  obtain ⟨c,m,v⟩ := selectZ ha hb gm nm cov
  have hc := gm _ m
  let u := f (tag 6 a b c)
  have step (z : Nat) (hz : z<729) :
      acceptsKey 2 u.k=true ∧ OldEleven.mediumValue (u.k*OldEleven.entries 6 a b c z)≤u.m ∧
       7*u.m < OldEleven.allValue (u.k*OldEleven.entries 6 a b c z) := by
    have w := check test ha hb hc hz
    simp only [use6,v,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at w
    exact ⟨w.1.1,w.1.2,w.2⟩
  have s := step 0 (by decide)
  have ok := accepted (by decide) s.1
  rw [(valueCost ok a b c 0).1] at s
  have lim (z : Nat) (hz : z<729) : benefit u.k a b c z 2 ≤ u.m := by
    rw [←(valueCost ok a b c z).2.1]
    exact (step z hz).2.1
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp m
  let rs:=xs++ys
  have p : ms.Perm (c::rs) := by rw [eq];exact List.perm_middle
  have len : rs.length=7 := by have h:=p.length_eq;rw [List.length_cons] at h;omega
  have top : total rs (fun z => benefit u.k a b c z 2) ≤ 7*u.m := by
    rw [←len,←total_const]
    apply total_le
    intro z mz
    exact lim _ (gm _ (p.mem_iff.mpr (List.mem_cons_of_mem _ mz)))
  have pay : due u.k a b c ≤ total rs (fun z => benefit u.k a b c z 2) := by
    let g := fun z t => if dist 6 z t≤2 then fee u.k a b c t else 0
    rw [show (fun z => benefit u.k a b c z 2)=(fun z => total (List.range 729) (g z)) from rfl,
        total_swap _ _ g]
    apply total_le
    intro t ht
    rcases maskRange ok (OldEleven.bound 6 a t) (OldEleven.bound 6 b t) (OldEleven.bound 6 c t) with zero|⟨x,y,z⟩
    · unfold fee;rw [zero];exact Nat.zero_le _
    simp [rad] at x y z
    rcases cov t (List.mem_range.mp ht) with d|d|⟨r,mr,d⟩
    · omega
    · omega
    rcases List.mem_cons.mp (p.mem_iff.mp mr) with rfl|n
    · omega
    have e := term_le_total n (fun w => g w t)
    rwa [show g r t=fee u.k a b c t from if_pos d] at e
  omega
#print axioms cannot
end K3.OldTwelve.Rich

namespace K3.OldTwelve
open K3.Nine K3.Ordered
variable {cs : List Nat} {i j k : Col} {a b c d : Nat}
def Flat (cs : List Nat) : Prop := ∀ i : Col, ∀ a < 3, group cs i a=4
structure Level (cs : List Nat) : Prop where
  good : Good 9 cs
  cover : Covers 9 4 cs
  len : cs.length=12
  flat : Flat cs

theorem Level.swap (B : Level cs) (i j : Col) : Level (cs.map (rename (exch i j))) where
  good := by
    intro x m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact renamed_bound _ _
  cover := cover_swap B.good B.cover i j
  len := by simp [B.len]
  flat := by
    intro k d hd
    simpa only [group,total,List.map_map,Function.comp_def,on,digit_rename] using B.flat (exch i j k) d hd
theorem Level.rotate (B : Level cs) (i j k : Col) : Level (cs.map (turn i j k)) := by
  have q := ((B.swap 8 i).swap 7 (second i j)).swap 6 (more i j k)
  simpa only [List.map_map,Function.comp_def,turn] using q

def dim (n : Nat) : Col := ⟨n%9,Nat.mod_lt _ (by decide)⟩
theorem residue (n x : Nat) (j : Col) (hj : j.val<n) :
    digit (x%3^n) j = digit x j := by
  have h : 3^j.val*3 ∣ 3^n := by
    rw [←Nat.pow_succ];exact Nat.pow_dvd_pow 3 hj
  unfold digit
  rw [←Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd x h,Nat.mod_mul_right_div_self]
theorem sky (n x : Nat) (hn : n<9) : x%3^(n+1)/3^n=digit x (dim n) := by
  rw [Nat.pow_succ,Nat.mod_mul_right_div_self,digit,dim]
  simp [Nat.mod_eq_of_lt hn]

theorem rangeCost (B : Level cs) (n z : Nat) (hn : n≤9) :
    total cs (fun x => dist n (z%3^n) (x%3^n)) = 8*n := by
  induction n with
  | zero => simp only [dist,total_const,Nat.mul_zero]
  | succ n ih =>
    have h := ih (by omega)
    let j := dim n
    let e := digit z j
    let f : Nat → Nat := fun x => if digit z j=digit x j then 0 else 1
    have u : total cs f + group cs j e=cs.length := by
      unfold group
      rw [← total_add,total_eq cs _ (fun _ => 1) (by
        intro x _
        dsimp only [e,f,on]
        split <;> split <;> omega),total_const,Nat.mul_one]
    rw [B.flat j e (Nat.mod_lt _ (by decide)),B.len] at u
    simp only [dist,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.le_succ n)),sky n _ (by omega),total_add,h]
    change _+total cs f=_
    omega

theorem closure {n a b l z : Nat} (hn : n≤9)
    (fit : ∀ i : Col, i.val<n → digit a i=digit l i ∨ digit b i=digit l i) :
    dist n (a%3^n) (z%3^n) + dist n (b%3^n) (z%3^n) ≤ n + dist n (l%3^n) (z%3^n) := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    have v := ih (by omega) (fun i h => fit i (by omega))
    have w := fit (dim n) (by simp [dim];omega)
    simp only [dist,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.le_succ n)),sky n _ (by omega)]
    split <;> split <;> split <;> omega

def cost (a b c x : Nat) := 2+on x 8 a+on x 7 b+on x 6 c
def bill6 (cs : List Nat) (a b c : Nat) := cs.map (fun x => (x%3^6,cost a b c x))
theorem bill6_ok (B : Level cs) (ha : a<3) (hb : b<3) (hc : c<3) :
    mixedCover 6 (bill6 cs a b c) ∧ Proper 6 (bill6 cs a b c) ∧
    total cs (cost a b c)=36 := by
  constructor
  · have h := cover_trim (cover_trim (cover_trim (cover_uniform B.cover) a ha) b hb) c hc
    change mixedCover 6 (aux6 cs a b c) at h
    rw [aux6repr B.good] at h;exact h
  refine ⟨?_,?_⟩
  · intro y m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.mod_lt _ (by decide)
  · have u : total cs (cost a b c)=
        cs.length*2+group cs 8 a+group cs 7 b+group cs 6 c := by
      unfold cost group;rw [total_add,total_add,total_add,total_const]
    rw [u,B.len,B.flat _ _ ha,B.flat _ _ hb,B.flat _ _ hc]

#print axioms closure
#print axioms rangeCost
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Nine K3.Ordered
variable {cs : List Nat} {i : Col} {a b c d : Nat}
def Alone (cs : List Nat) (a b c : Nat) : Prop := ∀ x∈cs, cost a b c x≤4
def openColor (bs : Mixed) (i : Col) (d : Nat) :=
  ∀ x∈lane 4 bs, digit x i≠d
def ticket (a b c : Nat) (i : Col) (d x : Nat) := cost a b c x-1+on x i d

theorem extra (B : Level cs) (ha : a<3) (hb : b<3) (hc : c<3)
    (lo : Alone cs a b c) (hi : i.val<6) (hd : d<3)
    (free : openColor (bill6 cs a b c) i d) :
    2≤num 4 (bill6 cs a b c) ∧
    (num 4 (bill6 cs a b c)≤2 → ∀ l∈lane 2 (bill6 cs a b c), digit l i≠d) := by
  let T := cs.map (rename (exch 5 i))
  have Y : Level T := B.swap 5 i
  let ys := aux5 T a b c d
  let w := ticket a b c i d
  have rep : ys=cs.map (fun x => ((rename (exch 5 i) x)%3^5,w x)) := by
    rw [show ys=aux5 T a b c d from rfl,aux5repr Y.good]
    unfold T
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro x _
    have ti : (8 : Col)≠i := by intro h;rw [←h] at hi;contradiction
    have si : (7 : Col)≠i := by intro h;rw [←h] at hi;contradiction
    have fi : (6 : Col)≠i := by intro h;rw [←h] at hi;contradiction
    unfold w ticket cost on
    simp only [Function.comp_def,digit_rename,
      fixed (by decide : (8:Col)≠5) ti,fixed (by decide : (7:Col)≠5) si,
      fixed (by decide : (6:Col)≠5) fi,exch_first]
    apply congrArg (Prod.mk _);omega
  have limits (x : Nat) (m : x∈cs) : 1≤w x ∧ w x≤3 := by
    have u := lo x m
    have v : 2≤cost a b c x := by unfold cost;omega
    have r : cost a b c x=4 → digit x i≠d := by
      intro e
      have c4 : x%3^6∈lane 4 (bill6 cs a b c) :=
        inLane.mpr (List.mem_map.mpr ⟨x,m,by simp [e]⟩)
      have off := free _ c4
      rwa [residue _ _ i hi] at off
    unfold w ticket on
    split <;> omega
  have pr : Proper 5 ys := by
    rw [rep]
    intro t m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.mod_lt _ (by decide)
  have caps : Caps 1 3 ys := by
    rw [rep]
    intro t m
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    exact limits _ n
  have cv : mixedCover 5 ys :=
    cover_trim (cover_trim (cover_trim (cover_trim (cover_uniform Y.cover) a ha) b hb) c hc) d hd
  have flat : ∀ z<243, total ys (fun p => dist 5 z p.1)=40 := by
    intro z hz
    have r := rangeCost Y 5 z (by decide)
    rw [Nat.mod_eq_of_lt (show z<3^5 from hz)] at r
    rw [show ys=aux5 T a b c d from rfl,aux5repr Y.good]
    simpa only [total,List.map_map,Function.comp_def] using r
  have nt : ys.length=12 := by simp [rep,B.len]
  have hit : total ys Prod.snd=28 := by
    rw [rep]
    have e : total cs w+cs.length = total cs (cost a b c)+group cs i d := by
      unfold group
      rw [←Nat.mul_one cs.length,←total_const,←total_add,←total_add]
      apply total_eq
      intro x _
      unfold w ticket cost;omega
    rw [(bill6_ok B ha hb hc).2.2,B.len,B.flat i d hd] at e
    have m : total cs w = 28 := by omega
    simpa only [total,List.map_map,Function.comp_def] using m
  have few := atLeastSix pr caps cv flat nt hit
  let low := fun x => if cost a b c x=2 then on x i d else 0
  have cap : num 3 ys+total cs low ≤ num 4 (bill6 cs a b c)+4 := by
    rw [congrArg (fun t => num 4 (bill6 cs a b c)+t) (B.flat i d hd).symm,rep]
    simp only [num,bill6,group,total,List.map_map,Function.comp_def]
    change total cs (fun x => if w x=3 then 1 else 0) + total cs low ≤
      total cs (fun x => if cost a b c x=4 then 1 else 0) + total cs (fun x => on x i d)
    rw [←total_add,←total_add]
    apply total_le
    intro x _
    unfold w low ticket on
    repeat' first | omega | split
  refine ⟨by omega,?_⟩
  intro lim l m
  obtain ⟨x,m,e⟩ := List.mem_map.mp (inLane.mp m)
  change (x%3^6,cost a b c x)=(l,2) at e
  obtain ⟨xe,h⟩ := Prod.mk.inj e
  rw [←xe,residue _ _ i hi]
  intro eq
  have one := term_le_total m low
  have ex : low x=1 := by simp [low,h,on,eq]
  rw [ex] at one
  omega
#print axioms extra
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Nine K3.Ordered
variable {cs : List Nat} {a b c : Nat} {bs : Mixed}

theorem escape (q : num 4 bs≤2) (i : Col) : ∃ d<3, openColor bs i d := by
  have n : (lane 4 bs).length≤2 := by rw [laneLen];exact q
  have no (xs : List Nat) (l : xs.length≤2) : ∃ d<3, ∀ x∈xs, digit x i≠d := by
    cases xs with
    | nil => exact ⟨0,by decide,by simp⟩
    | cons x t =>
      cases t with
      | nil =>
        by_cases e : digit x i=0
        · exact ⟨1,by decide,by simp [e]⟩
        · exact ⟨0,by decide,by simp [e]⟩
      | cons y s =>
        have z := List.eq_nil_of_length_eq_zero (show s.length=0 by simp only [List.length_cons] at l;omega)
        subst s
        rcases (show (digit x i≠0 ∧ digit y i≠0) ∨ (digit x i≠1 ∧ digit y i≠1) ∨
            (digit x i≠2 ∧ digit y i≠2) by omega) with h|h|h
        · exact ⟨0,by decide,by simp [h]⟩
        · exact ⟨1,by decide,by simp [h]⟩
        · exact ⟨2,by decide,by simp [h]⟩
  exact no _ n

theorem threeDoubles (B : Level cs) (ha : a<3) (hb : b<3) (hc : c<3)
    (lo : Alone cs a b c) : 3≤num 4 (bill6 cs a b c) := by
  let ys:=bill6 cs a b c
  by_cases done : 3≤num 4 ys
  · exact done
  have hi : num 4 ys≤2 := by omega
  obtain ⟨d,hd,off⟩ := escape hi 0
  have mn := (extra B ha hb hc lo (i:=0) (by decide) hd off).1
  change 2≤num 4 ys at mn
  obtain ⟨cv,pr,ht⟩ := bill6_ok B ha hb hc
  have caps : Caps 2 4 ys := by
    intro t m
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    exact ⟨by dsimp only [cost];omega,lo x n⟩
  have nt : ys.length=12 := by simp [ys,bill6,B.len]
  have sum : total ys Prod.snd=36 := by
    simpa only [ys,bill6,total,List.map_map,Function.comp_def] using ht
  obtain ⟨t,u⟩:=countSix caps
  have n2 : (lane 4 ys).length=2 := by rw [laneLen];omega
  have n8 : (lane 3 ys).length=8 := by rw [laneLen];omega
  obtain ⟨x,ts,e⟩ := pickHead (xs:=lane 4 ys) (by omega)
  rw [e,List.length_cons] at n2
  obtain ⟨y,f⟩ := List.length_eq_one_iff.mp (show ts.length=1 by omega)
  rw [f] at e
  have hg : Good 6 [x,y] := by rw [←e];exact laneGood pr
  have hx:=hg x (by simp)
  have hy:=hg y (by simp)
  suffices any : Rich.TwoEight x y (lane 3 ys) by
    exact False.elim (Rich.cannot Rich.N6.passed hx hy (laneGood pr) n8 any)
  intro z hz
  obtain ⟨⟨l,k⟩,m,r⟩ := cv z hz
  change (l,k)∈ys at m
  have bnd : 2≤k ∧ k≤4 := caps _ m
  change dist 6 l z<k at r
  rcases (show k=2 ∨ k=3 ∨ k=4 by omega) with rfl|rfl|rfl
  · have fit (i : Col) (ii : i.val<6) : digit x i=digit l i ∨ digit y i=digit l i := by
      by_cases h : digit x i=digit l i ∨ digit y i=digit l i
      · exact h
      have free : openColor ys i (digit l i) := by
        unfold openColor;rw [e];simp;omega
      have bad := (extra B ha hb hc lo ii (Nat.mod_lt _ (by decide) : digit l i<3) free).2 hi l (inLane.mpr m)
      exact False.elim (bad rfl)
    have bound := closure (z:=z) (by decide : 6≤9) fit
    rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt (show l<3^6 from pr (l,2) m),
      Nat.mod_eq_of_lt (show z<3^6 from hz)] at bound
    omega
  · exact .inr (.inr ⟨l,inLane.mpr m,by omega⟩)
  · have j : l∈lane 4 ys := inLane.mpr m
    rw [e] at j
    simp only [List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl <;> omega
#print axioms threeDoubles
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Nine K3.Ordered
variable {cs : List Nat} {i j k : Col} {a b c : Nat}

def Regular (cs : List Nat) (i : Col) := ∀ a<3, group cs i a=4
theorem transpose (cs : List Nat) (i j : Col) (a b : Nat) :
    overlap cs i j a b = overlap cs j i b a :=
  total_eq cs _ _ (fun _ _ => Nat.mul_comm _ _)
theorem irregular (B : Context cs) (q : ¬Regular cs i) : ∃ a<3, group cs i a=3 := by
  have g := sum_groups cs i
  have r := min3 B i
  have h := r 0 (by decide)
  have k := r 1 (by decide)
  have l := r 2 (by decide)
  rw [B.len] at g
  rcases (show group cs i 0=3 ∨ group cs i 1=3 ∨ group cs i 2=3 ∨
        (group cs i 0=4 ∧ group cs i 1=4 ∧ group cs i 2=4) by omega) with t|t|t|t
  · exact ⟨0,by decide,t⟩
  · exact ⟨1,by decide,t⟩
  · exact ⟨2,by decide,t⟩
  · apply False.elim;apply q;intro a ha
    rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
theorem cross3 (B : Context cs) (reg : Regular cs j) (ij : i≠j) (ha : a<3) (hb : b<3)
    (ga : group cs i a=3) : overlap cs i j a b=1 := by
  have s := split_overlaps cs i j a
  have pos (d : Nat) (hd : d<3) : 0<overlap cs i j a d := by
    have z := eight B i j a d ij ha hd
    have g := reg d hd;omega
  have u := pos 0 (by decide)
  have v := pos 1 (by decide)
  have w := pos 2 (by decide)
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;> omega
theorem flat3 (B : Level cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (ha : a<3) (hb : b<3) (hc : c<3) (none : NoTriple cs i j k a b c) :
    3≤twice cs i j k a b c := by
  let ys := cs.map (turn i j k)
  have m (x : Nat) : cost a b c (turn i j k x) = 2+CrossBridge.tally i j k a b c x := by
    obtain ⟨u,v,w⟩ := turn_ids ij ki kj x
    simp only [cost,CrossBridge.tally,on,u,v,w,Nat.add_assoc]
  have alone : Alone ys a b c := by
    intro y h
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp h
    have r:=CrossBridge.no3 none x e
    rw [m];omega
  have t := threeDoubles (B.rotate i j k) ha hb hc alone
  obtain ⟨h,_⟩ := CrossBridge.classify none
  suffices num 4 (bill6 ys a b c)=CrossBridge.number cs (CrossBridge.tally i j k a b c) 2 by
    rw [←h,←this];exact t
  simp only [num,ys,bill6,total,CrossBridge.number,List.map_map,Function.comp_def,m]
  apply congrArg List.sum
  apply List.map_inj_left.mpr;intro x _
  split <;> split <;> omega

theorem full (B : Context cs) (ri : Regular cs i) (rj : Regular cs j) (ij : i≠j)
    (ha : a<3) (hb : b<3) : 1≤overlap cs i j a b := by
  by_cases pos : 1≤overlap cs i j a b
  · exact pos
  have dis : overlap cs i j a b=0 := by omega
  have none (k : Col) (c : Nat) : NoTriple cs i j k a b c := by
    intro x m
    by_cases h : digit x i=a
    · exact .inr (.inl (disjoint_imp dis x m h))
    · exact .inl h
  have ga:=ri a ha
  have gb:=rj b hb
  have flat : Flat cs := by
    intro k
    by_cases ki : k=i
    · rw [ki];exact ri
    by_cases kj : k=j
    · rw [kj];exact rj
    by_cases u : Regular cs k
    · exact u
    obtain ⟨c,hc,gc⟩ := irregular B u
    have two : twice cs i j k a b c=2 := by
      rw [twice,dis,transpose cs i k,transpose cs j k,cross3 B ri ki hc ha gc,cross3 B rj kj hc hb gc]
    have contra := triple B ij ki kj ha hb hc (none k c) (by omega)
    rw [two] at contra
    change 12≤_ at contra
    omega
  obtain ⟨k,ki,kj⟩ := Double.third_col i j
  have lev : Level cs := ⟨B.good,B.cover,B.len,flat⟩
  have s (c : Nat) (hc : c<3) := flat3 lev ij ki kj ha hb hc (none k c)
  have u:=s 0 (by decide)
  have v:=s 1 (by decide)
  have w:=s 2 (by decide)
  have x:=split_overlaps cs i k a
  have y:=split_overlaps cs j k b
  unfold twice at u v w
  omega
theorem regCap (B : Context cs) (ri : Regular cs i) (rj : Regular cs j) (ij : i≠j)
    (ha : a<3) (hb : b<3) : overlap cs i j a b≤2 := by
  have x := split_overlaps cs i j a
  have s {b : Nat} (h : b<3) := full B ri rj ij ha h
  have u:=s (b:=0) (by decide)
  have v:=s (b:=1) (by decide)
  have w:=s (b:=2) (by decide)
  have g:=ri _ ha
  rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl <;> omega
#print axioms full
end K3.OldTwelve
