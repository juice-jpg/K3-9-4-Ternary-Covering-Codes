import TwelveShape
import TwelveRich50
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve.Five
open K3.OldTwelve.Rich
variable {hs ms ls : List Nat} {a b c x y : Nat}

def totals (hs ms ls : List Nat) (u : Nat) :=
    total hs (fun t => dist 5 u t)+total ms (fun t => dist 5 u t)+total ls (fun t => dist 5 u t)
structure Slice (hs ms ls : List Nat) : Prop where
  good : Good 5 hs
  mgood : Good 5 ms
  lgood : Good 5 ls
  cover : ∀ z<243, Hit 5 2 hs z ∨ Hit 5 1 ms z ∨ Hit 5 0 ls z
  quota : ∀ z<243, totals hs ms ls z=40

theorem sum_move {α : Type} {u v : List α} (f : α → Nat) (p : u.Perm v) :
    total u f=total v f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [total_cons,total_cons,ih]
  | swap => simp only [total_cons];omega
  | trans _ _ x y => exact x.trans y

theorem move {gs : List Nat} (B : Slice hs ms ls) (p : hs.Perm gs) : Slice gs ms ls where
  good := fun x m => B.good x (p.mem_iff.mpr m)
  mgood := B.mgood
  lgood := B.lgood
  cover := by
    intro z hz
    rcases B.cover z hz with ⟨x,m,h⟩|e
    · exact .inl ⟨x,p.mem_iff.mp m,h⟩
    · exact .inr e
  quota := by
    intro z hz
    have h := B.quota z hz
    unfold totals at h ⊢
    rw [sum_move _ p] at h;exact h

theorem headGrant (B : Slice (a::b::c::hs) ms ls) {k : Nat} (ok : valid 0 k=true) :
    due k a b c ≤
      total hs (fun x => benefit k a b c x 2) + total ms (fun x => benefit k a b c x 1) +
      total ls (fun x => benefit k a b c x 0) := by
  let pay := fun r x t => if dist 5 x t ≤ r then fee k a b c t else 0
  rw [show (fun x => benefit k a b c x 2)=(fun x => total (List.range 243) (pay 2 x)) from rfl,
      show (fun x => benefit k a b c x 1)=(fun x => total (List.range 243) (pay 1 x)) from rfl,
      show (fun x => benefit k a b c x 0)=(fun x => total (List.range 243) (pay 0 x)) from rfl,
      total_swap _ _ (pay 2),total_swap _ _ (pay 1),total_swap _ _ (pay 0),←total_add,←total_add]
  apply total_le
  intro t ht
  have bound (x : Nat) := Nat.le_trans (OldEleven.bound 5 x t) (show 5≤6 by decide)
  rcases maskRange ok (bound a) (bound b) (bound c) with zero|⟨u,v,w⟩
  · unfold fee;rw [zero];exact Nat.zero_le _
  simp [rad] at u v w
  have via {x r : Nat} {us : List Nat} (m : x∈us) (d : dist 5 x t≤r) :
      fee k a b c t ≤ total us (fun y => pay r y t) := by
    have v := term_le_total m (fun y => pay r y t)
    rwa [show pay r x t = fee k a b c t from if_pos d] at v
  rcases B.cover t (List.mem_range.mp ht) with ⟨x,m,h⟩|⟨x,m,h⟩|⟨x,m,h⟩
  · simp only [List.mem_cons] at m
    rcases m with rfl|rfl|rfl|m
    · omega
    · omega
    · omega
    · have e := via m h;omega
  · have e := via m h;omega
  · have e := via m h;omega

theorem cap {xs : List Nat} (hg : Good 5 xs) {f : Nat → Nat} {r : Nat}
    (pr : ∀ x<243, f x≤r) : total xs f≤xs.length*r := by
  rw [← total_const xs r]
  exact total_le _ _ _ (fun x m => pr x (hg x m))

theorem slice3 (B : Slice (a::b::c::hs) ms ls) : a<243 ∧ b<243 ∧ c<243 ∧ Good 5 hs :=
  ⟨B.good _ (by simp),B.good _ (by simp),B.good _ (by simp),
   fun x m => B.good _ (by simp [m])⟩
#print axioms headGrant
end K3.OldTwelve.Five

namespace K3.OldTwelve.Five
open K3.OldTwelve.Rich
variable {hs ms ls : List Nat} {a b c x y : Nat} {u v : Nat → Plan}

def Tested (u v : Nat → Plan) : Prop :=
  ∀ a b c d : Nat, a<243 → b<243 → c<243 → d<243 →
    combined u v (tag 5 a b c) (OldEleven.entries 5 a b c d) = true

theorem fourRate (run : Tested u v) (B : Slice (a::b::c::hs) ms ls) :
    ∃ k l m, valid 0 k=true ∧ 8*l+m<due k a b c ∧
      ∀ z<243, benefit k a b c z 1≤l ∧ benefit k a b c z 2≤m := by
  obtain ⟨ha,hb,hc,_⟩ := slice3 B
  let p := u (tag 5 a b c)
  have h (z : Nat) (hz : z<243) :
      acceptsKey 0 p.k=true ∧
      OldEleven.lightValue (p.k*OldEleven.entries 5 a b c z) ≤ p.l ∧
      OldEleven.mediumValue (p.k*OldEleven.entries 5 a b c z) ≤ p.m ∧
      8*p.l+p.m<OldEleven.allValue (p.k*OldEleven.entries 5 a b c z) := by
    have q := run a b c z ha hb hc hz
    simp only [combined,use4,Bool.and_eq_true,decide_eq_true_eq] at q
    exact ⟨q.1.1.1.1.1,q.1.1.1.1.2,q.1.1.1.2,q.1.1.2⟩
  have j := h 0 (by decide)
  have ok := accepted (by decide) j.1
  rw [(valueCost ok a b c 0).1] at j
  refine ⟨p.k,p.l,p.m,ok,j.2.2.2,?_⟩
  intro z hz
  have a1 := h z hz
  obtain ⟨_,h2,h1,_⟩ := valueCost ok a b c z
  rw [h1,h2] at a1
  exact ⟨a1.2.1,a1.2.2.1⟩

theorem noFour (run : Tested u v) (B : Slice [a,b,c,x] ms []) (nm : ms.length=8) : False := by
  obtain ⟨k,l,m,ok,gap,lim⟩ := fourRate run B
  have h := headGrant B ok
  have g := cap (f:=fun z => benefit k a b c z 1) B.mgood (fun z hz => (lim z hz).1)
  rw [nm] at g
  have f := (lim x (B.good _ (by simp))).2
  simp only [total_cons,total_nil] at h
  omega

theorem fiveRate (run : Tested u v) (B : Slice (a::b::c::hs) ms ls)
    (nt : tag 5 a b c≠uniformTag) (nr : reds (tag 5 a b c) ≠ 2) :
    ∃ k l m, valid 0 k=true ∧
      ∀ z<243, benefit k a b c z 1≤l ∧ benefit k a b c z 2≤m ∧
       benefit k a b c z 0+6*l+2*m < due k a b c := by
  obtain ⟨ha,hb,hc,_⟩ := slice3 B
  let p := v (tag 5 a b c)
  have h (z : Nat) (hz : z<243) :
      acceptsKey 0 p.k=true ∧
      OldEleven.lightValue (p.k*OldEleven.entries 5 a b c z) ≤ p.l ∧
      OldEleven.mediumValue (p.k*OldEleven.entries 5 a b c z) ≤ p.m ∧
      OldEleven.partWord (p.k*OldEleven.entries 5 a b c z) 0+6*p.l+2*p.m<
        OldEleven.allValue (p.k*OldEleven.entries 5 a b c z) := by
    have q := run a b c z ha hb hc hz
    simp only [combined,use5,nt,nr,or_self,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at q
    exact ⟨q.1.2.1.1.1,q.1.2.1.1.2,q.1.2.1.2,q.1.2.2⟩
  have j := h 0 (by decide)
  have ok := accepted (by decide) j.1
  refine ⟨p.k,p.l,p.m,ok,?_⟩
  intro z hz
  have a1 := h z hz
  obtain ⟨h3,h2,h1,h0⟩ := valueCost ok a b c z
  rw [h1,h2,h0,h3] at a1
  exact a1.2

def Pattern (a b c : Nat) := tag 5 a b c=uniformTag ∨
    red (dist 5 a b)+red (dist 5 a c)+red (dist 5 b c)=2

theorem shape (run : Tested u v) {z : Nat} (B : Slice [a,b,c,x,y] ms [z]) (nm : ms.length=6) :
    Pattern a b c := by
  by_cases nt : tag 5 a b c=uniformTag
  · exact .inl nt
  obtain ⟨ha,hb,hc,_⟩ := slice3 B
  apply Or.inr
  rw [←redCount ha hb hc]
  apply Classical.byContradiction
  intro nr
  obtain ⟨k,l,m,ok,lim⟩ := fiveRate run B nt nr
  have h := headGrant B ok
  have g := cap (f:=fun z => benefit k a b c z 1) B.mgood (fun z hz => (lim z hz).1)
  rw [nm] at g
  have f := (lim x (B.good _ (by simp))).2.1
  have r := (lim y (B.good _ (by simp))).2.1
  have s := (lim z (B.lgood _ (by simp))).2.2
  simp only [total_cons,total_nil] at h
  omega
#print axioms shape
end K3.OldTwelve.Five

namespace K3.OldTwelve.Five
open K3.OldTwelve.Rich
variable {hs ms ls : List Nat} {a b c x y z : Nat} {u v : Nat → Plan}

theorem stranger (ha : a<243) (hb : b<243) (hc : c<243) (hx : x<243)
    (tagged : tag 5 a b c=uniformTag) (r : Pattern a b x) (s : Pattern a c x) :
    dist 5 a x=4 ∧ dist 5 b x=4 ∧ dist 5 c x=4 := by
  obtain ⟨ab,ac,bc,mc⟩ := specialTag ha hb hc tagged
  rcases r with m|g
  · obtain ⟨_,_,_,mx⟩ := specialTag ha hb hx m
    have h : x=c := mx.symm.trans mc
    rw [h] at s
    rcases s with s|s
    · have k := (specialTag ha hc hc s).2.2.1
      rw [same] at k;omega
    · simp [ac,same,red] at s
  · rw [ab] at g
    have d : dist 5 a x=4 ∧ dist 5 b x=4 := by
      simp [red] at g
      split at g <;> split at g <;> omega
    refine ⟨d.1,d.2,?_⟩
    rcases s with s|s
    · have k := (specialTag ha hc hx s).2.1;omega
    · simp [ac,d.1,red] at s
      split at s <;> omega

def score (a b c x : Nat) := dist 5 a x + dist 5 b x + dist 5 c x

theorem unitRate (run : Tested u v) (ha : a<243) (hb : b<243) (hc : c<243)
    (tagged : tag 5 a b c=uniformTag) (x : Nat) (hx : x<243) :
    due unit333 a b c=24 ∧
    3*benefit unit333 a b c x 0 + score a b c x≤12 ∧
    3*benefit unit333 a b c x 1 + score a b c x≤18 ∧
    (score a b c x=12 → 3*benefit unit333 a b c x 2 + score a b c x≤24) := by
  have h := run a b c x ha hb hc hx
  have e : Rich.charge (OldEleven.entries 5 a b c x) = score a b c x := charge_ok (by decide) _ _ _ _ hx
  obtain ⟨w,h2,h1,h0⟩ := valueCost unitValid a b c x
  simp only [combined,special,tagged,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,e,w,h0,h1,h2] at h
  exact ⟨h.2.1.1.1,h.2.1.1.2,h.2.1.2,h.2.2⟩

theorem uniformKill (run : Tested u v) (B : Slice [a,b,c,x,y] ms [z]) (nm : ms.length=6)
    (tagged : tag 5 a b c=uniformTag) (sx : score a b c x=12) (sy : score a b c y=12) : False := by
  obtain ⟨ha,hb,hc,gd⟩ := slice3 B
  have hx := gd x (by simp)
  have hy := gd y (by simp)
  have hz := B.lgood z (by simp)
  have rate := unitRate run ha hb hc tagged
  obtain ⟨due24,_,_,px⟩ := rate x hx
  have py:=(rate y hy).2.2.2 sy
  have pz:=(rate z hz).2.1
  have pay := headGrant B unitValid
  simp only [due24,total_cons,total_nil] at pay
  have pm := cap (f:=fun w => 3*benefit unit333 a b c w 1 + score a b c w)
    B.mgood (fun w hw => (rate w hw).2.2.1)
  rw [nm,total_add,total_lmul] at pm
  obtain ⟨ab,ac,bc,_⟩ := specialTag ha hb hc tagged
  have ta := B.quota a ha
  have tb := B.quota b hb
  have tc := B.quota c hc
  have tot : total ms (score a b c) =
      total ms (fun t => dist 5 a t)+total ms (fun t => dist 5 b t)+total ms (fun t => dist 5 c t) := by
    unfold score;rw [total_add,total_add]
  rw [tot] at pm
  have px' := px sx
  simp only [totals,total_cons,total_nil,same,ab,ac,bc,symm 5 b a,symm 5 c a,symm 5 c b] at ta tb tc
  unfold score at sx sy px' py pz
  omega
#print axioms uniformKill
end K3.OldTwelve.Five

namespace K3.OldTwelve.Five
open K3.OldTwelve.Rich
variable {hs ms ls : List Nat} {a b c x y z : Nat} {u v : Nat → Plan}

theorem redTriangle (run : Tested u v) (B : Slice [a,b,c,x,y] ms [z]) (nm : ms.length=6) :
    red (dist 5 a b)+red (dist 5 a c)+red (dist 5 b c)=2 := by
  rcases shape run B nm with tagged|r
  · obtain ⟨ha,hb,hc,good⟩ := slice3 B
    have Babx : Slice [a,b,x,c,y] ms [z] := move B (.cons a (.cons b (.swap x c [y])))
    have Bacx : Slice [a,c,x,b,y] ms [z] := move B (.trans (.cons a (.swap c b [x,y])) (.cons a (.cons c (.swap x b [y]))))
    have Baby : Slice [a,b,y,c,x] ms [z] := move B (.trans (.cons a (.cons b (.cons c (.swap y x [])))) (.cons a (.cons b (.swap y c [x]))))
    have Bacy : Slice [a,c,y,b,x] ms [z] := move B (.trans (.trans (.cons a (.swap c b [x,y])) (.cons a (.cons c (.cons b (.swap y x []))))) (.cons a (.cons c (.swap y b [x]))))
    obtain ⟨da,db,dc⟩ := stranger ha hb hc (good x (by simp)) tagged (shape run Babx nm) (shape run Bacx nm)
    obtain ⟨ea,eb,ec⟩ := stranger ha hb hc (good y (by simp)) tagged (shape run Baby nm) (shape run Bacy nm)
    exact False.elim (uniformKill run B nm tagged (by rw [score,da,db,dc]) (by rw [score,ea,eb,ec]))
  · exact r

theorem noFive (run : Tested u v) (B : Slice [a,b,c,x,y] ms [z]) (nm : ms.length=6) :
    False := by
  have Babc : Slice [a,b,c,x,y] ms [z] := move B (.refl _)
  have Babx : Slice [a,b,x,c,y] ms [z] := move B (.cons a (.cons b (.swap x c [y])))
  have Baby : Slice [a,b,y,c,x] ms [z] := move B (.trans (.cons a (.cons b (.cons c (.swap y x [])))) (.cons a (.cons b (.swap y c [x]))))
  have Bacx : Slice [a,c,x,b,y] ms [z] := move B (.trans (.cons a (.swap c b [x,y])) (.cons a (.cons c (.swap x b [y]))))
  have Bacy : Slice [a,c,y,b,x] ms [z] := move B (.trans (.trans (.cons a (.swap c b [x,y])) (.cons a (.cons c (.cons b (.swap y x []))))) (.cons a (.cons c (.swap y b [x]))))
  have Baxy : Slice [a,x,y,b,c] ms [z] := move B (.trans (.trans (.trans (.cons a (.cons b (.swap x c [y]))) (.cons a (.swap x b [c,y]))) (.cons a (.cons x (.cons b (.swap y c []))))) (.cons a (.cons x (.swap y b [c]))))
  have Bbcx : Slice [b,c,x,a,y] ms [z] := move B (.trans (.trans (.swap b a [c,x,y]) (.cons b (.swap c a [x,y]))) (.cons b (.cons c (.swap x a [y]))))
  have Bbcy : Slice [b,c,y,a,x] ms [z] := move B (.trans (.trans (.trans (.swap b a [c,x,y]) (.cons b (.swap c a [x,y]))) (.cons b (.cons c (.cons a (.swap y x []))))) (.cons b (.cons c (.swap y a [x]))))
  have Bbxy : Slice [b,x,y,a,c] ms [z] := move B (.trans (.trans (.trans (.trans (.swap b a [c,x,y]) (.cons b (.cons a (.swap x c [y])))) (.cons b (.swap x a [c,y]))) (.cons b (.cons x (.cons a (.swap y c []))))) (.cons b (.cons x (.swap y a [c]))))
  have Bcxy : Slice [c,x,y,a,b] ms [z] := move B (.trans (.trans (.trans (.trans (.trans (.cons a (.swap c b [x,y])) (.swap c a [b,x,y])) (.cons c (.cons a (.swap x b [y])))) (.cons c (.swap x a [b,y]))) (.cons c (.cons x (.cons a (.swap y b []))))) (.cons c (.cons x (.swap y a [b]))))
  have rabc := redTriangle run Babc nm
  have rabx := redTriangle run Babx nm
  have raby := redTriangle run Baby nm
  have racx := redTriangle run Bacx nm
  have racy := redTriangle run Bacy nm
  have raxy := redTriangle run Baxy nm
  have rbcx := redTriangle run Bbcx nm
  have rbcy := redTriangle run Bbcy nm
  have rbxy := redTriangle run Bbxy nm
  have rcxy := redTriangle run Bcxy nm
  omega
#print axioms noFive
end K3.OldTwelve.Five

namespace K3.OldTwelve
open K3.Nine K3.Ten
variable {bs : Mixed} {x n k : Nat}

def lane (k : Nat) (bs : Mixed) :=
  (bs.filter (fun p => p.2==k)).map Prod.fst
theorem inLane : x ∈ lane k bs ↔ (x,k)∈bs := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    change (b==k)=true at v
    rw [beq_iff_eq] at v
    subst b;exact u
  · intro h
    exact List.mem_map.mpr ⟨(x,k),List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

theorem laneLen (k : Nat) (bs : Mixed) : (lane k bs).length=num k bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    by_cases b : x.2=k
    · simp only [lane,List.filter_cons,beq_iff_eq,b,beq_self_eq_true,↓reduceIte,
        List.map_cons,List.length_cons,num_cons] at ih ⊢
      omega
    · simp [lane,num_cons,b] at ih ⊢;exact ih

theorem laneGood (v : Proper n bs) : Good n (lane k bs) := by
  intro x m
  exact v _ (inLane.mp m)

theorem lanePoints (k : Nat) (bs : Mixed) (f : Nat → Nat) :
    total (lane k bs) f = total bs (fun p => if p.2=k then f p.1 else 0) := by
  induction bs with
  | nil => rfl
  | cons p ps ih =>
    unfold lane at *
    rw [List.filter_cons,total_cons]
    by_cases eq : p.2=k
    · simp only [eq,beq_self_eq_true,↓reduceIte,List.map_cons,total_cons,ih]
    · simp [eq,ih]

theorem laneRights (bs : Mixed) (caps : Caps 1 3 bs) (f : Nat → Nat) :
    total (lane 3 bs) f + total (lane 2 bs) f + total (lane 1 bs) f =
    total bs (fun b => f b.1) := by
  rw [lanePoints,lanePoints,lanePoints,←total_add,←total_add]
  apply total_eq;intro x m
  have q:=caps x m
  rcases (show x.2=1 ∨ x.2=2 ∨ x.2=3 by omega) with h|h|h <;> simp [h]

theorem laneFive (pr : Proper 5 bs) (caps : Caps 1 3 bs) (cov : mixedCover 5 bs)
    (flat : ∀ z<243, total bs (fun p => dist 5 z p.1)=40) :
    Five.Slice (lane 3 bs) (lane 2 bs) (lane 1 bs) where
  good := laneGood pr
  mgood := laneGood pr
  lgood := laneGood pr
  cover := by
    intro t ht
    obtain ⟨⟨x,k⟩,m,d⟩ := cov t ht
    have b : 1≤k ∧ k≤3 := caps _ m
    change dist 5 x t<k at d
    rcases (show k=3 ∨ k=2 ∨ k=1 by omega) with rfl|rfl|rfl
    · exact .inl ⟨x,inLane.mpr m,by omega⟩
    · exact .inr (.inl ⟨x,inLane.mpr m,by omega⟩)
    · exact .inr (.inr ⟨x,inLane.mpr m,by omega⟩)
  quota := by
    intro t ht
    rw [Five.totals,laneRights bs caps,flat t ht]

theorem sumFive (caps : Caps 1 3 bs) :
    num 1 bs + num 2 bs + num 3 bs=bs.length ∧
    total bs Prod.snd = num 1 bs + 2*num 2 bs + 3*num 3 bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih (tailCaps caps)
    have h := caps p (by simp)
    simp only [num_cons,List.length_cons,total_cons]
    rcases (show p.2=1 ∨ p.2=2 ∨ p.2=3 by omega) with e|e|e <;> simp [e] <;> omega
theorem countSix (caps : Caps 2 4 bs) :
    num 2 bs + num 3 bs + num 4 bs=bs.length ∧
    total bs Prod.snd = 2*num 2 bs + 3*num 3 bs + 4*num 4 bs := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih (tailCaps caps)
    have h := caps p (by simp)
    simp only [num_cons,List.length_cons,total_cons]
    rcases (show p.2=2 ∨ p.2=3 ∨ p.2=4 by omega) with e|e|e <;> simp [e] <;> omega
#print axioms laneFive
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Nine K3.OldTwelve.Rich

theorem tested5 : Five.Tested map4 map5 := by
  intro a b c d ha hb hc hd
  exact check N5.passed ha hb hc hd

theorem pickHead {xs : List Nat} (len : 0<xs.length) : ∃ a ys, xs=a::ys := by
  cases xs with
  | nil => simp at len
  | cons a ys => exact ⟨a,ys,rfl⟩

theorem list45 {hs ms ls : List Nat} (B : Five.Slice hs ms ls)
    (n : hs.length+ms.length+ls.length=12)
    (hit : 3*hs.length+2*ms.length+ls.length=28) : 6≤hs.length := by
  by_cases ok : 6≤hs.length
  · exact ok
  obtain ⟨a,us,rfl⟩ := pickHead (xs:=hs) (by omega)
  simp only [List.length_cons] at n hit ok ⊢
  obtain ⟨b,vs,rfl⟩ := pickHead (xs:=us) (by omega)
  simp only [List.length_cons] at n hit ok ⊢
  obtain ⟨c,ws,rfl⟩ := pickHead (xs:=vs) (by omega)
  simp only [List.length_cons] at n hit ok ⊢
  obtain ⟨x,rs,rfl⟩ := pickHead (xs:=ws) (by omega)
  simp only [List.length_cons] at n hit ok ⊢
  by_cases zero : rs.length=0
  · have empty : ls=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.eq_nil_of_length_eq_zero zero,empty] at B
    exact False.elim (Five.noFour tested5 B (by omega))
  obtain ⟨y,e⟩ := List.length_eq_one_iff.mp (show rs.length=1 by omega)
  obtain ⟨z,l⟩ := List.length_eq_one_iff.mp (show ls.length=1 by omega)
  rw [e,l] at B
  exact False.elim (Five.noFive tested5 B (by omega))

theorem atLeastSix {bs : Mixed} (pr : Proper 5 bs) (caps : Caps 1 3 bs)
    (cov : mixedCover 5 bs) (flat : ∀ z<243, total bs (fun p => dist 5 z p.1)=40)
    (n : bs.length=12) (hit : total bs Prod.snd=28) : 6≤num 3 bs := by
  obtain ⟨u,v⟩ := sumFive caps
  rw [← laneLen]
  apply list45 (laneFive pr caps cov flat) <;> simp only [laneLen] <;> omega
#print axioms atLeastSix
end K3.OldTwelve
