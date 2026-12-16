import TwelveFinish
import ThirteenCheckA
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Thirteen
open K3.OldTwelve K3.OldTwelve.Rich K3.OldTwelve.Five
variable {hs ms ls : List Nat} {a b c x y : Nat}

structure Loose (hs ms ls : List Nat) : Prop where
  good : Good 5 hs
  mgood : Good 5 ms
  lgood : Good 5 ls
  cover : ∀ z<243, Hit 5 2 hs z ∨ Hit 5 1 ms z ∨ Hit 5 0 ls z

theorem relocate {gs : List Nat} (B : Loose hs ms ls) (p : hs.Perm gs) : Loose gs ms ls where
  good := fun x m => B.good x (p.mem_iff.mpr m)
  mgood := B.mgood
  lgood := B.lgood
  cover := by
    intro z hz
    rcases B.cover z hz with ⟨x,m,h⟩|e
    · exact .inl ⟨x,p.mem_iff.mp m,h⟩
    · exact .inr e

theorem credit (B : Loose (a::b::c::hs) ms ls) {k : Nat} (ok : valid 0 k=true) :
    Five.due k a b c ≤
      total hs (fun x => Five.benefit k a b c x 2) + total ms (fun x => Five.benefit k a b c x 1) +
      total ls (fun x => Five.benefit k a b c x 0) := by
  let pay := fun r x t => if dist 5 x t ≤ r then Five.fee k a b c t else 0
  rw [show (fun x => Five.benefit k a b c x 2)=(fun x => total (List.range 243) (pay 2 x)) from rfl,
      show (fun x => Five.benefit k a b c x 1)=(fun x => total (List.range 243) (pay 1 x)) from rfl,
      show (fun x => Five.benefit k a b c x 0)=(fun x => total (List.range 243) (pay 0 x)) from rfl,
      total_swap _ _ (pay 2),total_swap _ _ (pay 1),total_swap _ _ (pay 0),←total_add,←total_add]
  apply total_le
  intro t ht
  have bound (x : Nat) := Nat.le_trans (OldEleven.bound 5 x t) (show 5≤6 by decide)
  rcases maskRange ok (bound a) (bound b) (bound c) with zero|⟨u,v,w⟩
  · unfold Five.fee;rw [zero];exact Nat.zero_le _
  simp [rad] at u v w
  have via {x r : Nat} {us : List Nat} (m : x∈us) (d : dist 5 x t≤r) :
      Five.fee k a b c t ≤ total us (fun y => pay r y t) := by
    have v := term_le_total m (fun y => pay r y t)
    rwa [show pay r x t = Five.fee k a b c t from if_pos d] at v
  rcases B.cover t (List.mem_range.mp ht) with ⟨x,m,h⟩|⟨x,m,h⟩|⟨x,m,h⟩
  · simp only [List.mem_cons] at m
    rcases m with rfl|rfl|rfl|m
    · omega
    · omega
    · omega
    · have e := via m h;omega
  · have e := via m h;omega
  · have e := via m h;omega

theorem first3 (B : Loose (a::b::c::hs) ms ls) : a<243 ∧ b<243 ∧ c<243 ∧ Good 5 hs :=
  ⟨B.good _ (by simp),B.good _ (by simp),B.good _ (by simp),
   fun x m => B.good _ (by simp [m])⟩

def CoversA (u : Nat → Plan) :=
  ∀ a b c z:Nat,a<243 → b<243 → c<243 → z<243 → tag 5 a b c≠uniformTag →
    let p := u (tag 5 a b c)
    acceptsKey 0 p.k=true ∧
    OldEleven.lightValue (p.k*OldEleven.entries 5 a b c z) ≤ p.l ∧
    OldEleven.mediumValue (p.k*OldEleven.entries 5 a b c z) ≤ p.m ∧
    9*p.l+p.m<OldEleven.allValue (p.k*OldEleven.entries 5 a b c z)

variable {u : Nat → Plan}

theorem fourRateA (run : CoversA u) (B : Loose (a::b::c::hs) ms ls)
    (ne : tag 5 a b c≠uniformTag) :
    ∃ k l m, valid 0 k=true ∧ 9*l+m<Five.due k a b c ∧
      ∀ z<243, Five.benefit k a b c z 1≤l ∧ Five.benefit k a b c z 2≤m := by
  obtain ⟨ha,hb,hc,_⟩ := first3 B
  let p := u (tag 5 a b c)
  have h (z : Nat) (hz : z<243) := run a b c z ha hb hc hz ne
  dsimp only at h
  have j := h 0 (by decide)
  have ok := accepted (by decide) j.1
  rw [(Five.valueCost ok a b c 0).1] at j
  refine ⟨p.k,p.l,p.m,ok,j.2.2.2,?_⟩
  intro z hz
  have a1 := h z hz
  obtain ⟨_,h2,h1,_⟩ := Five.valueCost ok a b c z
  rw [h1,h2] at a1
  exact ⟨a1.2.1,a1.2.2.1⟩

theorem forced (run : CoversA u) (B : Loose [a,b,c,x] ms []) (nm : ms.length=9) :
    tag 5 a b c=uniformTag := by
  apply Classical.byContradiction;intro ne
  obtain ⟨k,l,m,ok,gap,lim⟩ := fourRateA run B ne
  have h := credit B ok
  have g := cap (f:=fun z => Five.benefit k a b c z 1) B.mgood (fun z hz => (lim z hz).1)
  rw [nm] at g
  have f := (lim x (B.good _ (by simp))).2
  simp only [total_cons,total_nil] at h
  omega

theorem fourStop (run : CoversA u) (B : Loose [a,b,c,x] ms []) (nm : ms.length=9) : False := by
  obtain ⟨ha,hb,hc,t⟩ := first3 B
  have hx := t x (by simp)
  have p : [a,b,c,x].Perm [a,b,x,c] := List.Perm.cons a (List.Perm.cons b (List.Perm.swap _ _ _))
  have q : [a,b,c,x].Perm [a,c,x,b] := List.Perm.cons a
      ((List.Perm.swap c b [x]).trans (List.Perm.cons c (List.Perm.swap x b [])))
  obtain ⟨_,_,_,r⟩ := specialTag ha hb hc (forced run B nm)
  obtain ⟨_,_,_,s⟩ := specialTag ha hb hx (forced run (relocate B p) nm)
  obtain ⟨_,_,d,_⟩ := specialTag ha hc hx (forced run (relocate B q) nm)
  rw [←r,←s,same] at d;omega

theorem step (B : Loose hs (x::ms) []) : Loose (x::hs) ms [] where
  good := by
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact B.mgood y List.mem_cons_self
    · exact B.good y m
  mgood := fun y m => B.mgood y (List.mem_cons_of_mem _ m)
  lgood := B.lgood
  cover := by
    intro z hz
    rcases B.cover z hz with ⟨y,m,d⟩|⟨y,m,d⟩|k
    · exact .inl ⟨y,List.mem_cons_of_mem _ m,d⟩
    · rcases List.mem_cons.mp m with rfl|e
      · exact .inl ⟨y,List.mem_cons_self,by omega⟩
      · exact .inr (.inl ⟨y,e,d⟩)
    · exact .inr (.inr k)

theorem drop13 (run : CoversA u) (B : Loose hs ms []) (len : hs.length+ms.length=13)
    (h : hs.length≤4) : False := by
  induction ms generalizing hs with
  | nil => simp at len;omega
  | cons x ms ih =>
    by_cases sm : hs.length<4
    · apply ih (step B)
      · simp at len ⊢;omega
      · simp;omega
    have n : hs.length=4 := by omega
    obtain ⟨a,b,c,d,rfl⟩ := (show ∀ ds : List Nat, ds.length=4 → ∃ a b c d, ds=[a,b,c,d] by
      rintro (_|⟨a,_|⟨b,_|⟨c,_|⟨d,ds⟩⟩⟩⟩) w <;> simp at w
      subst ds;exact ⟨a,b,c,d,rfl⟩) hs n
    exact fourStop run B (by simp at len ⊢;omega)
#print axioms drop13
end K3.Thirteen

namespace K3.Thirteen
open K3.OldTwelve K3.OldTwelve.Rich K3.Nine K3.Ten

theorem pricesA : CoversA R11A.table := by
  intro a b c z ha hb hc hz ne
  have f := check R11A.passed (a:=a) (b:=b) (c:=c) (d:=z) ha hb hc hz
  simp only [R11A.applyRule,ne,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at f
  exact ⟨f.1.1.1,f.1.1.2,f.1.2,f.2⟩

theorem A {hs ms : List Nat} (B : Loose hs ms []) (len : hs.length+ms.length=13)
    (h : hs.length≤4) : False := drop13 pricesA B len h

theorem viaA {bs : Mixed} (b : Proper 5 bs) (v : Caps 2 3 bs) (c : mixedCover 5 bs)
    (len : bs.length=13) (h : num 3 bs≤4) : False := by
  have r : Loose (lane 3 bs) (lane 2 bs) [] := by
    refine ⟨laneGood b,laneGood b,fun _ m => False.elim (List.not_mem_nil m),?_⟩
    intro z hz
    obtain ⟨⟨x,k⟩,m,d⟩ := c z hz
    have s := v (x,k) m
    dsimp only at d s
    rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
    · exact .inr (.inl ⟨x,inLane.mpr m,by omega⟩)
    · exact .inl ⟨x,inLane.mpr m,by omega⟩
  apply A r
  · rw [laneLen,laneLen]
    have g := (sumFive (bs:=bs) (fun x m => by have e:=v x m;omega)).1
    have n : num 1 bs=0 := by
      by_cases a : 0<num 1 bs
      · obtain ⟨x,m,p⟩ := found a
        have u:=v x m;omega
      · omega
    omega
  · rw [laneLen];exact h

theorem Q0 (cs : List Nat) (good : Good 6 cs) (len : cs.length=13)
    (cover : Covers 6 2 cs) : False := by
  have sizes := sum_groups cs 5
  have any : ∃ a,a<3 ∧ group cs 5 a≤4 := by
    rcases (show group cs 5 0≤4 ∨ group cs 5 1≤4 ∨ group cs 5 2≤4 by omega) with h|h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  obtain ⟨a,ha,ga⟩ := any
  apply viaA (proper_trim 5 a (uniform 3 cs)) _ (cover_trim (cover_uniform cover) a ha)
  · simp [trim,uniform,len]
  · have e : num 3 (trim 5 a (uniform 3 cs)) = group cs 5 a := by
      simp only [num,trim,uniform,group,total,List.map_map,Function.comp_def]
      apply congrArg List.sum
      apply List.map_inj_left.mpr
      intro x m
      have n : x/3^5<3 := Nat.div_lt_of_lt_mul (show x<3^5*3 from good x m)
      have r : digit x 5=x/3^5 := Nat.mod_eq_of_lt n
      simp only [on,r]
      split <;> simp
    rwa [e]
  · intro p m
    obtain ⟨x,t,rfl⟩:=List.mem_map.mp m
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp t
    dsimp only
    split <;> decide
#print axioms A
#print axioms Q0
end K3.Thirteen

namespace K3
theorem sixLower14 : LowerBound 6 2 14 := by
  apply lower_of_exact (m:=13) (by decide)
  intro cs good _ len cover
  exact Thirteen.Q0 cs good len cover
#check sixLower14
#print axioms sixLower14
end K3
