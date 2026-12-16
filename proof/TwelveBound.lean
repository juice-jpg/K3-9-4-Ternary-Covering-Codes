import TwelvePrice
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
open K3.Nine K3.Ten
variable {xs ys : Mixed}
theorem num_perm (k : Nat) (h : xs.Perm ys) : num k xs=num k ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [num_cons,num_cons,ih]
  | swap a b l => simp only [num_cons];omega
  | trans _ _ i j => exact i.trans j
theorem choose (non : 0<xs.length) :
    ∃ (a : Nat × Nat) (bs : Mixed), xs.Perm (a::bs) ∧ ∀ x∈bs, x.2≤a.2 := by
  induction xs with
  | nil => simp at non
  | cons b bs ih =>
    by_cases empty : bs=[]
    · subst bs;exact ⟨b,[],List.Perm.refl _,by simp⟩
    obtain ⟨a,rs,p,h⟩ := ih (by cases bs <;> simp_all)
    by_cases ge : b.2≤a.2
    · refine ⟨a,b::rs,(p.cons b).trans (.swap a b rs),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact ge
      · exact h _ m
    · refine ⟨b,bs,.refl _,?_⟩
      intro x hx
      rcases List.mem_cons.mp (p.mem_iff.mp hx) with rfl|m
      · omega
      · have w:=h _ m;omega
theorem three (n : xs.length=12) :
    ∃ (a b c : Nat × Nat) (rs : Mixed), xs.Perm (a::b::c::rs) ∧ rs.length=9 ∧
      c.2≤b.2 ∧ b.2≤a.2 ∧ ∀ x∈rs, x.2≤c.2 := by
  obtain ⟨a,s,p,h⟩ := choose (xs:=xs) (by omega)
  have n1 := p.length_eq
  rw [List.length_cons] at n1
  obtain ⟨b,t,u,v⟩ := choose (xs:=s) (by omega)
  have n2 := u.length_eq
  rw [List.length_cons] at n2
  obtain ⟨c,rs,w,z⟩ := choose (xs:=t) (by omega)
  have n3 := w.length_eq
  rw [List.length_cons] at n3
  exact ⟨a,b,c,rs,p.trans ((u.trans (w.cons b)).cons a),by omega,
    v _ (w.mem_iff.mpr List.mem_cons_self),h _ (u.mem_iff.mpr List.mem_cons_self),z⟩

theorem found {k : Nat} (pos : 0<num k xs) : ∃ x∈xs, x.2=k := by
  induction xs with
  | nil => exact False.elim (Nat.lt_irrefl _ pos)
  | cons a bs ih =>
    by_cases h : a.2=k
    · exact ⟨a,List.mem_cons_self,h⟩
    rw [num_cons,if_neg h,Nat.zero_add] at pos
    obtain ⟨x,m,e⟩ := ih pos
    exact ⟨x,List.mem_cons_of_mem _ m,e⟩

def demand (q : Nat) := if q=0 then 13 else if q≤2 then 12 else 11

theorem sortCaps {a b c : Nat × Nat} {q : Nat} (f : Caps 2 4 (a::b::c::xs))
    (cb : c.2≤b.2) (ba : b.2≤a.2) (last : ∀ p∈xs, p.2≤c.2)
    (h : q=num 4 (a::b::c::xs)) (u : q≤3)
    (low : num 3 (a::b::c::xs)+2*q<demand q) :
    a.2≤rad q 0+1 ∧ b.2≤rad q 1+1 ∧ c.2≤rad q 2+1 ∧
    Caps 2 3 xs ∧ num 3 xs≤9-lights q := by
  have t := f a (by simp)
  have k := f b (by simp)
  have j := f c (by simp)
  simp only [num_cons] at h low
  have xCap : Caps 2 3 xs := by
    intro x hx
    have r := last x hx
    have e := f x (by simp [hx])
    by_cases x4 : x.2=4
    · have v := term_le_total hx (fun p => if p.2=4 then 1 else 0)
      rw [if_pos x4] at v
      change 1≤num 4 xs at v
      split at h <;> split at h <;> split at h <;> omega
    · omega
  have miss : num 4 xs=0 := by
    by_cases g : 0<num 4 xs
    · obtain ⟨v,w,s⟩ := found g
      have z:=xCap v w;omega
    · omega
  have shape : (q=0 ∧ a.2≤3) ∨ (q=1 ∧ a.2=4 ∧ b.2≤3) ∨
      (q=2 ∧ a.2=4 ∧ b.2=4 ∧ c.2≤3) ∨
      (q=3 ∧ a.2=4 ∧ b.2=4 ∧ c.2=4) := by
    split at h <;> split at h <;> split at h <;> omega
  refine ⟨?_,?_,?_,xCap,?_⟩
  · unfold rad;split <;> omega
  · unfold rad;split <;> omega
  · unfold rad;split <;> omega
  by_cases p : 0<num 3 xs
  · obtain ⟨v,w,s⟩ := found p
    have y := last v w
    rcases shape with ⟨e,_⟩|⟨e,_,_⟩|⟨e,_,_,_⟩|⟨e,_,_,_⟩ <;>
      simp [e,lights,demand] at low ⊢ <;>
      repeat' first | omega | split at low
  · omega
#print axioms sortCaps
end K3.OldTwelve

namespace K3.OldTwelve
open K3.Nine K3.Ten
variable {bs xs : Mixed} {q : Nat}

def Envelope (q a b c : Nat) :=
  ∃ k l m, valid q k=true ∧ l≤m ∧ lights q*l + (9-lights q)*m < due k a b c ∧
    ∀ z<729, benefit k a b c z 1 ≤ l ∧ benefit k a b c z 2 ≤ m

theorem getEnvelope {f : Nat → Plan} (hq : q≤3) (test : go q f 6 opts 1 0=true)
    {a b c : Nat} (ha : a<729) (hb : b<729) (hc : c<729) : Envelope q a b c := by
  let u := f (tag 6 a b c)
  have pass (z : Nat) (hz : z<729) : certify q u (OldEleven.entries 6 a b c z) = true := by
    obtain ⟨ys,len,sub,h1,h2⟩ := generate 6 a b c z ha hb hc hz
    have p := fromAll _ _ _ _ _ _ ys test len sub
    rw [Nat.zero_add,Nat.one_mul,h1,h2] at p
    exact p
  have ok := pass 0 (by decide)
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq] at ok
  have validK := accepted hq ok.1.1.1.1
  rw [(valueCost validK a b c 0).1] at ok
  refine ⟨u.k,u.l,u.m,validK,ok.1.2,ok.2,?_⟩
  intro z hz
  have w := pass z hz
  obtain ⟨_,g,k⟩ := valueCost validK a b c z
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,g,k] at w
  exact ⟨w.1.1.1.2,w.1.1.2⟩

def paid (k a b c : Nat) (p : Nat × Nat) (t : Nat) :=
  if dist 6 p.1 t < p.2 then fee k a b c t else 0
theorem bill {a b c : Nat × Nat} {k : Nat}
    (ok : valid q k=true) (u : a.2≤rad q 0+1) (v : b.2≤rad q 1+1)
    (w : c.2≤rad q 2+1) (cv : mixedCover 6 (a::b::c::bs)) :
    due k a.1 b.1 c.1 ≤ total bs (fun p => total (List.range 729) (paid k a.1 b.1 c.1 p)) := by
  rw [total_swap bs (List.range 729) (paid k a.1 b.1 c.1)]
  apply total_le
  intro t ht
  have live := maskRange ok (OldEleven.bound 6 a.1 t) (OldEleven.bound 6 b.1 t) (OldEleven.bound 6 c.1 t)
  rcases live with zero|⟨i,j,l⟩
  · unfold fee;rw [zero];exact Nat.zero_le _
  obtain ⟨p,mem,h⟩ := cv t (List.mem_range.mp ht)
  simp only [List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|m
  · omega
  · omega
  · omega
  have lim := term_le_total m (fun p => paid k a.1 b.1 c.1 p t)
  rwa [show paid k a.1 b.1 c.1 p t=fee k a.1 b.1 c.1 t by exact if_pos h] at lim

theorem smallTicket (k a b c l m : Nat) (p : Nat × Nat) (ok : 2≤p.2 ∧ p.2≤3)
    (lim : benefit k a b c p.1 1 ≤ l ∧ benefit k a b c p.1 2 ≤ m) :
    total (List.range 729) (paid k a b c p) ≤
      (if p.2=2 then 1 else 0)*l + (if p.2=3 then 1 else 0)*m := by
  rcases (show p.2=2 ∨ p.2=3 by omega) with h|h
  · suffices e : total (List.range 729) (paid k a b c p) = benefit k a b c p.1 1 by
      rw [e,h];simpa using lim.1
    apply total_eq;intro t _;unfold paid;rw [h];split <;> split <;> omega
  · suffices e : total (List.range 729) (paid k a b c p) = benefit k a b c p.1 2 by
      rw [e,h];simpa using lim.2
    apply total_eq;intro t _;unfold paid;rw [h];split <;> split <;> omega

theorem blocked {f : Nat → Plan} (h : q=num 4 bs) (hq : q≤3)
    (test : go q f 6 opts 1 0=true) (pr : Proper 6 bs) (caps : Caps 2 4 bs)
    (cv : mixedCover 6 bs) (n : bs.length=12) : demand q ≤ num 3 bs + 2*q := by
  by_cases yes : demand q ≤ num 3 bs + 2*q
  · exact yes
  obtain ⟨a,b,c,rs,p,nr,cb,ba,last⟩ := three n
  have sorted : Caps 2 4 (a::b::c::rs) := fun x m => caps x (p.mem_iff.mpr m)
  have good : Proper 6 (a::b::c::rs) := fun x m => pr x (p.mem_iff.mpr m)
  have cover : mixedCover 6 (a::b::c::rs) := by
    intro t ht
    obtain ⟨x,m,d⟩ := cv t ht
    exact ⟨x,p.mem_iff.mp m,d⟩
  have low := Nat.lt_of_not_le yes
  rw [num_perm 4 p] at h
  rw [num_perm 3 p] at low
  obtain ⟨ma,mb,mc,weak,small⟩ := sortCaps sorted cb ba last h hq low
  obtain ⟨k,l,m,ok,lm,strict,bounds⟩ := getEnvelope hq test
    (good a (by simp)) (good b (by simp)) (good c (by simp))
  have per (x : Nat × Nat) (mem : x ∈ rs) :
      total (List.range 729) (paid k a.1 b.1 c.1 x) ≤
      (if x.2=2 then 1 else 0)*l + (if x.2=3 then 1 else 0)*m :=
    smallTicket _ _ _ _ _ _ x (weak _ mem) (bounds _ (good x (by simp [mem])))
  have bound := Nat.le_trans (bill ok ma mb mc cover) (total_le rs _ _ per)
  rw [total_add,total_mul,total_mul] at bound
  change due k a.1 b.1 c.1 ≤ num 2 rs*l+num 3 rs*m at bound
  have v : num 2 rs+num 3 rs=9 := by
    have w := digits rs (fun x r => by have d := weak x r;omega)
    have no := drop_low (tailCaps (tailCaps (tailCaps sorted))) 1 (by decide)
    have none : num 4 rs=0 := by
      by_cases p : 0<num 4 rs
      · obtain ⟨x,u,e⟩ := found p
        have m := weak x u;omega
      · omega
    omega
  have lt : lights q≤9 := by unfold lights;repeat' first | omega | split
  let d := 9-lights q-num 3 rs
  have eq1 : num 2 rs=lights q+d := by dsimp only [d];omega
  have eq2 : 9-lights q=num 3 rs+d := by dsimp only [d];omega
  have monotone := Nat.mul_le_mul_left d lm
  rw [eq1,Nat.add_mul] at bound
  rw [eq2,Nat.add_mul] at strict
  omega
#print axioms blocked
end K3.OldTwelve
