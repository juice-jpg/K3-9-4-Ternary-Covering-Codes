import Charges
import Shortcut
import Swap
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Charges
variable {n : Nat} {cs : List Nat} {i j : Col} {a b : Nat}
def high (cs : List Nat) (i j : Col) (a b : Nat) : List Nat :=
  cs.filter (fun x => decide (on x i a + on x j b = 1))
def low (cs : List Nat) (i j : Col) (a b : Nat) : List Nat :=
  cs.filter (fun x => decide (on x i a + on x j b = 0))
def anchor (cs : List Nat) (i j : Col) (a b : Nat) : List Nat :=
  cs.filter (fun x => decide (digit x i = a ∧ digit x j = b))

theorem populations (cs : List Nat) (i j : Col) (a b : Nat) :
    (anchor cs i j a b).length=overlap cs i j a b ∧
    (high cs i j a b).length+2*overlap cs i j a b=group cs i a + group cs j b ∧
    (high cs i j a b).length+(low cs i j a b).length+overlap cs i j a b=cs.length := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x cs ih =>
    unfold anchor high low overlap group at *
    by_cases u : digit x i=a <;> by_cases v : digit x j=b <;>
      simp [on,u,v] at ih ⊢ <;> omega
theorem census (cs : List Nat) (i j k : Col) (a b d : Nat) :
    group cs k d=group (high cs i j a b) k d + group (low cs i j a b) k d +
      group (anchor cs i j a b) k d ∧
    twice cs i j k a b d=overlap cs i j a b + group (high cs i j a b) k d +
      2*group (anchor cs i j a b) k d := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x cs ih =>
    unfold twice anchor high low overlap group at *
    by_cases u : digit x i=a <;> by_cases v : digit x j=b <;>
      simp [on,u,v] at ih ⊢ <;> omega
theorem zero_if {k : Col} {d : Nat}
    (z : group (anchor cs i j a b) k d=0) : NoTriple cs i j k a b d := by
  intro x mem
  by_cases p : digit x i=a
  · by_cases r : digit x j=b
    · have h : x ∈ anchor cs i j a b := List.mem_filter.mpr ⟨mem,by simp [p,r]⟩
      have e := term_le_total h (fun y => on y k d)
      unfold group at z
      rw [z] at e
      right;right
      intro h
      simp [on,h] at e
    exact Or.inr (Or.inl r)
  exact Or.inl p

def trit (x : Nat) (k : Col) : T := ⟨digit x k,Nat.mod_lt _ (by decide)⟩
def turn (r d : T) : T := if d=r then 0 else if d=0 then r else d
def index (cs : List Nat) (h : cs.length=n) (s : Row n) :=
  cs.get ⟨s.val,by rw [h]; exact s.isLt⟩
theorem full_index (cs : List Nat) (h : cs.length=n) : (inds n).map (index cs h) = cs := by
  apply List.ext_getElem (by simp [length_inds,h])
  intro t _ _
  rw [List.getElem_map]
  unfold inds index
  rw [List.getElem_finRange,List.get_eq_getElem]
  rfl
def column (cs : List Nat) (h : cs.length=n) (k : Col) (r : T) (s : Row n) :=
  turn r (trit (index cs h s) k)
theorem count_eq (cs : List Nat) (h : cs.length=n) (k : Col) (r d : T) :
    count (column cs h k r) d = group cs k (turn r d).val := by
  have turn_eq : ∀ p q t : T, same (turn p q) t =
      (if q.val = (turn p t).val then 1 else 0) := by decide +kernel
  have part := congrArg (fun ls => group ls k (turn r d).val) (full_index cs h)
  dsimp only at part
  rw [←part]
  simp only [group,count,total,List.map_map,Function.comp_def,column,turn_eq,on,trit]


theorem one15 (len : cs.length=14)
    (ab : overlap cs i j a b=0) (q : Quota cs i j a b)
    (h : (high cs i j a b).length=8) (k : Col) (ki : k≠i) (kj : k≠j) :
    quota15 (column (high cs i j a b) h k 0) := by
  obtain ⟨an,_,p⟩ := populations cs i j a b
  have e : anchor cs i j a b=[] := List.length_eq_zero_iff.mp (an.trans ab)
  have left : (low cs i j a b).length=6 := by omega
  have need (d : T) : Enough15 (count (column (high cs i j a b) h k 0) d)
        (count (column (low cs i j a b) left k 0) d) := by
    rw [count_eq,count_eq]
    have z : group (anchor cs i j a b) k (turn 0 d).val=0 := by rw [e];rfl
    have f := q k (turn 0 d).val ki kj (turn 0 d).isLt (zero_if z)
    have g := census cs i j k a b (turn 0 d).val
    unfold Enough15
    omega
  exact ⟨_,_,_,count_all (column (low cs i j a b) left k 0),need 0,need 1,need 2⟩

theorem singleton_group (x : Nat) (k : Col) (d : T) :
    group [x] k (turn (trit x k) d).val = if d=0 then 1 else 0 := by
  have fact : ∀ p t : T, (if p.val=(turn p t).val then 1 else 0) = if t=0 then 1 else 0 :=
    by decide +kernel
  simpa only [group,total_cons,total_nil,Nat.add_zero,on,trit] using fact (trit x k) d
theorem one16 (len : cs.length=14) (minG : MinGroup cs 4)
    (ab : overlap cs i j a b=1) (q : Quota cs i j a b)
    (h : (high cs i j a b).length=6) (x : Nat) (e : anchor cs i j a b=[x])
    (k : Col) (ki : k≠i) (kj : k≠j) :
    quota16 (column (high cs i j a b) h k (trit x k)) := by
  have p := (populations cs i j a b).2.2
  have left : (low cs i j a b).length=7 := by omega
  let r := trit x k
  have need (d : T) (nz : d≠0) :
      Enough16 (count (column (high cs i j a b) h k r) d)
        (count (column (low cs i j a b) left k r) d) := by
    rw [count_eq,count_eq]
    have z : group (anchor cs i j a b) k (turn r d).val=0 := by
      rw [e,singleton_group,if_neg nz]
    have f := q k (turn r d).val ki kj (turn r d).isLt (zero_if z)
    have g := census cs i j k a b (turn r d).val
    unfold Enough16
    omega
  refine ⟨_,_,_,count_all (column (low cs i j a b) left k r),?_,need 1 (by decide),need 2 (by decide)⟩
  rw [count_eq,count_eq]
  have z : group (anchor cs i j a b) k (turn r 0).val=1 := by
    rw [e,singleton_group,if_pos rfl]
  have f := minG k (turn r 0).val (turn r 0).isLt
  have g := (census cs i j k a b (turn r 0).val).1
  unfold r at z f g ⊢
  omega


def Outside (i j : Col) (ks : Row 7 → Col) := ∀ r, ks r≠i ∧ ks r≠j

/- The seven selected columns can genuinely be chosen to be exactly
   all coordinates other than i and j, without repetition. -/
def other (i j : Col) (r : Row 7) : Col :=
  let g := exch 8 i
  g (exch 7 (g j) ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩)
def back (i j k : Col) : Row 7 :=
  let g := exch 8 i
  ⟨(exch 7 (g j) (g k)).val % 7, Nat.mod_lt _ (by decide)⟩
theorem other_columns : ∀ i j : Col, i≠j →
    Outside i j (other i j) ∧
    (∀ r s : Row 7, other i j r=other i j s → r=s) ∧
    (∀ k : Col, k≠i → k≠j → other i j (back i j k)=k) := by
  unfold Outside
  decide +kernel
#print axioms other_columns

def Prefix15 (cs : List Nat) (i j : Col) (a b : Nat) : Prop :=
  ∀ ks : Row 7 → Col, Outside i j ks →
    ∃ h : (high cs i j a b).length=8, ∃ m, pop 8 m=4 ∧
       pattern (fun r => column (high cs i j a b) h (ks r) 0) 0 m ≤ 13
def Prefix16 (cs : List Nat) (i j : Col) (a b : Nat) : Prop :=
  ∀ ks : Row 7 → Col, Outside i j ks →
    ∃ x : Nat, anchor cs i j a b=[x] ∧
    ∃ h : (high cs i j a b).length=6, ∃ m, pop 6 m=3 ∧
       pattern (fun r => column (high cs i j a b) h (ks r) (trit x (ks r))) 1 m ≤ 18
theorem bound15 (len : cs.length=14) (ga : group cs i a=4) (gb : group cs j b=4)
    (ab : overlap cs i j a b=0) (q : Quota cs i j a b) : Prefix15 cs i j a b := by
  intro ks ok
  have p := (populations cs i j a b).2.1
  have h : (high cs i j a b).length=8 := by omega
  exact ⟨h,early15 _ (fun r => one15 len ab q h _ (ok r).1 (ok r).2)⟩
theorem bound16 (len : cs.length=14) (minG : MinGroup cs 4)
    (ga : group cs i a=4) (gb : group cs j b=4)
    (ab : overlap cs i j a b=1) (q : Quota cs i j a b) : Prefix16 cs i j a b := by
  intro ks ok
  obtain ⟨p,w,_⟩ := populations cs i j a b
  have h : (high cs i j a b).length=6 := by omega
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp (p.trans ab)
  exact ⟨x,eq,h,early16 _ (fun r => one16 len minG ab q h x eq _ (ok r).1 (ok r).2)⟩

def Prefix (t : Nat) (cs : List Nat) (i j : Col) (a b : Nat) :=
    if t=0 then Prefix15 cs i j a b else Prefix16 cs i j a b
def SliceRoot (t : Nat) : Prop :=
  ∀ cs, Shape14 cs → MinGroup cs 4 →
  ∀ (i j : Col) (a b : Nat), i≠j → a<3 → b<3 →
    group cs i a=4 → group cs j b=4 → overlap cs i j a b=t → Quota cs i j a b →
    Prefix t cs i j a b →
    ∃ x < 3^9, digit x i = a ∧ digit x j = b ∧ ¬Hit 9 4 cs x
theorem slice15 (check : SliceRoot 0) : TwoSlice 0 := by
  intro cs sh G i j a b ij ha hb p q o t
  exact check cs sh G i j a b ij ha hb p q o t (bound15 sh.2.2 p q o t)
theorem slice16 (check : SliceRoot 1) : TwoSlice 1 := by
  intro cs sh G i j a b ij ha hb p q o t
  exact check cs sh G i j a b ij ha hb p q o t (bound16 sh.2.2 G p q o t)
theorem lower15_of_roots (r13 : R13) (r14 : R14) (r15 : SliceRoot 0)
    (r16 : SliceRoot 1) (r17 : R17) : LowerBound 9 4 15 :=
  lower15_of_slices r13 r14 (slice15 r15) (slice16 r16) r17
theorem lower14_of_roots (r13 : R13) (r14 : R14) (r15 : SliceRoot 0)
    (r16 : SliceRoot 1) : LowerBound 9 4 14 :=
  lower14_of_four_slices r13 r14 (slice15 r15) (slice16 r16)
#check lower14_of_roots
#print axioms lower14_of_roots
#check bound15
#check bound16
#check lower15_of_roots
#print axioms bound15
#print axioms bound16
#print axioms lower15_of_roots
end K3.Charges
