import TwelveBasic
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldTwelve.Rich
open K3.OldEleven
def go (f : Nat → Nat → Bool) : Nat → List Entry → Nat → Nat → Bool
  | 0, _, p, t => f t p
  | n+1, xs, p, t =>
    (List.range xs.length).all fun j =>
      let u := xs.getD j (0,0)
      go f n (xs.drop j) (p * u.2) (t + u.1)
private theorem slide (as bs : List Entry) (z : Entry) :
    val (as++z::bs) = z.2*val (as++bs) ∧ key (as++z::bs)=z.1+key (as++bs) := by
  constructor
  · simp only [val,List.map_append,List.map_cons,shift]
  · induction as with
    | nil => rfl
    | cons a as ih =>
      change a.1+key (as++z::bs) = z.1+(a.1+key (as++bs))
      omega
theorem fromAll (f : Nat → Nat → Bool) (n p t : Nat) (xs ys : List Entry)
    (passed : go f n xs p t=true) (len : ys.length=n) (sub : ys ⊆ xs) :
    f (t+key ys) (p*val ys)=true := by
  induction n generalizing p t xs ys with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero len]
    change f (t+0) (p*1)=true
    rw [Nat.mul_one];exact passed
  | succ n ih =>
    induction xs with
    | nil =>
      cases ys with
      | nil => simp at len
      | cons a ys => exact False.elim (List.not_mem_nil (sub List.mem_cons_self))
    | cons a xs prev =>
      by_cases inside : a ∈ ys
      · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp inside
        rw [go] at passed
        have z := List.all_eq_true.mp passed 0 (List.mem_range.mpr (by simp))
        simp only [List.drop_zero,List.getD_cons_zero] at z
        obtain ⟨u,v⟩ := slide l r a
        rw [u,v,←Nat.mul_assoc,←Nat.add_assoc]
        apply ih (p*a.2) (t+a.1) (a::xs) _ z
        · simp at len ⊢;omega
        · intro b m
          apply sub
          rcases List.mem_append.mp m with h|h
          · exact List.mem_append_left _ h
          · exact List.mem_append_right _ (List.mem_cons_of_mem a h)
      · apply prev
        · rw [go]
          apply List.all_eq_true.mpr
          intro j hj
          rw [go] at passed
          have x := List.all_eq_true.mp passed (j+1) (List.mem_range.mpr (by simpa using List.mem_range.mp hj))
          simpa only [List.getD_cons_succ,List.drop_succ_cons] using x
        · intro b hb
          exact (List.mem_cons.mp (sub hb)).resolve_left fun e => inside (e ▸ hb)

theorem peel {n p t : Nat} {f : Nat → Nat → Bool} {x : Entry} {xs : List Entry}
    (here : go f n (x::xs) (p*x.2) (t+x.1) = true)
    (tail : go f (n+1) xs p t =true) :
    go f (n+1) (x::xs) p t =true := by
  rw [go] at tail ⊢
  apply List.all_eq_true.mpr
  intro i hi
  cases i with
  | zero => simpa only [List.drop_zero,List.getD_cons_zero] using here
  | succ j =>
    have m := List.mem_range.mpr (show j<xs.length by simpa using List.mem_range.mp hi)
    simpa only [List.drop_succ_cons,List.getD_cons_succ] using List.all_eq_true.mp tail j m
#print axioms fromAll
theorem check {n : Nat} {f : Nat → Nat → Bool} (test : go f n opts 1 0=true)
    {a b c d : Nat} (ha : a<3^n) (hb : b<3^n) (hc : c<3^n) (hd : d<3^n) :
    f (tag n a b c) (entries n a b c d) = true := by
  obtain ⟨ys,len,sub,u,v⟩ := generate n a b c d ha hb hc hd
  have h := fromAll _ _ _ _ _ _ test len sub
  rwa [Nat.zero_add,Nat.one_mul,u,v] at h
end K3.OldTwelve.Rich
namespace K3.OldTwelve.Five
open K3.OldEleven
variable {q k : Nat}

def fee (k a b c t : Nat) := price k (dist 5 a t) (dist 5 b t) (dist 5 c t)
def due (k a b c : Nat) := total (List.range 243) (fee k a b c)
def benefit (k a b c y r : Nat) :=
  total (List.range 243) fun t => if dist 5 y t ≤ r then fee k a b c t else 0
def contrib (k a b c d t z : Nat) :=
  if dist 5 d t=z then fee k a b c t else 0

theorem atDegree (ok : valid q k=true) (a b c d z : Nat)  :
    partWord (k * entries 5 a b c d) z =
        total (List.range 243) (fun t => contrib k a b c d t z) := by
  let f := fun t => k * monom (code (dist 5 a t) (dist 5 b t) (dist 5 c t) (dist 5 d t))
  have cleaned (t : Nat) : f t % scale z *729 < scale z ∧
       (f t / scale z) % radix = contrib k a b c d t z := by
    have g := OldTwelve.one ok _ _ _ (dist 5 d t) z (Nat.le_trans (bound 5 a t) (by decide)) (Nat.le_trans (bound 5 b t) (by decide)) (Nat.le_trans (bound 5 c t) (by decide))
    simpa only [partWord,Nat.shiftRight_eq_div_pow,scale,contrib,f,fee] using g
  have sz : (List.range 243).length ≤ 729 := by simp
  have no := noBleed (List.range 243) f (scale z) (Nat.pow_pos (by decide)) sz
    (fun t _ => (cleaned t).1)
  have start : k * entries 5 a b c d = total (List.range 243) f := (total_lmul _ _ _).symm
  have change : total (List.range 243) (fun t => f t / scale z % radix) =
      total (List.range 243) (fun t => contrib k a b c d t z) :=
    total_eq _ _ _ fun t _ => (cleaned t).2
  have lim : total (List.range 243) (fun t => contrib k a b c d t z) < radix := by
    have x : total (List.range 243) (fun t => contrib k a b c d t z) ≤ total (List.range 243) (fun _ => 22) := by
      apply total_le
      intro t _
      dsimp only [contrib,fee]
      split
      · exact (toothBound ok _).2.1
      · decide
    rw [total_const,List.length_range] at x
    unfold radix;omega
  rw [start,partWord,Nat.shiftRight_eq_div_pow]
  change total (List.range 243) f / scale z % radix = _
  rw [no,modTotal,change,Nat.mod_eq_of_lt lim]
#print axioms atDegree
end K3.OldTwelve.Five


namespace K3.OldTwelve.Five
open K3.OldEleven
theorem valueCost {q k : Nat} (ok : valid q k=true) (a b c d : Nat) :
    allValue (k * entries 5 a b c d) = due k a b c ∧
    mediumValue (k * entries 5 a b c d) = benefit k a b c d 2 ∧
    lightValue (k * entries 5 a b c d) = benefit k a b c d 1 ∧
    partWord (k * entries 5 a b c d) 0 = benefit k a b c d 0 := by
  simp only [allValue,mediumValue,lightValue,atDegree ok a b c d 0,
    atDegree ok a b c d 1,atDegree ok a b c d 2,atDegree ok a b c d 3,
    atDegree ok a b c d 4,atDegree ok a b c d 5,atDegree ok a b c d 6,
    ←total_add,due,benefit]
  refine ⟨total_eq _ _ _ ?_,total_eq _ _ _ ?_, total_eq _ _ _ ?_,total_eq _ _ _ ?_⟩
  all_goals
    intro t _
    have x := bound 5 d t
    have e : dist 5 d t=0 ∨ dist 5 d t=1 ∨ dist 5 d t=2 ∨ dist 5 d t=3 ∨
        dist 5 d t=4 ∨ dist 5 d t=5 ∨ dist 5 d t=6 := by omega
    rcases e with v|v|v|v|v|v|v <;> simp [contrib,v]
#print axioms valueCost
end K3.OldTwelve.Five


namespace K3.OldTwelve.Rich
open K3.OldEleven
set_option exponentiation.threshold 6200

theorem same (n x : Nat) : dist n x x=0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [dist,ih,if_pos rfl]
theorem symm (n x y : Nat) : dist n x y=dist n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [dist,dist,ih];split <;> split <;> omega
theorem identical {n x y : Nat} (hx : x<3^n) (hy : y<3^n) (h : dist n x y=0) :
    x=y := by
  induction n generalizing x y with
  | zero => simp at hx hy;omega
  | succ n ih =>
    rw [dist] at h
    split at h
    · next e =>
      have u := ih (Nat.mod_lt x (Nat.pow_pos (by decide))) (Nat.mod_lt y (Nat.pow_pos (by decide))) (by omega)
      rw [←Nat.div_add_mod x (3^n),←Nat.div_add_mod y (3^n),u,e]
    · omega

theorem atOne {d : Nat} (ys : List Nat) (n : ys.Nodup) (m : d∈ys) (p : Nat) :
    (total ys fun t => if d=t then p else 0) = p := by
  induction ys with
  | nil => simp at m
  | cons a as ih =>
    rw [total_cons]
    obtain ⟨no,nd⟩ := List.nodup_cons.mp n
    by_cases h : d=a
    · subst a
      rw [if_pos rfl,total_eq as _ (fun _ => 0) (by
        intro t mt; exact if_neg (by intro e;apply no;rwa [e])),
        total_const,Nat.mul_zero,Nat.add_zero]
    · rw [if_neg h,Nat.zero_add,ih nd ((List.mem_cons.mp m).resolve_left h)]

def guess (v : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x =>
    let y:=x+2^n
    guess v n (if monom y≤v then y else x)
def bits (p : Nat) := guess (p % period 343) 9 0
theorem extract (e : Fin 343) : guess (monom e.val) 9 0=e.val := by
  exact (show ∀ d : Fin 343, guess (monom d.val) 9 0=d.val by decide +kernel) e
def charge (p : Nat) := bits p % 7 + bits p / 7 % 7 + bits p / 49

theorem charge_ok {n : Nat} (hn : n≤6) (a b c d : Nat) (hd : d<3^n) :
    charge (entries n a b c d)=dist n a d+dist n b d+dist n c d := by
  let e := code (dist n a d) (dist n b d) (dist n c d) 0
  have ha := bound n a d
  have hb := bound n b d
  have hc := bound n c d
  have hsmall : e<343 := by dsimp only [e,code];omega
  have lt : monom e < period 343 := by
    rw [monom,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.pow_lt_pow_of_lt (show 1<2 by decide) (by omega)
  have e0 : entries n a b c d % period 343=monom e := by
    rw [entries,modTotal]
    have he (t : Nat) (mt : t ∈ List.range (3^n)) :
        monom (code (dist n a t) (dist n b t) (dist n c t) (dist n d t)) % period 343 =
        if d=t then monom e else 0 := by
      by_cases eq : d=t
      · subst t;rw [if_pos rfl,same];exact Nat.mod_eq_of_lt lt
      · rw [if_neg eq]
        have z : dist n d t≠0 := fun w => eq (identical hd (List.mem_range.mp mt) w)
        rw [monom,Nat.shiftLeft_eq,Nat.one_mul]
        exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by unfold code;omega))
    rw [total_eq _ _ _ he,atOne _ List.nodup_range (List.mem_range.mpr hd),Nat.mod_eq_of_lt lt]
  have h : bits (entries n a b c d) = e := by
    rw [bits,e0]
    exact extract ⟨e,hsmall⟩
  rw [charge,h]
  dsimp only [e,code];omega

end K3.OldTwelve.Rich

namespace K3.OldTwelve.Rich
open K3.OldEleven
def first (t : Nat) := t % 7
def second (t : Nat) := t / 7 % 7
def third (t : Nat) := t / 49 % 7
def fourth (t : Nat) := t / 343 % 7
def last (t : Nat) := t / 2401
def pairAB (n t : Nat) := n-(first t+second t)
def pairAC (n t : Nat) := n-(first t+third t)
def pairBC (n t : Nat) := n-(first t+fourth t)
def far (n t : Nat) := n-(first t+last t)
def red (d : Nat) := if d=4 then 1 else 0
def reds (t : Nat) := red (pairAB 5 t)+red (pairAC 5 t)+red (pairBC 5 t)
def uniformTag : Nat := 7205

def useful6 (tag : Nat) : Bool := decide (pairAB 6 tag ≤ 3 ∨ far 6 tag ≤ 2)
def use6 (f : Nat → Plan) (t p : Nat) : Bool :=
  if useful6 t then
    let u:=f t
    let v:=u.k*p
    acceptsKey 2 u.k && decide (mediumValue v≤u.m) && decide (7*u.m<allValue v)
  else true

def use4 (f : Nat → Plan) (t p : Nat) : Bool :=
  let u:=f t
  let v:=u.k*p
  acceptsKey 0 u.k && decide (lightValue v≤u.l) && decide (mediumValue v≤u.m) &&
     decide (8*u.l+u.m<allValue v)
def use5 (f : Nat → Plan) (t p : Nat) : Bool :=
  if t=uniformTag ∨ reds t=2 then true else
    let u:=f t
    let v:=u.k*p
    acceptsKey 0 u.k && decide (lightValue v≤u.l) && decide (mediumValue v≤u.m) &&
      decide (partWord v 0+6*u.l+2*u.m<allValue v)
def unit333 : Nat := 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem unitValid : valid 0 unit333=true := by decide +kernel
def special (t p : Nat) : Bool :=
  if t=uniformTag then
    let v:=unit333*p
    let x:=charge p
    decide (allValue v=24) &&
    decide (3*partWord v 0+x≤12) && decide (3*lightValue v+x≤18) &&
    decide (x=12 → 3*mediumValue v+x≤24)
  else true
def combined (s u : Nat → Plan) (t p : Nat) :=
  (use4 s t p && use5 u t p) && special t p
end K3.OldTwelve.Rich
