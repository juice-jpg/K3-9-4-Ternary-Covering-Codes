import ElevenEnd
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
open K3.OldEleven
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8000
def period (d : Nat) := 2^(14*d)
def tooth (k d : Nat) := (k >>> (14*d)) % radix
def price (k a b c : Nat) := tooth k (342-code a b c 0)
def rad (q j : Nat) := if j<q then 3 else 2
def valid (q k : Nat) :=
  decide (k * 729 < period 343) &&
  ((List.range 343).all fun e => decide (k % period e * 729 < period e) &&
    decide (tooth k e ≤ 22)) &&
  ((List.range 7).all fun a => (List.range 7).all fun b => (List.range 7).all fun c =>
    decide (price k a b c = 0 ∨ (rad q 0<a ∧ rad q 1<b ∧ rad q 2<c)))

def mask (q : Nat) : Nat :=
  if q=0 then 0x3c00f003c00f0000000000000f003c00f003c0000000000003c00f003c00f0000000000000f003c00f003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000f003c00f003c0000000000003c00f003c00f0000000000000f003c00f003c0000000000003c00f003c00f000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00f003c00f0000000000000f003c00f003c0000000000003c00f003c00f0000000000000f003c00f003c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000f003c00f003c0000000000003c00f003c00f0000000000000f003c00f003c0000000000003c00f003c00f else
  if q=1 then 0xf003c00f00000000000000003c00f003c0000000000000000f003c00f00000000000000003c00f003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00f003c0000000000000000f003c00f00000000000000003c00f003c0000000000000000f003c00f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f003c00f00000000000000003c00f003c0000000000000000f003c00f00000000000000003c00f003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00f003c0000000000000000f003c00f00000000000000003c00f003c0000000000000000f003c00f else
  if q=2 then 0x3c00f003c0000000000000000f003c00f00000000000000003c00f003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f003c00f00000000000000003c00f003c0000000000000000f003c00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00f003c0000000000000000f003c00f00000000000000003c00f003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f003c00f00000000000000003c00f003c0000000000000000f003c00f else
  0xf003c00f00000000000000003c00f003c0000000000000000f003c00f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00f003c0000000000000000f003c00f00000000000000003c00f003c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f003c00f00000000000000003c00f003c0000000000000000f003c00f

theorem validMask (q : Nat) (hq : q≤3) : valid q (mask q) = true := by
  have h : ∀ n : Fin 4, valid n.val (mask n.val)=true := by decide +kernel
  exact h ⟨q,by omega⟩

theorem tooth_and (x y e : Nat) : tooth (x &&& y) e ≤ tooth y e := by
  unfold tooth
  rw [Nat.shiftRight_and_distrib]
  change ((_ &&& _) % 2^14) ≤ _
  rw [Nat.and_mod_two_pow]
  exact Nat.and_le_right

theorem subvalid {q k m : Nat} (s : k &&& m = k) (ok : valid q m=true) :
    valid q k=true := by
  rw [←s]
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  refine ⟨⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 729 Nat.and_le_right) ok.1.1,?_⟩,?_⟩
  · intro e he
    obtain ⟨u,v⟩ := ok.1.2 e he
    refine ⟨?_, Nat.le_trans (tooth_and _ _ _) v⟩
    unfold period at u ⊢
    rw [Nat.and_mod_two_pow]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 729 Nat.and_le_right) u
  · intro a ha b hb c hc
    rcases ok.2 a ha b hb c hc with h|h
    · exact .inl (Nat.eq_zero_of_le_zero (Nat.le_trans (tooth_and _ _ _) (Nat.le_of_eq h)))
    · exact .inr h

theorem toothBound {q k : Nat} (ok : valid q k=true) (e : Nat) :
    k % period e * 729 < period e ∧ tooth k e ≤ 22 ∧ (343 ≤ e → tooth k e = 0) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  by_cases lt : e<343
  · have h := ok.1.2 e (List.mem_range.mpr lt)
    exact ⟨h.1,h.2,fun bad => False.elim (by omega)⟩
  · have a : k*729 < period e :=
      Nat.lt_of_lt_of_le ok.1.1 (Nat.pow_le_pow_right (show 2>0 by decide) (Nat.mul_le_mul_left 14 (Nat.le_of_not_gt lt)))
    have b : k < period e := by omega
    rw [Nat.mod_eq_of_lt b,tooth,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt (show k < 2^(14*e) from b)]
    exact ⟨a,by decide,fun _ => by decide⟩

theorem maskRange {q k i j l : Nat} (ok : valid q k=true)
    (a : i≤6) (b : j≤6) (c : l≤6) :
    price k i j l = 0 ∨ (rad q 0<i ∧ rad q 1<j ∧ rad q 2<l) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  exact ok.2 i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) l (List.mem_range.mpr (by omega))

theorem part (d e : Nat) :
    period (d+e) = period d * period e := by
  simp only [period,Nat.mul_add,Nat.pow_add]
end K3.OldTwelve

namespace K3.OldTwelve
open K3.OldEleven
theorem one {q k : Nat} (ok : valid q k=true) (i j l t z : Nat)
    (a : i≤6) (b : j≤6) (c : l≤6) :
    let y := k * monom (code i j l t)
    y % scale z *729 < scale z ∧
    partWord y z = if t=z then price k i j l else 0 := by
  let e := code i j l t
  let d := 342+343*z
  dsimp only [partWord]
  have ex : monom (code i j l t) = period e := by
    simp only [monom,Nat.shiftLeft_eq,Nat.one_mul,period,e]
  rw [ex,Nat.shiftRight_eq_div_pow]
  change k * period e % period d * 729 < period d ∧
    k * period e / period d % radix = _
  by_cases ge : e ≤ d
  · have eq : period d = period (d-e) * period e := by
      rw [←K3.OldTwelve.part,Nat.sub_add_cancel ge]
    rw [eq,Nat.mul_mod_mul_right,Nat.mul_div_mul_right _ _
        (show 0<period e from Nat.pow_pos (by decide))]
    have u := toothBound ok (d-e)
    constructor
    · rw [Nat.mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right u.1 (Nat.pow_pos (by decide))
    · change k / 2^(14*(d-e)) % radix = _
      rw [←Nat.shiftRight_eq_div_pow]
      change tooth k (d-e)=_
      by_cases h : t=z
      · rw [if_pos h,price,show d-e=342-code i j l 0 by
           dsimp only [d,e,code];omega]
      · rw [if_neg h]; apply u.2.2;dsimp only [d,e,code] at *;omega
  · have eq : period e = period (e-d) * period d := by
      rw [←K3.OldTwelve.part,Nat.sub_add_cancel (Nat.le_of_not_ge ge)]
    rw [eq,←Nat.mul_assoc,Nat.mul_mod_left,Nat.mul_div_cancel _
          (show 0<period d from Nat.pow_pos (by decide))]
    have h : t≠z := by dsimp only [e,d,code] at ge;omega
    have u : radix ∣ period (e-d) :=
      Nat.pow_dvd_pow 2 (show 14≤14*(e-d) by omega)
    rw [if_neg h,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd u k),Nat.zero_mul]
    exact ⟨Nat.pow_pos (by decide),rfl⟩
end K3.OldTwelve
namespace K3.OldTwelve
open K3.OldEleven
variable {q k : Nat}

def fee (k a b c t : Nat) := price k (dist 6 a t) (dist 6 b t) (dist 6 c t)
def due (k a b c : Nat) := total (List.range 729) (fee k a b c)
def benefit (k a b c y r : Nat) :=
  total (List.range 729) fun t => if dist 6 y t ≤ r then fee k a b c t else 0
def contrib (k a b c d t z : Nat) :=
  if dist 6 d t=z then fee k a b c t else 0

theorem atDegree (ok : valid q k=true) (a b c d z : Nat)  :
    partWord (k * entries 6 a b c d) z =
        total (List.range 729) (fun t => contrib k a b c d t z) := by
  let f := fun t => k * monom (code (dist 6 a t) (dist 6 b t) (dist 6 c t) (dist 6 d t))
  have cleaned (t : Nat) : f t % scale z *729 < scale z ∧
       (f t / scale z) % radix = contrib k a b c d t z := by
    have g := one ok _ _ _ (dist 6 d t) z (bound 6 a t) (bound 6 b t) (bound 6 c t)
    simpa only [partWord,Nat.shiftRight_eq_div_pow,scale,contrib,f,fee] using g
  have sz : (List.range 729).length ≤ 729 := by simp
  have no := noBleed (List.range 729) f (scale z) (Nat.pow_pos (by decide)) sz
    (fun t _ => (cleaned t).1)
  have start : k * entries 6 a b c d = total (List.range 729) f := (total_lmul _ _ _).symm
  have change : total (List.range 729) (fun t => f t / scale z % radix) =
      total (List.range 729) (fun t => contrib k a b c d t z) :=
    total_eq _ _ _ fun t _ => (cleaned t).2
  have lim : total (List.range 729) (fun t => contrib k a b c d t z) < radix := by
    have x : total (List.range 729) (fun t => contrib k a b c d t z) ≤ total (List.range 729) (fun _ => 22) := by
      apply total_le
      intro t _
      dsimp only [contrib,fee]
      split
      · exact (toothBound ok _).2.1
      · decide
    rw [total_const,List.length_range] at x
    unfold radix;omega
  rw [start,partWord,Nat.shiftRight_eq_div_pow]
  change total (List.range 729) f / scale z % radix = _
  rw [no,modTotal,change,Nat.mod_eq_of_lt lim]
#print axioms atDegree
end K3.OldTwelve


namespace K3.OldTwelve
open K3.OldEleven
theorem valueCost {q k : Nat} (ok : valid q k=true) (a b c d : Nat) :
    allValue (k * entries 6 a b c d) = due k a b c ∧
    mediumValue (k * entries 6 a b c d) = benefit k a b c d 2 ∧
    lightValue (k * entries 6 a b c d) = benefit k a b c d 1 := by
  simp only [allValue,mediumValue,lightValue,atDegree ok a b c d 0,
    atDegree ok a b c d 1,atDegree ok a b c d 2,atDegree ok a b c d 3,
    atDegree ok a b c d 4,atDegree ok a b c d 5,atDegree ok a b c d 6,
    ←total_add,due,benefit]
  refine ⟨total_eq _ _ _ ?_,total_eq _ _ _ ?_, total_eq _ _ _ ?_⟩
  all_goals
    intro t _
    have x := bound 6 d t
    have e : dist 6 d t=0 ∨ dist 6 d t=1 ∨ dist 6 d t=2 ∨ dist 6 d t=3 ∨
        dist 6 d t=4 ∨ dist 6 d t=5 ∨ dist 6 d t=6 := by omega
    rcases e with v|v|v|v|v|v|v <;> simp [contrib,v]
#print axioms valueCost
end K3.OldTwelve


namespace K3.OldTwelve
open K3.OldEleven

def extras : List Nat := [0x4400f004000a0000000000000d002400800340000000000003400600140040000000000000c0030003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0024008003400000000000018001000800a0000000000000a000c00100200000000000001c0060010008000000000000000000000000000000000000000000000000000000000000000000000000000000000000003400600140040000000000000a000c00100200000000000002c0010000000000000000000060020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c003000300000000000000001c006001000800000000000006002000000000000000000002000a0008000,
  0x4400d003400c0000000000000f002400600300000000000004000800140030000000000000a0034004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d001800a001c00000000000024001000c00600000000000008000800100100000000000003400a0020008000000000000000000000000000000000000000000000000000000000000000000000000000000000000003400a002c00600000000000006000c0010020000000000000140010000000000000000000040020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c001c006002000000000000030006002000a0000000000000300100000008000000000000000080000000,
  0x4400d003400c0000000000000d001800a001c0000000000003400a002c0060000000000000c001c006002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0024006003000000000000024001000c00600000000000006000c001002000000000000030006002000a000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000800140030000000000000800080010010000000000000140010000000000000000000030010000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000a003400400000000000000003400a00200080000000000000400200000000000000000000000080000000]
theorem extras_ok : extras.all (valid 0)=true := by decide +kernel
def acceptsKey (q k : Nat) := ((k &&& mask q) == k) || ((q == 0) && extras.contains k)

theorem accepted {q k : Nat} (r : q≤3) (h : acceptsKey q k=true) :
    valid q k=true := by
  simp only [acceptsKey,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,List.contains_iff] at h
  rcases h with h|⟨e,h⟩
  · exact subvalid h (validMask q r)
  · subst q; exact List.all_eq_true.mp extras_ok k h

def mark (a b c : Nat) :=
  if a=b then (if b=c then 1 else 7)
  else if a=c then 49 else if b=c then 343 else 2401

def tag : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | n+1,a,b,c => mark (a/3^n) (b/3^n) (c/3^n) + tag n (a%3^n) (b%3^n) (c%3^n)
abbrev Entry := Nat × Nat
def atom (a b c d : Nat) : Entry := (mark a b c, factor a b c d)
def opts : List Entry := [
  atom 0 0 0 0,
  atom 0 0 0 1,
  atom 0 1 1 0,
  atom 0 1 1 1,
  atom 0 1 1 2,
  atom 0 0 1 0,
  atom 0 0 1 1,
  atom 0 0 1 2,
  atom 0 1 0 0,
  atom 0 1 0 1,
  atom 0 1 0 2,
  atom 0 1 2 0,
  atom 0 1 2 1,
  atom 0 1 2 2]
def val (xs : List Entry) := prod (xs.map Prod.snd)
def key (xs : List Entry) := (xs.map Prod.fst).sum
theorem generate (n a b c d : Nat) (ha : a<3^n) (hb : b<3^n) (hc : c<3^n) (hd : d<3^n) :
    ∃ ys, ys.length=n ∧ ys ⊆ opts ∧ val ys=entries n a b c d ∧ key ys=tag n a b c := by
  induction n generalizing a b c d with
  | zero => exact ⟨[],rfl,List.nil_subset _,rfl,rfl⟩
  | succ n ih =>
    let e := 3^n
    have pos : 0<e := Nat.pow_pos (by decide)
    obtain ⟨ys,len,less,prodEq,sumEq⟩ := ih _ _ _ _ (Nat.mod_lt a pos) (Nat.mod_lt b pos)
      (Nat.mod_lt c pos) (Nat.mod_lt d pos)
    have small (z : Nat) (h : z<3^(n+1)) : z/e<3 := by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul h
    let x := atom (a/e) (b/e) (c/e) (d/e)
    have m : x ∈ opts := by
      have rule : ∀ a b c d : Fin 3, atom a.val b.val c.val d.val ∈ opts := by decide +kernel
      exact rule ⟨_,small _ ha⟩ ⟨_,small _ hb⟩ ⟨_,small _ hc⟩ ⟨_,small _ hd⟩
    refine ⟨x::ys,by simp [len],List.cons_subset.mpr ⟨m,less⟩,?_,?_⟩
    · change factor _ _ _ _ * val ys = _
      rw [prodEq,roll]
    · change mark _ _ _ + key ys = _
      rw [sumEq,tag]

structure Plan where
  k : Nat
  l : Nat
  m : Nat

def lights (q : Nat) := if q=0 then 0 else if q=1 then 2 else if q=2 then 3 else 5
def certify (q : Nat) (u : Plan) (p : Nat) : Bool :=
  let v := u.k * p
  acceptsKey q u.k &&
  decide (lightValue v ≤ u.l) && decide (mediumValue v ≤ u.m) &&
    decide (u.l ≤ u.m) && decide (lights q*u.l + (9-lights q)*u.m < allValue v)
def go (q : Nat) (f : Nat → Plan) : Nat → List Entry → Nat → Nat → Bool
  | 0, _, p, t => certify q (f t) p
  | n+1, xs, p, t =>
    (List.range xs.length).all fun j =>
      let u := xs.getD j (0,0)
      go q f n (xs.drop j) (p * u.2) (t + u.1)
private theorem slide (as bs : List Entry) (z : Entry) :
    val (as++z::bs) = z.2*val (as++bs) ∧ key (as++z::bs)=z.1+key (as++bs) := by
  constructor
  · simp only [val,List.map_append,List.map_cons,shift]
  · induction as with
    | nil => rfl
    | cons a as ih =>
      change a.1+key (as++z::bs) = z.1+(a.1+key (as++bs))
      omega
theorem fromAll (q : Nat) (f : Nat → Plan) (n p t : Nat) (xs ys : List Entry)
    (passed : go q f n xs p t=true) (len : ys.length=n) (sub : ys ⊆ xs) :
    certify q (f (t+key ys)) (p*val ys)=true := by
  induction n generalizing p t xs ys with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero len]
    change certify q (f (t+0)) (p*1)=true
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

theorem peel {n q p t : Nat} {f : Nat → Plan} {x : Entry} {xs : List Entry}
    (here : go q f n (x::xs) (p*x.2) (t+x.1) = true)
    (tail : go q f (n+1) xs p t =true) :
    go q f (n+1) (x::xs) p t =true := by
  rw [go] at tail ⊢
  apply List.all_eq_true.mpr
  intro i hi
  cases i with
  | zero => simpa only [List.drop_zero,List.getD_cons_zero] using here
  | succ j =>
    have m := List.mem_range.mpr (show j<xs.length by simpa using List.mem_range.mp hi)
    simpa only [List.drop_succ_cons,List.getD_cons_succ] using List.all_eq_true.mp tail j m
#print axioms fromAll
end K3.OldTwelve
