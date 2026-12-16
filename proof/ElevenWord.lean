import Ordered
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldEleven
set_option maxHeartbeats 24000000
def weight (a b c : Nat) : Nat :=
  let lo:=min a (min b c)
  let hi:=max a (max b c)
  let m:=a+b+c-lo-hi
  if lo<4 then 0 else if hi=4 then 12 else if hi=5 then
     (if lo=5 then 2 else if m=4 then 10 else 6)
  else if lo=4 then (if m=4 then 4 else 1) else 0
def low (w : Nat) : Nat :=
  if w=1290 then 62 else if w=1267 then 72 else
  if w<1300 ∨ w=1320 ∨ w=1395 then 67 else if w=1465 then 69 else 82
def maxMid (q w : Nat) : Nat :=
  (w-1-(1+q)*low w)/(10-2*q)

def radix := 16384
def monom (e : Nat) : Nat := 1 <<< (14*e)
def code (a b c d : Nat) := a + 7*b + 49*c + 343*d
def miss (i r : Nat) := if i=r then 0 else 1
def part (a b c d i : Nat) : Nat :=
  monom (code (miss a i) (miss b i) (miss c i) (miss d i))
def factor (a b c d : Nat) :=
  part a b c d 0 + part a b c d 1 + part a b c d 2
def kernel : Nat := 0xc002800400000000000000002800600040000000000000000400040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002800600040000000000000000600080000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400040010000000000000000040000000000000000000000010000000
def partWord (v d : Nat) := (v >>> (14*(342+343*d))) % radix
def lightValue (v : Nat) := partWord v 0 + partWord v 1
def mediumValue (v : Nat) := lightValue v + partWord v 2
def allValue (v : Nat) :=
  mediumValue v + partWord v 3 + partWord v 4 + partWord v 5 + partWord v 6
def accept (q p : Nat) : Bool :=
  let v := kernel * p
  let w := allValue v
  let l := low w
  let m := maxMid q w
  decide (lightValue v ≤ l) && decide (mediumValue v ≤ m) &&
    decide (l≤m) && decide ((1+q)*l + (10-2*q)*m < w)
def pool (q : Nat) : List Nat :=
  let main := [factor 0 0 0 0, factor 0 0 0 1]
  let pair := [factor 0 1 1 0, factor 0 1 1 1, factor 0 1 1 2]
  let rest := [factor 0 0 1 0, factor 0 0 1 1, factor 0 0 1 2,
               factor 0 1 0 0, factor 0 1 0 1, factor 0 1 0 2,
               factor 0 1 2 0, factor 0 1 2 1, factor 0 1 2 2]
  if q=1 then main else if q=2 then main++pair else main++pair++rest
def go (q : Nat) : Nat → List Nat → Nat → Bool
  | 0, _, p => accept q p
  | n+1, xs, p =>
    (List.range xs.length).all fun j => go q n (xs.drop j) (p * xs.getD j 0)


def prod : List Nat → Nat
  | [] => 1
  | x::xs => x * prod xs

theorem shift (as bs : List Nat) (z : Nat) :
    prod (as++z::bs) = z*prod (as++bs) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,prod,ih]
    ac_rfl

theorem done (q n p : Nat) (xs ys : List Nat) (passed : go q n xs p=true)
    (len : ys.length=n) (sub : ys ⊆ xs) : accept q (p*prod ys)=true := by
  induction n generalizing p xs ys with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero len,prod,Nat.mul_one]
    exact passed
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
        rw [shift,←Nat.mul_assoc]
        apply ih (p*a) (a::xs) _ z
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

def allowed (q a b c : Nat) := (q=1 → a=b) ∧ (q≤2 → b=c)
theorem membership (q a b c d : Nat) (hq : 1 ≤ q) (qu : q ≤ 3)
    (ha : a<3) (hb : b<3) (hc : c<3) (hd : d<3) (ok : allowed q a b c) :
    factor a b c d ∈ pool q := by
  have finite : ∀ q : Fin 4, ∀ a b c d : Fin 3, 1≤q.val →
      (q.val=1 → a.val=b.val) → (q.val≤2 → b.val=c.val) →
      factor a.val b.val c.val d.val ∈ pool q.val := by decide +kernel
  exact finite ⟨q,by omega⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ hq ok.1 ok.2

def entries (n a b c d : Nat) :=
  total (List.range (3^n)) fun t =>
    monom (code (dist n a t) (dist n b t) (dist n c t) (dist n d t))

theorem mono_add (r s : Nat) : monom (r+s)=monom r * monom s := by
  simp only [monom,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_add,Nat.pow_add]

theorem digitstep (n a j t : Nat) (ht : t<3^n) :
    dist (n+1) a (j*3^n+t) = miss (a/3^n) j + dist n (a%3^n) t := by
  rw [dist, Nat.add_comm (j*3^n) t, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt ht, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  exact Nat.add_comm _ _
theorem roll (n a b c d : Nat) :
    entries (n+1) a b c d =
    factor (a/3^n) (b/3^n) (c/3^n) (d/3^n) *
    entries n (a%3^n) (b%3^n) (c%3^n) (d%3^n) := by
  let f := fun t => monom (code (dist (n+1) a t) (dist (n+1) b t)
      (dist (n+1) c t) (dist (n+1) d t))
  let r := fun j : Nat => (List.range (3^n)).map (fun t => j*3^n+t)
  have block (j : Nat) : total (r j) f =
      part (a/3^n) (b/3^n) (c/3^n) (d/3^n) j *
      entries n (a%3^n) (b%3^n) (c%3^n) (d%3^n) := by
    rw [show total (r j) f = total (List.range (3^n)) (fun t => f (j*3^n+t)) by
          simp only [total,r,List.map_map,Function.comp_def], entries,←total_lmul]
    apply total_eq
    intro t mt
    have ht := List.mem_range.mp mt
    dsimp only [f,part]
    rw [digitstep _ _ _ _ ht,digitstep _ _ _ _ ht,digitstep _ _ _ _ ht,
        digitstep _ _ _ _ ht,←mono_add]
    congr 1
    unfold code
    omega
  have div : List.range (3^(n+1)) = r 0 ++ r 1 ++ r 2 := by
    rw [Nat.pow_succ,show 3^n*3=3^n+3^n+3^n by omega,List.range_add,List.range_add]
    simp [r,Nat.two_mul]
  change total (List.range (3^(n+1))) f = _
  rw [div,total_append,total_append,block 0,block 1,block 2,factor,Nat.add_mul,Nat.add_mul]

theorem produce (q : Nat) (hq : 1≤q) (qu : q≤3) (n a b c d : Nat) (ha : a<3^n)
    (hb : b<3^n) (hc : c<3^n) (hd : d<3^n) (ok : allowed q a b c) :
    ∃ ys, ys.length=n ∧ ys ⊆ pool q ∧ prod ys=entries n a b c d := by
  induction n generalizing a b c d with
  | zero => exact ⟨[],rfl,List.nil_subset _,rfl⟩
  | succ n ih =>
    let e := 3^n
    have pos : 0<e := Nat.pow_pos (by decide)
    have sub (f : Nat → Nat) : allowed q (f a) (f b) (f c) :=
      ⟨fun p => congrArg f (ok.1 p),fun p => congrArg f (ok.2 p)⟩
    obtain ⟨ys,len,less,prodEq⟩ := ih _ _ _ _ (Nat.mod_lt a pos) (Nat.mod_lt b pos)
      (Nat.mod_lt c pos) (Nat.mod_lt d pos) (sub fun t => t%e)
    have small (z : Nat) (h : z<3^(n+1)) : z/e<3 := by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul h
    let x := factor (a/e) (b/e) (c/e) (d/e)
    have m : x ∈ pool q := membership _ _ _ _ _ hq qu (small _ ha) (small _ hb)
      (small _ hc) (small _ hd) (sub fun t => t/e)
    exact ⟨x::ys,by simp [len],List.cons_subset.mpr ⟨m,less⟩,by rw [prod,prodEq,roll]⟩
#print axioms produce
end K3.OldEleven

namespace K3.OldEleven
set_option maxHeartbeats 18000000

def scale (j : Nat) := 2^(14*(342 + 343*j))
def tested (i j k t z : Nat) :=
  let x := kernel * monom (code i j k t)
  decide (x % scale z * 729 < scale z) &&
    decide (partWord x z = if t=z then weight i j k else 0)
def each (t : Nat) :=
 (List.range 7).all fun i =>
 (List.range 7).all fun j =>
 (List.range 7).all fun k =>
 (List.range 7).all fun z => tested i j k t z
theorem clean : (List.range 7).all each = true := by decide +kernel
#print axioms clean
end K3.OldEleven
