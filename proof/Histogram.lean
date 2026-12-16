import NineMass
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Ten
open Nine
structure Bundle where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

def tally (bs : Mixed) : Bundle := ⟨num 1 bs,num 2 bs,num 3 bs,num 4 bs⟩
def mark (n z r : Nat) (bs : Mixed) :=
  total bs (fun h => if h.1/3^n=z ∧ h.2=r then 1 else 0)
def bundle (n z : Nat) (bs : Mixed) : Bundle :=
  ⟨mark n z 1 bs,mark n z 2 bs,mark n z 3 bs,mark n z 4 bs⟩
def descend (p x : Bundle) : Bundle :=
  ⟨x.a+p.b-x.b, x.b+p.c-x.c, x.c+p.d-x.d, x.d⟩
def amount (n : Nat) (p : Bundle) :=
  capVol n 1*p.a + capVol n 2*p.b + capVol n 3*p.c + capVol n 4*p.d

theorem amount_mass (n : Nat) (bs : Mixed) (bound : Caps 0 4 bs) :
    amount n (tally bs) = mass n bs := by
  have zero (t : Nat) : capVol t 0=0 := by induction t <;> simp_all [capVol]
  induction bs with
  | nil => simp [amount,tally,num,mass]
  | cons x xs ih =>
    have v := ih (tailCaps bound)
    have g := bound x (by simp)
    rw [mass_cons,← v]
    rcases (show x.2=0 ∨ x.2=1 ∨ x.2=2 ∨ x.2=3 ∨ x.2=4 by omega)
      with h|h|h|h|h <;> simp [tally,amount,num_cons,h,Nat.mul_add,zero] <;> omega

theorem drops (n z r : Nat) (bs : Mixed) (hr : 0<r) :
    num r (trim n z bs) + mark n z (r+1) bs = mark n z r bs + num (r+1) bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    unfold mark trim at *
    simp only [num_cons,List.map_cons,total_cons]
    by_cases hit : x.1 / 3^n=z
    · simp [hit];omega
    · simp [hit,show x.2-1=r ↔ x.2=r+1 by omega]
      omega

theorem descend_tally (n z : Nat) (bs : Mixed) (bound : Caps 0 4 bs) :
    descend (tally bs) (bundle n z bs) = tally (trim n z bs) := by
  have v1 := drops n z 1 bs (by decide)
  have v2 := drops n z 2 bs (by decide)
  have v3 := drops n z 3 bs (by decide)
  have v4 := drops n z 4 bs (by decide)
  have u : num 5 bs=0 := by
    unfold num
    rw [total_eq bs _ (fun _ => 0) (by
      intro x h;have g := bound x h; rw [if_neg (show x.2≠5 by omega)]),total_const,Nat.mul_zero]
  have w : mark n z 5 bs=0 := by
    unfold mark
    rw [total_eq bs _ (fun _ => 0) (by
      intro x h;have g := bound x h; rw [if_neg (show ¬(x.1/3^n=z ∧ x.2=5) by omega)]),total_const,Nat.mul_zero]
  simp only [Nat.reduceAdd] at v1 v2 v3 v4
  dsimp only [tally,descend,bundle]
  congr 1 <;> omega

theorem split_mark {n : Nat} {bs : Mixed} (prop : Proper (n+1) bs) (k : Nat) :
    mark n 0 k bs + mark n 1 k bs + mark n 2 k bs = num k bs := by
  unfold mark num
  rw [←total_add,←total_add]
  apply total_eq
  intro x h
  have g := prop x h
  rw [Nat.pow_succ] at g
  have e : x.1/3^n < 3 := Nat.div_lt_of_lt_mul g
  have cases3 : ∀ u : Nat, u<3 → u=0 ∨ u=1 ∨ u=2 := by omega
  rcases cases3 _ e
    with v|v|v <;> simp [v]


def distribute (n : Nat) (good : Nat → Nat → Nat → Bool) : Bool :=
  (List.range (n+1)).all fun x =>
    (List.range (n-x+1)).all fun y => good x y (n-x-y)
def inspect (p : Bundle) (good : Bundle → Bundle → Bundle → Bool) : Bool :=
  distribute p.d fun d e f =>
  distribute p.c fun x y z =>
  distribute p.b fun r s t =>
  distribute p.a fun u v w =>
    good ⟨u,r,x,d⟩ ⟨v,s,y,e⟩ ⟨w,t,z,f⟩
theorem assign {n x y z : Nat} {good : Nat → Nat → Nat → Bool}
    (check : distribute n good = true) (sum : x+y+z=n) : good x y z=true := by
  have h := List.all_eq_true.mp check x (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp h y (List.mem_range.mpr (by omega))
  rwa [show n-x-y=z by omega] at g
theorem inspect_sound {n : Nat} {bs : Mixed} (prop : Proper (n+1) bs)
    {good : Bundle → Bundle → Bundle → Bool} (check : inspect (tally bs) good = true) :
    good (bundle n 0 bs) (bundle n 1 bs) (bundle n 2 bs) = true := by
  have a := assign check (split_mark prop 4)
  have b := assign a (split_mark prop 3)
  have c := assign b (split_mark prop 2)
  exact assign c (split_mark prop 1)

def Anomaly (n : Nat) (bad : List Bundle) : Prop :=
  ∀ bs, Caps 0 4 bs → Proper n bs → mixedCover n bs → tally bs ∉ bad
def impossible (n : Nat) (bad : List Bundle) (p : Bundle) : Bool :=
  decide (amount n p < 3^n) || decide (p ∈ bad)
def verified (n : Nat) (bad : List Bundle) (p : Bundle) : Bool :=
  inspect p (fun x y z => impossible n bad (descend p x) ||
    impossible n bad (descend p y) || impossible n bad (descend p z))
theorem escalate {n : Nat} {bad more : List Bundle} (prior : Anomaly n bad)
    (proof : more.all (verified n bad) = true) : Anomaly (n+1) more := by
  intro bs g p c h
  have x := inspect_sound p (show inspect (tally bs) _=true from List.all_eq_true.mp proof _ h)
  have ok (z : Nat) (hz : z<3) : impossible n bad (descend (tally bs) (bundle n z bs))=false := by
    have a := proper_trim n z bs
    have b := cover_trim c z hz
    have u := caps_trim g n z
    have v := prior _ u a b
    have lim := volume_bound n _ a b
    rw [descend_tally n z bs g]
    simp [impossible,amount_mass _ _ u,v,Nat.not_lt_of_ge lim]
  simp only [ok 0 (by decide),ok 1 (by decide),ok 2 (by decide)] at x
  contradiction
theorem impossible_empty (n : Nat) : Anomaly n [] := by simp [Anomaly]
#print axioms escalate
end K3.Ten
