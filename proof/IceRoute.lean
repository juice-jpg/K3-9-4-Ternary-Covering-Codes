import IceMap
import IceBill
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
/-- These routines only unpack witnesses; the decoded Nat is checked from scratch. -/
def spread (b n q input:Nat):Nat:=
  let select := stamp n q (Nat.sub (Nat.shiftLeft 1 (Nat.mul b n)) 1)
  Nat.land (Nat.lor input (Nat.shiftLeft input (Nat.mul (Nat.sub 24 b) n))) select
def unlock (b packed:Nat):Nat:= spread b 1 2187 (spread b 2 1094 (spread b 4 547 (spread b 8 274 (spread b 16 137 (spread b 32 69 (spread b 64 35 (spread b 128 18 (spread b 256 9 (spread b 512 5 (spread b 1024 3 (spread b 2048 2 (packed))))))))))))

abbrev Ledger := Nat → Nat
inductive Coupon where
  | direct (bits raw m l:Nat)
  | next (j:Nat)
def valid (db next:Ledger)(i:Nat): Coupon→Bool
 | .direct bits raw m l => direct (liftTag (db i)) (unlock bits raw) m l
 | .next j => decide (j<2893 ∧ next j=db i)
def proofList (db next:Ledger): Nat → List Coupon→Bool
 | _,[]=>true
 | i,c::cs=>valid db next i c && proofList db next (i+1) cs

def Spotlight (db next:Ledger)(i:Nat):Prop:=
    ∀{A:Family},Best A (liftTag (db i)) → ∃j,j<2893 ∧ Best A (liftTag (next j))
def Band (db next:Ledger)(i j:Nat):Prop:= ∀u,i≤u→u<j→Spotlight db next u

variable {db next:Ledger}
theorem advance {t:Coupon}(test:valid db next i t=true): Spotlight db next i:=by
  intro A o
  cases t with
  | direct b r m l=>exact False.elim (reject test o)
  | next j=>
    simp only [valid,decide_eq_true_eq] at test
    exact ⟨j,test.1,by rw [test.2];exact o⟩

theorem sector (i:Nat) (xs:List Coupon) (t:proofList db next i xs=true):
    Band db next i (i+xs.length):=by
  induction xs generalizing i with
  | nil=>intro x a h;rw [List.length_nil] at h;omega
  | cons c xs ih=>
    rw [proofList,Bool.and_eq_true] at t
    intro x a h;rw [List.length_cons] at h
    by_cases p:i=x
    · rw [←p];exact advance t.1
    exact ih _ t.2 x (by omega) (by omega)

theorem link (a:Band db next i j) (b:Band db next j k): Band db next i k:=by
  intro t g h
  by_cases s:t<j
  · exact a t g s
  exact b t (by omega) h

theorem forward {A:Family} (f:Reach db)(b:Band db next 0 14176) (h:A.ok x M L):
    ∃j,j<2893 ∧ Best A (liftTag (next j)):=by
  obtain ⟨i,hi,B⟩:=locateChief f h
  exact b i (Nat.zero_le i) hi B
#print axioms forward
#print axioms sector

end K3.IceCap
