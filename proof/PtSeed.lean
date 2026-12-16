import Weighted
import Numerals
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Double
abbrev T := Fin 3
def pay (c d : T) : Nat := if c=d then 0 else 1
def step (d : T) (f : Nat → Nat → Nat → Nat) (a b r : Nat) : Nat :=
  f (a+1) b (r-pay d 0) +
  f a (b+1) (r-pay d 1) + f a b (r-pay d 2)
def cost : List T → Nat → Nat → Nat → Nat
  | [] => fun a b r => if a=3 ∧ b=3 ∧ 0<r then 1 else 0
  | d::p => step d (cost p)
def live (p : List T) := total p (fun d => if d=2 then 0 else 1)
def canon (x y z : Nat) : List T :=
  List.replicate x 0 ++ (List.replicate y 1 ++ List.replicate z 2)
theorem commute (x y : T) (f : Nat → Nat → Nat → Nat) :
    step x (step y f) = step y (step x f) := by
  funext a b r
  have tr (u v w d e g a b c : Nat) :
      (u+v+w)+(d+e+g)+(a+b+c)=(u+d+a)+(v+e+b)+(w+g+c) := by omega
  have turn (i j : T) : r-pay y j-pay x i = r-pay x i-pay y j := by
    rw [Nat.sub_sub,Nat.sub_sub,Nat.add_comm (pay y j)]
  unfold step
  simp only [turn]
  exact tr _ _ _ _ _ _ _ _ _

theorem perm {p q : List T} (e : p.Perm q) : cost p = cost q := by
  induction e with
  | nil => rfl
  | cons d _ ih => rw [cost,cost,ih]
  | swap x y p => exact commute y x (cost p)
  | trans _ _ h k => exact h.trans k

set_option synthInstance.maxSize 4000
end K3.Double
