import PtGroup00
import PtGroup01
import PtGroup02
import PtGroup03
import PtGroup04
import PtGroup05
import PtGroup06
import PtGroup07
import PtGroup08
import PtGroup09
import PtGroup10
import PtGroup11
import PtGroup12
import PtGroup13
import PtGroup14
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
namespace K3.Double
theorem table (i j : Fin 9) (lim : i.val+j.val≤8) :
      cost (canon i.val j.val (8-(i.val+j.val))) 0 0 4 ≤ 11*(i.val+j.val) := by
  have choices : ∀ x y : Fin 9, x.val+y.val≤8 →
    (x.val=0 ∧ y.val=0) ∨
    (x.val=0 ∧ y.val=1) ∨
    (x.val=0 ∧ y.val=2) ∨
    (x.val=0 ∧ y.val=3) ∨
    (x.val=0 ∧ y.val=4) ∨
    (x.val=0 ∧ y.val=5) ∨
    (x.val=0 ∧ y.val=6) ∨
    (x.val=0 ∧ y.val=7) ∨
    (x.val=0 ∧ y.val=8) ∨
    (x.val=1 ∧ y.val=0) ∨
    (x.val=1 ∧ y.val=1) ∨
    (x.val=1 ∧ y.val=2) ∨
    (x.val=1 ∧ y.val=3) ∨
    (x.val=1 ∧ y.val=4) ∨
    (x.val=1 ∧ y.val=5) ∨
    (x.val=1 ∧ y.val=6) ∨
    (x.val=1 ∧ y.val=7) ∨
    (x.val=2 ∧ y.val=0) ∨
    (x.val=2 ∧ y.val=1) ∨
    (x.val=2 ∧ y.val=2) ∨
    (x.val=2 ∧ y.val=3) ∨
    (x.val=2 ∧ y.val=4) ∨
    (x.val=2 ∧ y.val=5) ∨
    (x.val=2 ∧ y.val=6) ∨
    (x.val=3 ∧ y.val=0) ∨
    (x.val=3 ∧ y.val=1) ∨
    (x.val=3 ∧ y.val=2) ∨
    (x.val=3 ∧ y.val=3) ∨
    (x.val=3 ∧ y.val=4) ∨
    (x.val=3 ∧ y.val=5) ∨
    (x.val=4 ∧ y.val=0) ∨
    (x.val=4 ∧ y.val=1) ∨
    (x.val=4 ∧ y.val=2) ∨
    (x.val=4 ∧ y.val=3) ∨
    (x.val=4 ∧ y.val=4) ∨
    (x.val=5 ∧ y.val=0) ∨
    (x.val=5 ∧ y.val=1) ∨
    (x.val=5 ∧ y.val=2) ∨
    (x.val=5 ∧ y.val=3) ∨
    (x.val=6 ∧ y.val=0) ∨
    (x.val=6 ∧ y.val=1) ∨
    (x.val=6 ∧ y.val=2) ∨
    (x.val=7 ∧ y.val=0) ∨
    (x.val=7 ∧ y.val=1) ∨
    (x.val=8 ∧ y.val=0) := by decide +kernel
  rcases choices i j lim with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · rw [h,k]; exact ptentry00
  · rw [h,k]; exact ptentry01
  · rw [h,k]; exact ptentry02
  · rw [h,k]; exact ptentry03
  · rw [h,k]; exact ptentry04
  · rw [h,k]; exact ptentry05
  · rw [h,k]; exact ptentry06
  · rw [h,k]; exact ptentry07
  · rw [h,k]; exact ptentry08
  · rw [h,k]; exact ptentry10
  · rw [h,k]; exact ptentry11
  · rw [h,k]; exact ptentry12
  · rw [h,k]; exact ptentry13
  · rw [h,k]; exact ptentry14
  · rw [h,k]; exact ptentry15
  · rw [h,k]; exact ptentry16
  · rw [h,k]; exact ptentry17
  · rw [h,k]; exact ptentry20
  · rw [h,k]; exact ptentry21
  · rw [h,k]; exact ptentry22
  · rw [h,k]; exact ptentry23
  · rw [h,k]; exact ptentry24
  · rw [h,k]; exact ptentry25
  · rw [h,k]; exact ptentry26
  · rw [h,k]; exact ptentry30
  · rw [h,k]; exact ptentry31
  · rw [h,k]; exact ptentry32
  · rw [h,k]; exact ptentry33
  · rw [h,k]; exact ptentry34
  · rw [h,k]; exact ptentry35
  · rw [h,k]; exact ptentry40
  · rw [h,k]; exact ptentry41
  · rw [h,k]; exact ptentry42
  · rw [h,k]; exact ptentry43
  · rw [h,k]; exact ptentry44
  · rw [h,k]; exact ptentry50
  · rw [h,k]; exact ptentry51
  · rw [h,k]; exact ptentry52
  · rw [h,k]; exact ptentry53
  · rw [h,k]; exact ptentry60
  · rw [h,k]; exact ptentry61
  · rw [h,k]; exact ptentry62
  · rw [h,k]; exact ptentry70
  · rw [h,k]; exact ptentry71
  · rw [h,k]; exact ptentry80
theorem endpoints :
    cost (List.replicate 8 0) 0 0 5 = 0 ∧ cost (List.replicate 8 1) 0 0 5 = 0 := by decide +kernel
#print axioms table
#print axioms endpoints


theorem normal (p : List T) : ∃ x y z, p.Perm (canon x y z) ∧ live p = x+y ∧ p.length=x+y+z := by
  induction p with
  | nil => exact ⟨0,0,0,List.Perm.refl _,rfl,rfl⟩
  | cons a p ih =>
    obtain ⟨x,y,z,u,v,w⟩ := ih
    have all : ∀ i : T, i=0 ∨ i=1 ∨ i=2 := by decide +kernel
    have eq : live (a::p) = (if a=2 then 0 else 1) + live p := by simp [live]
    rcases all a with rfl|rfl|rfl
    · refine ⟨x+1,y,z,?_,?_,?_⟩
      · rw [canon,List.replicate_succ,List.cons_append]
        exact List.Perm.cons _ u
      · simp at eq;omega
      · rw [List.length_cons];omega
    · refine ⟨x,y+1,z,?_,?_,?_⟩
      · rw [canon,List.replicate_succ,List.cons_append]
        exact (List.Perm.cons _ u).trans List.perm_middle.symm
      · simp at eq;omega
      · rw [List.length_cons];omega
    · refine ⟨x,y,z+1,?_,?_,?_⟩
      · rw [canon,List.replicate_succ,←List.append_assoc]
        unfold canon at u
        rw [← List.append_assoc] at u
        exact (List.Perm.cons _ u).trans List.perm_middle.symm
      · simp at eq;omega
      · rw [List.length_cons];omega

theorem eleven (p : List T) (len : p.length=8) : cost p 0 0 4 ≤ 11*live p := by
  obtain ⟨x,y,z,u,v,w⟩ := normal p
  have h := table ⟨x,by omega⟩ ⟨y,by omega⟩ (by change x+y≤8;omega)
  change cost (canon x y (8-(x+y))) 0 0 4 ≤ 11*(x+y) at h
  rw [show 8-(x+y)=z by omega] at h
  rw [perm u,v]
  exact h

def targets : Nat → Nat → Nat → List (List T)
  | 0, a, b => if a=3 ∧ b=3 then [[]] else []
  | n+1,a,b => (targets n (a+1) b).map (List.cons 0) ++
      (targets n a (b+1)).map (List.cons 1) ++ (targets n a b).map (List.cons 2)
theorem target_len (n a b : Nat) (q : List T) (m : q ∈ targets n a b) : q.length=n := by
  induction n generalizing a b q with
  | zero =>
    rw [targets] at m
    split at m
    · have h : q=[] := by simpa using m
      rw [h];rfl
    · contradiction
  | succ n ih =>
    rw [targets] at m
    simp only [List.mem_append,List.mem_map] at m
    rcases m with ((⟨l,g,rfl⟩|⟨l,g,rfl⟩)|⟨l,g,rfl⟩) <;>
      rw [List.length_cons,ih _ _ _ g]
def misses (p q : List T) := mismatch (p.map Fin.val) (q.map Fin.val)
def hit (p : List T) (r : Nat) (q : List T) := if misses p q < r then 1 else 0
theorem unit (x y : T) (p q : List T) (r : Nat) :
    hit (x::p) r (y::q) = hit p (r-pay x y) q := by
  unfold hit misses pay
  rw [List.map_cons,List.map_cons,mismatch]
  by_cases e : x=y
  · simp [e]
  · have h : x.val≠y.val := fun k => e (Fin.ext k)
    rw [if_neg e,if_neg h]
    split <;> split <;> omega

theorem match_count (p : List T) (a b r : Nat) :
    total (targets p.length a b) (hit p r) = cost p a b r := by
  induction p generalizing a b r with
  | nil =>
    simp only [List.length_nil,targets,cost]
    by_cases e : a=3 ∧ b=3
    · simp [e,e.1,e.2,hit,misses,mismatch]
    · rw [if_neg e,total_nil,if_neg (fun h => e ⟨h.1,h.2.1⟩)]
  | cons x p ih =>
    have part (y : T) (u v : Nat) : total ((targets p.length u v).map (List.cons y)) (hit (x::p) r) =
        cost p u v (r-pay x y) := by
      rw [←ih]
      simp only [total,List.map_map,Function.comp_def,unit]
    rw [List.length_cons,targets,total_append,total_append,part,part,part,cost]
    rfl
def shortCard : Nat → Nat → Nat → Nat
  | 0, a, b => if a=3 ∧ b=3 then 1 else 0
  | n+1,a,b => shortCard n (a+1) b + shortCard n a (b+1) + shortCard n a b
theorem shortCard_eq (n a b : Nat) : (targets n a b).length=shortCard n a b := by
  induction n generalizing a b with
  | zero =>
    rw [targets,shortCard]
    split <;> rfl
  | succ n ih =>
    simp only [targets,List.length_append,List.length_map,ih,shortCard]
theorem target_size : (targets 8 0 0).length=560 := by
  rw [shortCard_eq]
  decide +kernel
#print axioms eleven
#print axioms match_count
#print axioms target_size
end K3.Double
