import RimBridge
import SevenBalance
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Pivot
set_option maxHeartbeats 26000000
open K3.Double
variable {a b c d p q r t x y z:Nat} {cs :List Nat} {S:Nat→Nat} {i j k l:Col}
theorem val (x:Nat)(i:Col):digit x i<3:=Nat.mod_lt _ (by decide)
theorem bound (x:Nat)(i:Col)(d:Nat) : on x i d≤1:=by unfold on;split <;> decide
theorem flat {f g:Nat→Nat} (h:∀y∈cs,f y≤g y) (e:total cs f=total cs g) :
    ∀y∈cs, f y=g y:=by
  induction cs with
  | nil =>simp
  | cons z l ih=>
    have a:=h z (by simp)
    have b:∀y∈l,f y≤g y:=fun y m=>h _ (List.mem_cons_of_mem z m)
    have c:=total_le l f g b
    rw [total_cons,total_cons] at e
    intro y m
    rcases List.mem_cons.mp m with r|r
    · subst y;omega
    exact ih b (by omega) y r
def mark (x y:Nat) := if y=x then 1 else 0
theorem witness (o:overlap cs i j a b=1) :
    ∃ x∈cs,digit x i=a ∧ digit x j=b:=by
  by_cases e:∃ x∈cs,digit x i=a ∧ digit x j=b
  · exact e
  have u:overlap cs i j a b=0:=by
    unfold overlap
    rw [total_eq _ _ (fun _=>0) (by
      intro y my
      have d:¬(digit y i=a ∧ digit y j=b):=fun z=>e ⟨y,my,z⟩
      simp only [on];split <;> split <;> first|decide|omega),total_const,Nat.mul_zero]
  omega
theorem pinpoint (o:overlap cs i j (digit x i) (digit x j)=1) (mx:x∈cs):
    total cs (mark x)=1 ∧ ∀y∈cs,mark x y=on y i (digit x i)*on y j (digit x j):=by
  let f:=fun y=>on y i (digit x i)*on y j (digit x j)
  have h:∀y∈cs,mark x y≤f y:=by
    intro y _
    by_cases g:y=x
    · subst y;simp [f,mark,on]
    · simp [mark,g]
  have u:=term_le_total mx (mark x)
  have v:=total_le cs _ _ h
  change total cs f=1 at o
  have q:mark x x=1:=by simp [mark]
  have e:total cs (mark x)=1:=by omega
  exact ⟨e,flat (g:=f) h (e.trans o.symm)⟩
def merge (i j:Col)(x y:Nat):=min 1 (on y i (digit x i)+on y j (digit x j))
structure Duo (cs:List Nat) (S:Nat→Nat) (x:Nat) where
  i:Col
  j:Col
  ij:i≠j
  mx:x∈cs
  A:group cs i (digit x i)=3
  B:group cs j (digit x j)=3
  one:total cs (mark x)=1
  cap:∀y∈cs,S y≤1
  line:∀y∈cs,on y i (digit x i)+on y j (digit x j)=S y+mark x y
def pair (ij:i≠j) (mx:x∈cs) (g:group cs i (digit x i)=3) (h:group cs j (digit x j)=3)
    (o:overlap cs i j (digit x i) (digit x j)=1) :Duo cs (merge i j x) x where
  i:=i
  j:=j
  ij:=ij
  mx:=mx
  A:=g
  B:=h
  one:=(pinpoint o mx).1
  cap:=fun _ _=>Nat.min_le_left _ _
  line:=by
    intro y my
    rw [(pinpoint o mx).2 y my]
    unfold merge on
    split <;> split <;> decide

def cols : List Col:=[0,1,2,3,4,5,6,7,8]
theorem present : ∀j:Col,j∈cols ∧ total cols (fun i=>if i=j then 1 else 0)=1:=by decide +kernel
theorem outside (ks:List Col) (l:ks.length<9) : ∃k:Col,k∉ks:=by
  by_cases e:∃k:Col,k∉ks
  · exact e
  let f:=fun (k j:Col)=>if k=j then 1 else 0
  have r (k:Col) (_:k∈cols):1≤total ks (f k):=by
    have g:k∈ks:=Classical.byContradiction (fun h=>e ⟨k,h⟩)
    have q:=term_le_total g (f k)
    exact Nat.le_trans (by simp [f]) q
  have h:=total_le cols (fun _=>1) (fun k=>total ks (f k)) r
  rw [total_const,total_swap,total_eq _ _ (fun _=>1) (by intro j _;exact (present j).2),total_const] at h
  change 9*1≤ks.length*1 at h
  omega
def occ (cs:List Nat) (S:Nat→Nat) (k:Col) (c:Nat) :=total cs (fun y=>S y*on y k c)
theorem firstSum (w:Tangent.Wheel a b c) (k:Col):
    group cs k a+group cs k b+group cs k c=cs.length:=by
  unfold group
  rw [←total_add,←total_add,total_eq _ _ (fun _=>1) (by
    intro y _
    have h:=val y k
    obtain ⟨_,_,_,_,_,_⟩:=w
    simp only [on]
    split <;> split <;> split <;>first|decide|omega),total_const,Nat.mul_one]
theorem secondSum (w:Tangent.Wheel a b c) (k:Col):
    occ cs S k a+occ cs S k b+occ cs S k c=total cs S:=by
  unfold occ
  rw [←total_add,←total_add]
  apply total_eq;intro y _
  have h:=val y k
  obtain ⟨_,_,_,_,_,_⟩:=w
  unfold on
  split <;> split <;> split <;>simp<;>omega
namespace Duo
variable (P:Duo cs S x)
include P
def Away (k:Col) := k≠P.i ∧ k≠P.j
theorem peak : S x=1:=by
  have h:=P.line _ P.mx
  simp [on,mark] at h;omega
theorem belongs (m:y∈cs) (h:digit y P.i=digit x P.i ∨ digit y P.j=digit x P.j):S y=1:=by
  by_cases e:y=x
  · subst y;exact P.peak
  have q:=P.line y m;have w:=P.cap y m
  simp only [mark,if_neg e,on] at q
  split at q <;> split at q <;> omega
theorem inside (m:y∈cs)(v:S y=1):digit y P.i=digit x P.i ∨ digit y P.j=digit x P.j:=by
  have q:=P.line y m
  simp only [on] at q
  split at q <;> split at q <;>omega
theorem size : total cs S=5:=by
  have z:=total_eq cs _ _ P.line
  rw [total_add,total_add,P.one] at z
  change group cs P.i (digit x P.i)+group cs P.j (digit x P.j)=_ at z
  rw [P.A,P.B] at z
  omega
theorem unique (m:y∈cs)(f:digit y P.i=digit x P.i)(g:digit y P.j=digit x P.j):y=x:=by
  have q:=P.line y m
  have z:=P.cap y m
  by_cases e:y=x
  · exact e
  simp [on,f,g,mark,e] at q;omega
theorem dot : overlap cs P.i P.j (digit x P.i) (digit x P.j)=1:=by
  unfold overlap
  rw [←P.one]
  apply total_eq
  intro y m
  by_cases e:y=x
  · subst y;simp [on,mark]
  have r:=P.unique m
  simp only [on,mark,if_neg e]
  split <;> split <;> first|decide|exact False.elim (e (r (by assumption) (by assumption)))
theorem occurs_le (d:Nat)(k:Col):occ cs S k d≤group cs k d:=by
  unfold occ group
  apply total_le;intro y m
  have h:=P.cap _ m
  unfold on
  split<;>omega
theorem occurs_pivot (k:Col):1≤occ cs S k (digit x k):=by
  have h:=term_le_total P.mx (fun y=>S y*on y k (digit x k))
  apply Nat.le_trans _ h
  simp [peak (P:=P),on]
theorem addOverlap (k:Col)(d:Nat)(e:digit x k≠d):
    overlap cs P.i k (digit x P.i) d+overlap cs P.j k (digit x P.j) d=occ cs S k d:=by
  unfold overlap occ
  rw [←total_add]
  apply total_eq;intro y m
  rw [←Nat.add_mul,P.line y m]
  by_cases h:y=x
  · subst y;simp [on,e]
  · simp [mark,h]
def swapped:Duo cs S x:= ⟨P.j,P.i,P.ij.symm,P.mx,P.B,P.A,P.one,P.cap,by intro y m;rw [Nat.add_comm,P.line _ m]⟩
end Duo
end K3.Fair.Pivot
