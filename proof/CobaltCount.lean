import CobaltBare
import ReefWharf
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Reef
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
namespace Marks
def Pattern (x y z:Nat):Prop:=
 (x=2 ∧ y=3 ∧ z=3) ∨ (x=3 ∧ y=2 ∧ z=3) ∨ (x=3 ∧ y=3 ∧ z=2)
def Matches (H:List Nat):Prop:=
 ∀ i<7,Pattern (hits H i 0) (hits H i 1) (hits H i 2)
theorem countHits (C:List Nat)(i a:Nat):
  (C.filter (fun y=>byPlace y i == a)).length=hits C i a:=by
  unfold hits
  induction C with
  | nil=>rfl
  | cons u C ih=>
    rw [List.filter_cons,total_cons,qty]
    by_cases g:byPlace u i=a
    · simp [g,ih,Nat.add_comm]
    simp [g,ih]
theorem capFour (stop:∀ {q:Quad},Risk q→¬lock q) (B:Live M L)(hi:i<7)(a:Nat):
    hits M i a≤3:=by
  let g:=fun y=>byPlace y i == a
  let C:=M.filter g
  let D:=M.filter (fun y=>!g y)
  have P:Live (C++D) L:=B.rearrange (List.filter_append_perm g M).symm
  have s:∀u∈C,byPlace u i=a:=fun _ h=>beq_iff_eq.mp (List.mem_filter.mp h).2
  have d:C.length=hits M i a:=countHits M i a
  rw [←d]
  generalize C=E at P s ⊢
  match E with
  | [] | [_] | [_,_] | [_,_,_] =>simp
  | w::x::y::z::U=>
    have h:Risk ⟨w,x,y,z⟩:=⟨U++D,L,P⟩
    have W:=s w (by simp)
    exact False.elim (stop h ⟨i,hi,W.trans (s x (by simp)).symm,
     W.trans (s y (by simp)).symm,W.trans (s z (by simp)).symm⟩)
theorem pattern (stop:∀ {q:Quad},Risk q→¬lock q) (B:Live M L): Matches M:=by
  intro i hi
  have t:=Cove.hits_total M i
  rw [B.m] at t
  have a:=capFour stop B hi 0
  have b:=capFour stop B hi 1
  have c:=capFour stop B hi 2
  unfold Pattern
  omega
theorem range (h:Matches M)(hi:i<7)(ha:a<3):2≤hits M i a ∧ hits M i a≤3:=by
  have p:=h _ hi
  unfold Pattern at p
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>omega
#print axioms capFour
#print axioms pattern
end Marks
namespace Marks
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge K3.Fair.Fan K3.Fair.Pivot
open K3.Fair.Lagoon (rest)
variable {I J K:Col}
theorem coordinate (ij:I≠J)(ki:K≠I)(kj:K≠J):
  ∃i<7,∀w,byPlace (rest I J w) i=digit w K:=by
  obtain ⟨m,n⟩:=moved_more I ki kj ij
  have h:(more I J K).val<7:=by
    change ¬ _ = _ at m n
    simp only [Fin.ext_iff] at m n
    change _ ≠ 8 at m
    change _ ≠ 7 at n
    omega
  refine ⟨_,h,?_⟩
  intro w
  rw [Lagoon.rest,One.lowPlace _ h]
  change digit (Lagoon.roll I J w) (more I J K)=_
  simp only [Lagoon.roll,digit_rename,more,exchTwice]
def Force233 : Prop:=∀{M L:List Nat},Live M L→Matches M
theorem twentyThree (p:Force233) (sh:Shape14 cs)(cov:Covers 9 4 cs)
    (ij:I≠J)(ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)
    (s:group cs I a+group cs J b=8)(ki:K≠I)(kj:K≠J):
    Pattern (K3.twice cs I J K a b 0) (K3.twice cs I J K a b 1) (K3.twice cs I J K a b 2):=by
  obtain ⟨M,L,w⟩:=wharf sh cov ij ha hb o s
  obtain ⟨i,hi,r⟩:=coordinate ij ki kj
  rw [w.twoAt r,w.twoAt r,w.twoAt r]
  exact p w.live _ hi
theorem fourCross (p:Force233) (sh:Shape14 cs)(cov:Covers 9 4 cs)
    (ij:I≠J)(ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)
    (s:group cs I a+group cs J b=8)(ki:K≠I)(kj:K≠J)(hc:c<3):
    let t:=overlap cs I K a c+overlap cs J K b c
    2≤t ∧ t≤3 ∧ (group cs K c=4→t=3) ∧ (group cs K c=6→t=2):=by
  obtain ⟨M,L,w⟩:=wharf sh cov ij ha hb o s
  obtain ⟨i,hi,r⟩:=coordinate ij ki kj
  have g:=range (p w.live) hi hc
  rw [←w.twoAt r] at g
  have z:=Seven.balanced sh cov ij ha hb o s K c ki kj hc
  simp only [K3.twice,o,Nat.zero_add] at z g
  dsimp only
  omega
#print axioms coordinate
#print axioms twentyThree
#print axioms fourCross
end Marks
end K3.Fair.Reef
