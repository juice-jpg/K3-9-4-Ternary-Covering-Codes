import MosaicMask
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
namespace Dune
open K3.Fair.Lagoon (Price within panel7)
abbrev Bar:=Nat×Nat
def clear (s h:Nat) (b:Bar):Bool :=
 decide (b.1≤b.2 ∧ b.2≤2048) &&
 (((s >>> (Marks.room h*2048+b.1)) &&& (2^(b.2-b.1)-1)) == 0)
theorem outside {l:Bar}(v:s.testBit (Marks.room h*2048+j)=true)
    (t:clear s h l=true) : j<l.1 ∨ l.2≤j:=by
  obtain ⟨a,b⟩:=l
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  change j<a ∨ b≤j
  by_cases p:j<a
  · exact .inl p
  right;apply Nat.le_of_not_lt
  intro q
  have g:=congrArg (fun z:Nat=>z.testBit (j-a)) t.2
  dsimp only at g
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
     show Marks.room h*2048+a+(j-a)=Marks.room h*2048+j by omega,
     v,decide_eq_true (by omega)] at g
  simp at g
def barMask (p:Nat)(b:Bar) :=
 panel7 ^^^ (OldCut.signed (OldTide.invoice p 7) b.1 ^^^ OldCut.signed (OldTide.invoice p 7) b.2)
theorem survive {l:Bar}(hw:w<3^7)(eq:cell (OldTide.invoice p 7) w=j)
    (v:s.testBit (Marks.room h*2048+j)=true)(t:clear s h l=true):flag (barMask p l) w:=by
  have u:=outside v t
  have lim:bounded (OldTide.invoice p 7) (half-1):=weight (mult 7 p (by decide)).1.lim (by decide)
  have iw:w<5^6:=by omega
  have le:l.1≤l.2 ∧ l.2≤2048:=of_decide_eq_true (Bool.and_eq_true _ _|>.mp t).1
  have A:=OldCut.atLeast lim iw (show l.1≤half by unfold half;omega)
  have B:=OldCut.atLeast lim iw (show l.2≤half by unfold half;omega)
  have same:flag (OldCut.signed (OldTide.invoice p 7) l.1) w ↔ flag (OldCut.signed (OldTide.invoice p 7) l.2) w:=by
    rw [A,B,eq];omega
  have yes:=within hw
  unfold flag at *
  have e:=Bool.eq_iff_iff.mpr same
  rw [barMask,Nat.testBit_xor,Nat.testBit_xor,yes,e,Bool.xor_self]
  rfl
structure Lane where
  p:Nat
  bars:List Bar
def fence (p:Nat) : List Bar → Nat
 | [] => panel7
 | b::l=>barMask p b &&& fence p l
def legal (s a b c:Nat)(l:Lane):Bool:=
 let h:=Marks.forms a b c
 Marks.honest l.p h a b c && l.bars.all (clear s h)
theorem lane {l:Lane}(r:Marks.Layer s)(v:Risk ⟨a,b,c,w⟩) (hp:legal s a b c l=true):
   flag (fence l.p l.bars) w:=by
  have hw:w<3^7:=v.good.2.2.2
  let h:=Marks.forms a b c
  let j:=Marks.label h a b c w
  have c₁:Marks.honest l.p h a b c=true ∧ l.bars.all (clear s h)=true:=
    Bool.and_eq_true _ _ |>.mp hp
  have g:cell (OldTide.invoice l.p 7) w=j:=Marks.earns (a:=a) (b:=b) (c:=c) (p:=l.p) (h:=h) hw c₁.1
  have z:s.testBit (Marks.room h*2048+j)=true:=Marks.head (s:=s) (v:=⟨a,b,c,w⟩) (r v)
  have k:=c₁.2
  generalize l.bars=bs at k ⊢
  induction bs with
  | nil=>exact within hw
  | cons u us ih=>
    rw [List.all_cons,Bool.and_eq_true] at k
    exact OldCut.shared (survive hw g z k.1) (ih k.2)
#print axioms lane
end Dune
end K3.Fair.Reef
