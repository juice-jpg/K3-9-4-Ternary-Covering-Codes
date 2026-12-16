import ShoreBanks
import ShoreCut0
import ShoreCut1
import ShoreCut2
import ReefEnd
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
variable {T U W:Catalogue}
theorem Stage.signal (b:Stage T) (k:Layer s) (e:Verified (Wide n) T) (z:s &&& area n=r) : Layer r:=by
  subst r
  intro v g
  exact (k g).both ((b.spread e g).inArea g)
theorem Fork.fuse (b:Fork T U) (l:Verified (Alive W) T) (r:Verified (Alive W) U): Stage W:=by
  intro P v p g k
  obtain ⟨u,h,q,z⟩:=b p g k
  exact ⟨u,h,q,z.elim (l u) (r u)⟩
theorem twoBank0 : Fork large short0:=part0 initial
theorem twoBank1 : Fork large short1:= Fork.shrink twoBank0 (exit0 initialMask)
theorem beam1 : Layer lamp1:= coat1 twoBank1 initialMask
theorem twoBank2 : Fork large short2:=Fork.shrink twoBank1 (exit1 beam1)
theorem beam2 : Layer lamp2:= coat2 twoBank2 initialMask
theorem wideStage : Stage large:=Fork.end twoBank2 (exit2 beam2)
theorem farApart {q:Quad}(h:Risk q):Wide 2 q:=Stage.spread wideStage largeWide h
def SplitTwo (M:List Nat) : Prop := ∀a b:Nat,∀U:List Nat, M.Perm (a::b::U)→2≤dist 7 a b
theorem gapTwo (z:Live M L):SplitTwo M:=by
  intro a b U p
  have f:=z.rearrange p
  have g:=f.m
  match U with
  | [] | [_]=>simp at g
  | c::d::q=>exact (farApart (q:=⟨a,b,c,d⟩) ⟨q,L,f⟩).1
open K3.Fair.Lagoon (rest)
theorem twoInSeven (sh:Shape14 cs)(cov:Covers 9 4 cs)(I J:Col)(a b:Nat)(ij:I≠J)
    (ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)(s:group cs I a+group cs J b=8):
    ∃M L,Wharf cs I J a b M L ∧ SplitTwo (M.map (rest I J)):=by
  obtain ⟨M,L,w⟩:=wharf sh cov ij ha hb o s
  exact ⟨_,_,w,gapTwo w.live⟩
#print axioms wideStage
#print axioms farApart
#print axioms twoInSeven
#check twoInSeven
end K3.Fair.Reef
