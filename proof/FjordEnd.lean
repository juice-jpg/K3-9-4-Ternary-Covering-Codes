import FjordAuditLeg0
import FjordAuditLeg1
import FjordAuditLeg2
import FjordAuditLeg3
import FjordAuditLeg4
import FjordRule
import FjordTable
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fjord
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.Fair.Cove (H3)
open K3.Fair.Inlet (counts)
variable {n m a b c d x y z w i j t s l r k p q u : Nat} {cs ds H M C D P V U : List Nat} {f:Nat→Nat}
variable {v:Quad}
set_option maxHeartbeats 95000000
theorem sewPrice {g:Quad→Bool}{n:Nat}{v:Quad}{ys xs:List Quad}
    (a:OldSixBill.visit g n (v::ys) (v::xs)=true)
    (b:OldSixBill.visit g (n+1) ys xs=true) :
    OldSixBill.visit g (n+1) (v::ys) xs=true:=by
  rw [OldSixBill.visitStep,a,b];rfl
theorem audited : OldSixBill.visit (sample table) 6 colors []=true:=by
  have r3 : OldSixBill.visit (sample table) 6 (colors.drop 3) []=true:=
    sewPrice (n:=5) (g:=(sample table)) (v:=⟨0,1,0,0⟩) (ys:=colors.drop 4) (xs:=[]) leg3 leg4
  have r2 : OldSixBill.visit (sample table) 6 (colors.drop 2) []=true:=
    sewPrice (n:=5) (g:=(sample table)) (v:=⟨0,0,1,2⟩) (ys:=colors.drop 3) (xs:=[]) leg2 r3
  have r1 : OldSixBill.visit (sample table) 6 (colors.drop 1) []=true:=
    sewPrice (n:=5) (g:=(sample table)) (v:=⟨0,0,1,1⟩) (ys:=colors.drop 2) (xs:=[]) leg1 r2
  have r0 : OldSixBill.visit (sample table) 6 (colors.drop 0) []=true:=
    sewPrice (n:=5) (g:=(sample table)) (v:=⟨0,0,1,0⟩) (ys:=colors.drop 1) (xs:=[]) leg0 r1
  exact r0
theorem blocked (B:Live v P V U)(p:P.length=4)(q:V.length=1)(l:U.length=5)
    (h:Duplex 6 (H3 v)) (t:counts 6 (H3 v) v.d 0≤3 ∨ counts 6 (H3 v) v.d 0=6):False:=by
  obtain ⟨_,r⟩:=orient B p q l h t
  exact close r audited tableOK
#print axioms blocked
#check blocked
end K3.Fair.Fjord
