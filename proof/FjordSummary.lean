import FjordDocket000
import FjordDocket012
import FjordDocket024
import FjordDocket036
import FjordDocket048
import FjordDocket060
import FjordDocket072
import FjordDocket084
import FjordFinish
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem counted : Counted portal chart refinement 0 2893 11842:=
  (Survey.plus (Survey.plus (Survey.plus confirmedSlots0 confirmedSlots12) (Survey.plus confirmedSlots24 confirmedSlots36)) (Survey.plus (Survey.plus confirmedSlots48 confirmedSlots60) (Survey.plus confirmedSlots72 confirmedSlots84)))
theorem candidateCount : Survey.pairs chart=11842:=exactTotal counted
theorem primeThree {x:Nat}{M L:List Nat} (h:Mix x M L): Witness refinement x M:=by
  have b:allMix.ok x M L:=h
  exact certify counted.1 (fourthRow (self b)) b
#print axioms counted
#print axioms candidateCount
#print axioms primeThree

end K3.IceCap
