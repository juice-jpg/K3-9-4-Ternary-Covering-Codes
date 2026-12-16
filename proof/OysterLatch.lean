import OysterClosed
import OysterLinked
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
theorem notListed:FinalList:=
 fun i h=>stops (OysterClosedOK (Nat.zero_le i) h)
theorem noLinked:Done:=doneOfList notListed
theorem rejectLinked (shape:Shape14 cs)(cover:Covers 9 4 cs)
    (lower:MinGroup cs 4)(four:Four cs s)(linked:Linked cs s):False:=
  excludeLinked noLinked shape cover lower four linked
#print axioms noLinked
#print axioms rejectLinked
end K3.Oyster
