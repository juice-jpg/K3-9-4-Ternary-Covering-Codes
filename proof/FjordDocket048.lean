import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots48:Counted portal chart refinement 1536 1568 0:=
  onePart 1536 32 (by decide +kernel)
theorem partialSlots49:Counted portal chart refinement 1568 1600 0:=
  onePart 1568 32 (by decide +kernel)
theorem partialSlots50:Counted portal chart refinement 1600 1632 17:=
  onePart 1600 32 (by decide +kernel)
theorem partialSlots51:Counted portal chart refinement 1632 1664 377:=
  onePart 1632 32 (by decide +kernel)
theorem partialSlots52:Counted portal chart refinement 1664 1696 464:=
  onePart 1664 32 (by decide +kernel)
theorem partialSlots53:Counted portal chart refinement 1696 1728 24:=
  onePart 1696 32 (by decide +kernel)
theorem partialSlots54:Counted portal chart refinement 1728 1760 1:=
  onePart 1728 32 (by decide +kernel)
theorem partialSlots55:Counted portal chart refinement 1760 1792 82:=
  onePart 1760 32 (by decide +kernel)
theorem partialSlots56:Counted portal chart refinement 1792 1824 38:=
  onePart 1792 32 (by decide +kernel)
theorem partialSlots57:Counted portal chart refinement 1824 1856 89:=
  onePart 1824 32 (by decide +kernel)
theorem partialSlots58:Counted portal chart refinement 1856 1888 41:=
  onePart 1856 32 (by decide +kernel)
theorem partialSlots59:Counted portal chart refinement 1888 1920 3:=
  onePart 1888 32 (by decide +kernel)
theorem confirmedSlots48:Counted portal chart refinement 1536 1920 1136:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots48 (Survey.plus partialSlots49 partialSlots50)) (Survey.plus partialSlots51 (Survey.plus partialSlots52 partialSlots53))) (Survey.plus (Survey.plus partialSlots54 (Survey.plus partialSlots55 partialSlots56)) (Survey.plus partialSlots57 (Survey.plus partialSlots58 partialSlots59))))
#print axioms confirmedSlots48

end K3.IceCap
