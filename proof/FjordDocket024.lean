import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots24:Counted portal chart refinement 768 800 1:=
  onePart 768 32 (by decide +kernel)
theorem partialSlots25:Counted portal chart refinement 800 832 6:=
  onePart 800 32 (by decide +kernel)
theorem partialSlots26:Counted portal chart refinement 832 864 1:=
  onePart 832 32 (by decide +kernel)
theorem partialSlots27:Counted portal chart refinement 864 896 0:=
  onePart 864 32 (by decide +kernel)
theorem partialSlots28:Counted portal chart refinement 896 928 4:=
  onePart 896 32 (by decide +kernel)
theorem partialSlots29:Counted portal chart refinement 928 960 15:=
  onePart 928 32 (by decide +kernel)
theorem partialSlots30:Counted portal chart refinement 960 992 0:=
  onePart 960 32 (by decide +kernel)
theorem partialSlots31:Counted portal chart refinement 992 1024 0:=
  onePart 992 32 (by decide +kernel)
theorem partialSlots32:Counted portal chart refinement 1024 1056 19:=
  onePart 1024 32 (by decide +kernel)
theorem partialSlots33:Counted portal chart refinement 1056 1088 26:=
  onePart 1056 32 (by decide +kernel)
theorem partialSlots34:Counted portal chart refinement 1088 1120 0:=
  onePart 1088 32 (by decide +kernel)
theorem partialSlots35:Counted portal chart refinement 1120 1152 11:=
  onePart 1120 32 (by decide +kernel)
theorem confirmedSlots24:Counted portal chart refinement 768 1152 83:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots24 (Survey.plus partialSlots25 partialSlots26)) (Survey.plus partialSlots27 (Survey.plus partialSlots28 partialSlots29))) (Survey.plus (Survey.plus partialSlots30 (Survey.plus partialSlots31 partialSlots32)) (Survey.plus partialSlots33 (Survey.plus partialSlots34 partialSlots35))))
#print axioms confirmedSlots24

end K3.IceCap
