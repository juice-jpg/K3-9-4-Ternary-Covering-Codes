import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots84:Counted portal chart refinement 2688 2720 506:=
  onePart 2688 32 (by decide +kernel)
theorem partialSlots85:Counted portal chart refinement 2720 2752 464:=
  onePart 2720 32 (by decide +kernel)
theorem partialSlots86:Counted portal chart refinement 2752 2784 614:=
  onePart 2752 32 (by decide +kernel)
theorem partialSlots87:Counted portal chart refinement 2784 2816 477:=
  onePart 2784 32 (by decide +kernel)
theorem partialSlots88:Counted portal chart refinement 2816 2848 196:=
  onePart 2816 32 (by decide +kernel)
theorem partialSlots89:Counted portal chart refinement 2848 2880 865:=
  onePart 2848 32 (by decide +kernel)
theorem partialSlots90:Counted portal chart refinement 2880 2893 326:=
  onePart 2880 13 (by decide +kernel)
theorem confirmedSlots84:Counted portal chart refinement 2688 2893 3448:=
  (Survey.plus (Survey.plus partialSlots84 (Survey.plus partialSlots85 partialSlots86)) (Survey.plus (Survey.plus partialSlots87 partialSlots88) (Survey.plus partialSlots89 partialSlots90)))
#print axioms confirmedSlots84

end K3.IceCap
