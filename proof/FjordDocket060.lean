import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots60:Counted portal chart refinement 1920 1952 65:=
  onePart 1920 32 (by decide +kernel)
theorem partialSlots61:Counted portal chart refinement 1952 1984 83:=
  onePart 1952 32 (by decide +kernel)
theorem partialSlots62:Counted portal chart refinement 1984 2016 971:=
  onePart 1984 32 (by decide +kernel)
theorem partialSlots63:Counted portal chart refinement 2016 2048 297:=
  onePart 2016 32 (by decide +kernel)
theorem partialSlots64:Counted portal chart refinement 2048 2080 2:=
  onePart 2048 32 (by decide +kernel)
theorem partialSlots65:Counted portal chart refinement 2080 2112 23:=
  onePart 2080 32 (by decide +kernel)
theorem partialSlots66:Counted portal chart refinement 2112 2144 29:=
  onePart 2112 32 (by decide +kernel)
theorem partialSlots67:Counted portal chart refinement 2144 2176 385:=
  onePart 2144 32 (by decide +kernel)
theorem partialSlots68:Counted portal chart refinement 2176 2208 54:=
  onePart 2176 32 (by decide +kernel)
theorem partialSlots69:Counted portal chart refinement 2208 2240 46:=
  onePart 2208 32 (by decide +kernel)
theorem partialSlots70:Counted portal chart refinement 2240 2272 141:=
  onePart 2240 32 (by decide +kernel)
theorem partialSlots71:Counted portal chart refinement 2272 2304 6:=
  onePart 2272 32 (by decide +kernel)
theorem confirmedSlots60:Counted portal chart refinement 1920 2304 2102:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots60 (Survey.plus partialSlots61 partialSlots62)) (Survey.plus partialSlots63 (Survey.plus partialSlots64 partialSlots65))) (Survey.plus (Survey.plus partialSlots66 (Survey.plus partialSlots67 partialSlots68)) (Survey.plus partialSlots69 (Survey.plus partialSlots70 partialSlots71))))
#print axioms confirmedSlots60

end K3.IceCap
