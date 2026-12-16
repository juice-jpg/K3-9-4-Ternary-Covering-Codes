import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots36:Counted portal chart refinement 1152 1184 16:=
  onePart 1152 32 (by decide +kernel)
theorem partialSlots37:Counted portal chart refinement 1184 1216 13:=
  onePart 1184 32 (by decide +kernel)
theorem partialSlots38:Counted portal chart refinement 1216 1248 72:=
  onePart 1216 32 (by decide +kernel)
theorem partialSlots39:Counted portal chart refinement 1248 1280 76:=
  onePart 1248 32 (by decide +kernel)
theorem partialSlots40:Counted portal chart refinement 1280 1312 0:=
  onePart 1280 32 (by decide +kernel)
theorem partialSlots41:Counted portal chart refinement 1312 1344 24:=
  onePart 1312 32 (by decide +kernel)
theorem partialSlots42:Counted portal chart refinement 1344 1376 86:=
  onePart 1344 32 (by decide +kernel)
theorem partialSlots43:Counted portal chart refinement 1376 1408 44:=
  onePart 1376 32 (by decide +kernel)
theorem partialSlots44:Counted portal chart refinement 1408 1440 0:=
  onePart 1408 32 (by decide +kernel)
theorem partialSlots45:Counted portal chart refinement 1440 1472 19:=
  onePart 1440 32 (by decide +kernel)
theorem partialSlots46:Counted portal chart refinement 1472 1504 206:=
  onePart 1472 32 (by decide +kernel)
theorem partialSlots47:Counted portal chart refinement 1504 1536 179:=
  onePart 1504 32 (by decide +kernel)
theorem confirmedSlots36:Counted portal chart refinement 1152 1536 735:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots36 (Survey.plus partialSlots37 partialSlots38)) (Survey.plus partialSlots39 (Survey.plus partialSlots40 partialSlots41))) (Survey.plus (Survey.plus partialSlots42 (Survey.plus partialSlots43 partialSlots44)) (Survey.plus partialSlots45 (Survey.plus partialSlots46 partialSlots47))))
#print axioms confirmedSlots36

end K3.IceCap
