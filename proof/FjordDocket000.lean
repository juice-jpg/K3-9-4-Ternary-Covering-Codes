import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots0:Counted portal chart refinement 0 32 0:=
  onePart 0 32 (by decide +kernel)
theorem partialSlots1:Counted portal chart refinement 32 64 0:=
  onePart 32 32 (by decide +kernel)
theorem partialSlots2:Counted portal chart refinement 64 96 1:=
  onePart 64 32 (by decide +kernel)
theorem partialSlots3:Counted portal chart refinement 96 128 1:=
  onePart 96 32 (by decide +kernel)
theorem partialSlots4:Counted portal chart refinement 128 160 0:=
  onePart 128 32 (by decide +kernel)
theorem partialSlots5:Counted portal chart refinement 160 192 0:=
  onePart 160 32 (by decide +kernel)
theorem partialSlots6:Counted portal chart refinement 192 224 2:=
  onePart 192 32 (by decide +kernel)
theorem partialSlots7:Counted portal chart refinement 224 256 0:=
  onePart 224 32 (by decide +kernel)
theorem partialSlots8:Counted portal chart refinement 256 288 0:=
  onePart 256 32 (by decide +kernel)
theorem partialSlots9:Counted portal chart refinement 288 320 6:=
  onePart 288 32 (by decide +kernel)
theorem partialSlots10:Counted portal chart refinement 320 352 10:=
  onePart 320 32 (by decide +kernel)
theorem partialSlots11:Counted portal chart refinement 352 384 0:=
  onePart 352 32 (by decide +kernel)
theorem confirmedSlots0:Counted portal chart refinement 0 384 20:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots0 (Survey.plus partialSlots1 partialSlots2)) (Survey.plus partialSlots3 (Survey.plus partialSlots4 partialSlots5))) (Survey.plus (Survey.plus partialSlots6 (Survey.plus partialSlots7 partialSlots8)) (Survey.plus partialSlots9 (Survey.plus partialSlots10 partialSlots11))))
#print axioms confirmedSlots0

end K3.IceCap
