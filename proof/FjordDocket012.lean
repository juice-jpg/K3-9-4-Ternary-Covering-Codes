import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots12:Counted portal chart refinement 384 416 4:=
  onePart 384 32 (by decide +kernel)
theorem partialSlots13:Counted portal chart refinement 416 448 3:=
  onePart 416 32 (by decide +kernel)
theorem partialSlots14:Counted portal chart refinement 448 480 0:=
  onePart 448 32 (by decide +kernel)
theorem partialSlots15:Counted portal chart refinement 480 512 1:=
  onePart 480 32 (by decide +kernel)
theorem partialSlots16:Counted portal chart refinement 512 544 5:=
  onePart 512 32 (by decide +kernel)
theorem partialSlots17:Counted portal chart refinement 544 576 0:=
  onePart 544 32 (by decide +kernel)
theorem partialSlots18:Counted portal chart refinement 576 608 0:=
  onePart 576 32 (by decide +kernel)
theorem partialSlots19:Counted portal chart refinement 608 640 0:=
  onePart 608 32 (by decide +kernel)
theorem partialSlots20:Counted portal chart refinement 640 672 27:=
  onePart 640 32 (by decide +kernel)
theorem partialSlots21:Counted portal chart refinement 672 704 79:=
  onePart 672 32 (by decide +kernel)
theorem partialSlots22:Counted portal chart refinement 704 736 54:=
  onePart 704 32 (by decide +kernel)
theorem partialSlots23:Counted portal chart refinement 736 768 0:=
  onePart 736 32 (by decide +kernel)
theorem confirmedSlots12:Counted portal chart refinement 384 768 173:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots12 (Survey.plus partialSlots13 partialSlots14)) (Survey.plus partialSlots15 (Survey.plus partialSlots16 partialSlots17))) (Survey.plus (Survey.plus partialSlots18 (Survey.plus partialSlots19 partialSlots20)) (Survey.plus partialSlots21 (Survey.plus partialSlots22 partialSlots23))))
#print axioms confirmedSlots12

end K3.IceCap
