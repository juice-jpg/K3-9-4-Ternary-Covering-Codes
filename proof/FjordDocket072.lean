import FjordThreshold
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open Survey
theorem partialSlots72:Counted portal chart refinement 2304 2336 61:=
  onePart 2304 32 (by decide +kernel)
theorem partialSlots73:Counted portal chart refinement 2336 2368 334:=
  onePart 2336 32 (by decide +kernel)
theorem partialSlots74:Counted portal chart refinement 2368 2400 68:=
  onePart 2368 32 (by decide +kernel)
theorem partialSlots75:Counted portal chart refinement 2400 2432 185:=
  onePart 2400 32 (by decide +kernel)
theorem partialSlots76:Counted portal chart refinement 2432 2464 53:=
  onePart 2432 32 (by decide +kernel)
theorem partialSlots77:Counted portal chart refinement 2464 2496 154:=
  onePart 2464 32 (by decide +kernel)
theorem partialSlots78:Counted portal chart refinement 2496 2528 195:=
  onePart 2496 32 (by decide +kernel)
theorem partialSlots79:Counted portal chart refinement 2528 2560 463:=
  onePart 2528 32 (by decide +kernel)
theorem partialSlots80:Counted portal chart refinement 2560 2592 254:=
  onePart 2560 32 (by decide +kernel)
theorem partialSlots81:Counted portal chart refinement 2592 2624 457:=
  onePart 2592 32 (by decide +kernel)
theorem partialSlots82:Counted portal chart refinement 2624 2656 1615:=
  onePart 2624 32 (by decide +kernel)
theorem partialSlots83:Counted portal chart refinement 2656 2688 306:=
  onePart 2656 32 (by decide +kernel)
theorem confirmedSlots72:Counted portal chart refinement 2304 2688 4145:=
  (Survey.plus (Survey.plus (Survey.plus partialSlots72 (Survey.plus partialSlots73 partialSlots74)) (Survey.plus partialSlots75 (Survey.plus partialSlots76 partialSlots77))) (Survey.plus (Survey.plus partialSlots78 (Survey.plus partialSlots79 partialSlots80)) (Survey.plus partialSlots81 (Survey.plus partialSlots82 partialSlots83))))
#print axioms confirmedSlots72

end K3.IceCap
