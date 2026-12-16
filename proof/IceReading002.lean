import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure384:Round portal 384 432:= roundProof (db:=portal) 384 48 (by decide +kernel)
theorem measure432:Round portal 432 480:= roundProof (db:=portal) 432 48 (by decide +kernel)
theorem measure480:Round portal 480 528:= roundProof (db:=portal) 480 48 (by decide +kernel)
theorem measure528:Round portal 528 576:= roundProof (db:=portal) 528 48 (by decide +kernel)
theorem IceReading002ok:Round portal 384 576:=(attach (attach measure384 measure432) (attach measure480 measure528))

end K3.IceCap
