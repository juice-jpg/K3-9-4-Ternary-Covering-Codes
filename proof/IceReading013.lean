import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure2496:Round portal 2496 2544:= roundProof (db:=portal) 2496 48 (by decide +kernel)
theorem measure2544:Round portal 2544 2592:= roundProof (db:=portal) 2544 48 (by decide +kernel)
theorem measure2592:Round portal 2592 2640:= roundProof (db:=portal) 2592 48 (by decide +kernel)
theorem measure2640:Round portal 2640 2688:= roundProof (db:=portal) 2640 48 (by decide +kernel)
theorem IceReading013ok:Round portal 2496 2688:=(attach (attach measure2496 measure2544) (attach measure2592 measure2640))

end K3.IceCap
