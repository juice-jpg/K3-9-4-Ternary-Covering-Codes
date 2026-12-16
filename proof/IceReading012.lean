import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure2304:Round portal 2304 2352:= roundProof (db:=portal) 2304 48 (by decide +kernel)
theorem measure2352:Round portal 2352 2400:= roundProof (db:=portal) 2352 48 (by decide +kernel)
theorem measure2400:Round portal 2400 2448:= roundProof (db:=portal) 2400 48 (by decide +kernel)
theorem measure2448:Round portal 2448 2496:= roundProof (db:=portal) 2448 48 (by decide +kernel)
theorem IceReading012ok:Round portal 2304 2496:=(attach (attach measure2304 measure2352) (attach measure2400 measure2448))

end K3.IceCap
