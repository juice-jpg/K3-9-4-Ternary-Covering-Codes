import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure192:Round portal 192 240:= roundProof (db:=portal) 192 48 (by decide +kernel)
theorem measure240:Round portal 240 288:= roundProof (db:=portal) 240 48 (by decide +kernel)
theorem measure288:Round portal 288 336:= roundProof (db:=portal) 288 48 (by decide +kernel)
theorem measure336:Round portal 336 384:= roundProof (db:=portal) 336 48 (by decide +kernel)
theorem IceReading001ok:Round portal 192 384:=(attach (attach measure192 measure240) (attach measure288 measure336))

end K3.IceCap
