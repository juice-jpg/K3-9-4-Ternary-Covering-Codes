import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure1344:Round portal 1344 1392:= roundProof (db:=portal) 1344 48 (by decide +kernel)
theorem measure1392:Round portal 1392 1440:= roundProof (db:=portal) 1392 48 (by decide +kernel)
theorem measure1440:Round portal 1440 1488:= roundProof (db:=portal) 1440 48 (by decide +kernel)
theorem measure1488:Round portal 1488 1536:= roundProof (db:=portal) 1488 48 (by decide +kernel)
theorem IceReading007ok:Round portal 1344 1536:=(attach (attach measure1344 measure1392) (attach measure1440 measure1488))

end K3.IceCap
