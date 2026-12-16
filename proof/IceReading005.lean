import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure960:Round portal 960 1008:= roundProof (db:=portal) 960 48 (by decide +kernel)
theorem measure1008:Round portal 1008 1056:= roundProof (db:=portal) 1008 48 (by decide +kernel)
theorem measure1056:Round portal 1056 1104:= roundProof (db:=portal) 1056 48 (by decide +kernel)
theorem measure1104:Round portal 1104 1152:= roundProof (db:=portal) 1104 48 (by decide +kernel)
theorem IceReading005ok:Round portal 960 1152:=(attach (attach measure960 measure1008) (attach measure1056 measure1104))

end K3.IceCap
