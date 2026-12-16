import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure1152:Round portal 1152 1200:= roundProof (db:=portal) 1152 48 (by decide +kernel)
theorem measure1200:Round portal 1200 1248:= roundProof (db:=portal) 1200 48 (by decide +kernel)
theorem measure1248:Round portal 1248 1296:= roundProof (db:=portal) 1248 48 (by decide +kernel)
theorem measure1296:Round portal 1296 1344:= roundProof (db:=portal) 1296 48 (by decide +kernel)
theorem IceReading006ok:Round portal 1152 1344:=(attach (attach measure1152 measure1200) (attach measure1248 measure1296))

end K3.IceCap
