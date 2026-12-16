import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure0:Round portal 0 48:= roundProof (db:=portal) 0 48 (by decide +kernel)
theorem measure48:Round portal 48 96:= roundProof (db:=portal) 48 48 (by decide +kernel)
theorem measure96:Round portal 96 144:= roundProof (db:=portal) 96 48 (by decide +kernel)
theorem measure144:Round portal 144 192:= roundProof (db:=portal) 144 48 (by decide +kernel)
theorem IceReading000ok:Round portal 0 192:=(attach (attach measure0 measure48) (attach measure96 measure144))

end K3.IceCap
