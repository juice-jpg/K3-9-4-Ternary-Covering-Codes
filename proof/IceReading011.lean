import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure2112:Round portal 2112 2160:= roundProof (db:=portal) 2112 48 (by decide +kernel)
theorem measure2160:Round portal 2160 2208:= roundProof (db:=portal) 2160 48 (by decide +kernel)
theorem measure2208:Round portal 2208 2256:= roundProof (db:=portal) 2208 48 (by decide +kernel)
theorem measure2256:Round portal 2256 2304:= roundProof (db:=portal) 2256 48 (by decide +kernel)
theorem IceReading011ok:Round portal 2112 2304:=(attach (attach measure2112 measure2160) (attach measure2208 measure2256))

end K3.IceCap
