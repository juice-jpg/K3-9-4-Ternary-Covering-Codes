import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure1920:Round portal 1920 1968:= roundProof (db:=portal) 1920 48 (by decide +kernel)
theorem measure1968:Round portal 1968 2016:= roundProof (db:=portal) 1968 48 (by decide +kernel)
theorem measure2016:Round portal 2016 2064:= roundProof (db:=portal) 2016 48 (by decide +kernel)
theorem measure2064:Round portal 2064 2112:= roundProof (db:=portal) 2064 48 (by decide +kernel)
theorem IceReading010ok:Round portal 1920 2112:=(attach (attach measure1920 measure1968) (attach measure2016 measure2064))

end K3.IceCap
