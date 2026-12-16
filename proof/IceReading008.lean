import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure1536:Round portal 1536 1584:= roundProof (db:=portal) 1536 48 (by decide +kernel)
theorem measure1584:Round portal 1584 1632:= roundProof (db:=portal) 1584 48 (by decide +kernel)
theorem measure1632:Round portal 1632 1680:= roundProof (db:=portal) 1632 48 (by decide +kernel)
theorem measure1680:Round portal 1680 1728:= roundProof (db:=portal) 1680 48 (by decide +kernel)
theorem IceReading008ok:Round portal 1536 1728:=(attach (attach measure1536 measure1584) (attach measure1632 measure1680))

end K3.IceCap
