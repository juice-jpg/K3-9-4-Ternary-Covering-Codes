import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure768:Round portal 768 816:= roundProof (db:=portal) 768 48 (by decide +kernel)
theorem measure816:Round portal 816 864:= roundProof (db:=portal) 816 48 (by decide +kernel)
theorem measure864:Round portal 864 912:= roundProof (db:=portal) 864 48 (by decide +kernel)
theorem measure912:Round portal 912 960:= roundProof (db:=portal) 912 48 (by decide +kernel)
theorem IceReading004ok:Round portal 768 960:=(attach (attach measure768 measure816) (attach measure864 measure912))

end K3.IceCap
