import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure576:Round portal 576 624:= roundProof (db:=portal) 576 48 (by decide +kernel)
theorem measure624:Round portal 624 672:= roundProof (db:=portal) 624 48 (by decide +kernel)
theorem measure672:Round portal 672 720:= roundProof (db:=portal) 672 48 (by decide +kernel)
theorem measure720:Round portal 720 768:= roundProof (db:=portal) 720 48 (by decide +kernel)
theorem IceReading003ok:Round portal 576 768:=(attach (attach measure576 measure624) (attach measure672 measure720))

end K3.IceCap
