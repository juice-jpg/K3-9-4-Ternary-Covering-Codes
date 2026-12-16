import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure1728:Round portal 1728 1776:= roundProof (db:=portal) 1728 48 (by decide +kernel)
theorem measure1776:Round portal 1776 1824:= roundProof (db:=portal) 1776 48 (by decide +kernel)
theorem measure1824:Round portal 1824 1872:= roundProof (db:=portal) 1824 48 (by decide +kernel)
theorem measure1872:Round portal 1872 1920:= roundProof (db:=portal) 1872 48 (by decide +kernel)
theorem IceReading009ok:Round portal 1728 1920:=(attach (attach measure1728 measure1776) (attach measure1824 measure1872))

end K3.IceCap
