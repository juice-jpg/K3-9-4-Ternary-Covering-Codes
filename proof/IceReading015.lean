import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure2880:Round portal 2880 2893:= roundProof (db:=portal) 2880 13 (by decide +kernel)
theorem IceReading015ok:Round portal 2880 2893:=measure2880

end K3.IceCap
