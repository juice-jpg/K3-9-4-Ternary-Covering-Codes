import IceNext
import IceMeter
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem measure2688:Round portal 2688 2736:= roundProof (db:=portal) 2688 48 (by decide +kernel)
theorem measure2736:Round portal 2736 2784:= roundProof (db:=portal) 2736 48 (by decide +kernel)
theorem measure2784:Round portal 2784 2832:= roundProof (db:=portal) 2784 48 (by decide +kernel)
theorem measure2832:Round portal 2832 2880:= roundProof (db:=portal) 2832 48 (by decide +kernel)
theorem IceReading014ok:Round portal 2688 2880:=(attach (attach measure2688 measure2736) (attach measure2784 measure2832))

end K3.IceCap
