import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark180z4z6: crawl (pass ledger) 4 ink6 [tone6,tone5,tone4]=true:=by decide +kernel
theorem mark181z5z7: crawl (pass ledger) 5 ink7 [tone5,tone4]=true:=by decide +kernel
theorem mark182z4z6: crawl (pass ledger) 4 ink6 [tone6,tone6,tone4]=true:=by decide +kernel
theorem mark183z5z7: crawl (pass ledger) 5 ink7 [tone6,tone4]=true:=by decide +kernel
theorem mark184z5z7: crawl (pass ledger) 5 ink7 [tone7,tone4]=true:=by decide +kernel
theorem mark185z6z8: crawl (pass ledger) 6 ink8 [tone4]=true:=by decide +kernel

end K3.IceCap
