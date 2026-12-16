import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark192z6z8: crawl (pass ledger) 6 ink8 [tone5]=true:=by decide +kernel
theorem mark193z4z6: crawl (pass ledger) 4 ink6 [tone6,tone6,tone6]=true:=by decide +kernel
theorem mark194z5z7: crawl (pass ledger) 5 ink7 [tone6,tone6]=true:=by decide +kernel
theorem mark195z5z7: crawl (pass ledger) 5 ink7 [tone7,tone6]=true:=by decide +kernel
theorem mark196z6z8: crawl (pass ledger) 6 ink8 [tone6]=true:=by decide +kernel
theorem mark197z5z7: crawl (pass ledger) 5 ink7 [tone7,tone7]=true:=by decide +kernel

end K3.IceCap
