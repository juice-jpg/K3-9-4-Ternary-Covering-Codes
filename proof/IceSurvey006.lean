import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark36z3z4: crawl (pass ledger) 3 ink4 [tone4,tone4,tone1,tone0]=true:=by decide +kernel
theorem mark37z4z5: crawl (pass ledger) 4 ink5 [tone4,tone1,tone0]=true:=by decide +kernel
theorem mark38z4z5: crawl (pass ledger) 4 ink5 [tone5,tone1,tone0]=true:=by decide +kernel
theorem mark39z4z6: crawl (pass ledger) 4 ink6 [tone6,tone1,tone0]=true:=by decide +kernel
theorem mark40z5z7: crawl (pass ledger) 5 ink7 [tone1,tone0]=true:=by decide +kernel
theorem mark41z3z2: crawl (pass ledger) 3 ink2 [tone2,tone2,tone2,tone0]=true:=by decide +kernel

end K3.IceCap
