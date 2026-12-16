import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark18z4z5: crawl (pass ledger) 4 ink5 [tone3,tone0,tone0]=true:=by decide +kernel
theorem mark19z3z4: crawl (pass ledger) 3 ink4 [tone4,tone4,tone0,tone0]=true:=by decide +kernel
theorem mark20z4z5: crawl (pass ledger) 4 ink5 [tone4,tone0,tone0]=true:=by decide +kernel
theorem mark21z4z5: crawl (pass ledger) 4 ink5 [tone5,tone0,tone0]=true:=by decide +kernel
theorem mark22z4z6: crawl (pass ledger) 4 ink6 [tone6,tone0,tone0]=true:=by decide +kernel
theorem mark23z5z7: crawl (pass ledger) 5 ink7 [tone0,tone0]=true:=by decide +kernel

end K3.IceCap
