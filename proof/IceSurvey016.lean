import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark96z4z5: crawl (pass ledger) 4 ink5 [tone3,tone2,tone1]=true:=by decide +kernel
theorem mark97z3z4: crawl (pass ledger) 3 ink4 [tone4,tone4,tone2,tone1]=true:=by decide +kernel
theorem mark98z4z5: crawl (pass ledger) 4 ink5 [tone4,tone2,tone1]=true:=by decide +kernel
theorem mark99z4z5: crawl (pass ledger) 4 ink5 [tone5,tone2,tone1]=true:=by decide +kernel
theorem mark100z4z6: crawl (pass ledger) 4 ink6 [tone6,tone2,tone1]=true:=by decide +kernel
theorem mark101z5z7: crawl (pass ledger) 5 ink7 [tone2,tone1]=true:=by decide +kernel

end K3.IceCap
