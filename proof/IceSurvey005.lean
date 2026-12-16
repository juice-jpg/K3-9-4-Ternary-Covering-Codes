import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark30z3z3: crawl (pass ledger) 3 ink3 [tone3,tone2,tone1,tone0]=true:=by decide +kernel
theorem mark31z3z4: crawl (pass ledger) 3 ink4 [tone4,tone2,tone1,tone0]=true:=by decide +kernel
theorem mark32z4z5: crawl (pass ledger) 4 ink5 [tone2,tone1,tone0]=true:=by decide +kernel
theorem mark33z3z3: crawl (pass ledger) 3 ink3 [tone3,tone3,tone1,tone0]=true:=by decide +kernel
theorem mark34z3z4: crawl (pass ledger) 3 ink4 [tone4,tone3,tone1,tone0]=true:=by decide +kernel
theorem mark35z4z5: crawl (pass ledger) 4 ink5 [tone3,tone1,tone0]=true:=by decide +kernel

end K3.IceCap
