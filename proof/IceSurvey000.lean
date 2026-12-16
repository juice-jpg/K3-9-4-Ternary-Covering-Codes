import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark0z2z0: crawl (pass ledger) 2 ink0 [tone0,tone0,tone0,tone0,tone0]=true:=by decide +kernel
theorem mark1z3z1: crawl (pass ledger) 3 ink1 [tone0,tone0,tone0,tone0]=true:=by decide +kernel
theorem mark2z3z1: crawl (pass ledger) 3 ink1 [tone1,tone0,tone0,tone0]=true:=by decide +kernel
theorem mark3z3z2: crawl (pass ledger) 3 ink2 [tone2,tone0,tone0,tone0]=true:=by decide +kernel
theorem mark4z3z3: crawl (pass ledger) 3 ink3 [tone3,tone0,tone0,tone0]=true:=by decide +kernel
theorem mark5z3z4: crawl (pass ledger) 3 ink4 [tone4,tone0,tone0,tone0]=true:=by decide +kernel

end K3.IceCap
