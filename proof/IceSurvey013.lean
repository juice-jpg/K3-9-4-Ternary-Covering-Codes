import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark78z3z2: crawl (pass ledger) 3 ink2 [tone2,tone2,tone1,tone1]=true:=by decide +kernel
theorem mark79z3z3: crawl (pass ledger) 3 ink3 [tone3,tone2,tone1,tone1]=true:=by decide +kernel
theorem mark80z3z4: crawl (pass ledger) 3 ink4 [tone4,tone2,tone1,tone1]=true:=by decide +kernel
theorem mark81z4z5: crawl (pass ledger) 4 ink5 [tone2,tone1,tone1]=true:=by decide +kernel
theorem mark82z3z3: crawl (pass ledger) 3 ink3 [tone3,tone3,tone1,tone1]=true:=by decide +kernel
theorem mark83z3z4: crawl (pass ledger) 3 ink4 [tone4,tone3,tone1,tone1]=true:=by decide +kernel

end K3.IceCap
