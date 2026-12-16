import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark24z3z1: crawl (pass ledger) 3 ink1 [tone1,tone1,tone1,tone0]=true:=by decide +kernel
theorem mark25z3z2: crawl (pass ledger) 3 ink2 [tone2,tone1,tone1,tone0]=true:=by decide +kernel
theorem mark26z3z3: crawl (pass ledger) 3 ink3 [tone3,tone1,tone1,tone0]=true:=by decide +kernel
theorem mark27z3z4: crawl (pass ledger) 3 ink4 [tone4,tone1,tone1,tone0]=true:=by decide +kernel
theorem mark28z4z5: crawl (pass ledger) 4 ink5 [tone1,tone1,tone0]=true:=by decide +kernel
theorem mark29z3z2: crawl (pass ledger) 3 ink2 [tone2,tone2,tone1,tone0]=true:=by decide +kernel

end K3.IceCap
