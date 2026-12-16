import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark120z5z7: crawl (pass ledger) 5 ink7 [tone7,tone1]=true:=by decide +kernel
theorem mark121z6z8: crawl (pass ledger) 6 ink8 [tone1]=true:=by decide +kernel
theorem mark122z3z2: crawl (pass ledger) 3 ink2 [tone2,tone2,tone2,tone2]=true:=by decide +kernel
theorem mark123z3z3: crawl (pass ledger) 3 ink3 [tone3,tone2,tone2,tone2]=true:=by decide +kernel
theorem mark124z3z4: crawl (pass ledger) 3 ink4 [tone4,tone2,tone2,tone2]=true:=by decide +kernel
theorem mark125z4z5: crawl (pass ledger) 4 ink5 [tone2,tone2,tone2]=true:=by decide +kernel

end K3.IceCap
