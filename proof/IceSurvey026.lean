import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark156z4z5: crawl (pass ledger) 4 ink5 [tone3,tone3,tone3]=true:=by decide +kernel
theorem mark157z3z4: crawl (pass ledger) 3 ink4 [tone4,tone4,tone3,tone3]=true:=by decide +kernel
theorem mark158z4z5: crawl (pass ledger) 4 ink5 [tone4,tone3,tone3]=true:=by decide +kernel
theorem mark159z4z5: crawl (pass ledger) 4 ink5 [tone5,tone3,tone3]=true:=by decide +kernel
theorem mark160z4z6: crawl (pass ledger) 4 ink6 [tone6,tone3,tone3]=true:=by decide +kernel
theorem mark161z5z7: crawl (pass ledger) 5 ink7 [tone3,tone3]=true:=by decide +kernel

end K3.IceCap
