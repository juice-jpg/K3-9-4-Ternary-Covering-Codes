import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark150z4z6: crawl (pass ledger) 4 ink6 [tone6,tone6,tone2]=true:=by decide +kernel
theorem mark151z5z7: crawl (pass ledger) 5 ink7 [tone6,tone2]=true:=by decide +kernel
theorem mark152z5z7: crawl (pass ledger) 5 ink7 [tone7,tone2]=true:=by decide +kernel
theorem mark153z6z8: crawl (pass ledger) 6 ink8 [tone2]=true:=by decide +kernel
theorem mark154z3z3: crawl (pass ledger) 3 ink3 [tone3,tone3,tone3,tone3]=true:=by decide +kernel
theorem mark155z3z4: crawl (pass ledger) 3 ink4 [tone4,tone3,tone3,tone3]=true:=by decide +kernel

end K3.IceCap
