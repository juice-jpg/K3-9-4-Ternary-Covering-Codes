import IceLedger
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Sheet
theorem mark186z4z5: crawl (pass ledger) 4 ink5 [tone5,tone5,tone5]=true:=by decide +kernel
theorem mark187z4z6: crawl (pass ledger) 4 ink6 [tone6,tone5,tone5]=true:=by decide +kernel
theorem mark188z5z7: crawl (pass ledger) 5 ink7 [tone5,tone5]=true:=by decide +kernel
theorem mark189z4z6: crawl (pass ledger) 4 ink6 [tone6,tone6,tone5]=true:=by decide +kernel
theorem mark190z5z7: crawl (pass ledger) 5 ink7 [tone6,tone5]=true:=by decide +kernel
theorem mark191z5z7: crawl (pass ledger) 5 ink7 [tone7,tone5]=true:=by decide +kernel

end K3.IceCap
