import OysterIndex
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem auditx510x505x485 : (((rootFrame.push 510).push 505).push 485).accept cached=true:=by decide +kernel
theorem auditx510x504 : ((rootFrame.push 510).push 504).accept cached=true:=by decide +kernel
theorem auditx508x483x287x31 : ((((rootFrame.push 508).push 483).push 287).push 31).accept cached=true:=by decide +kernel
end K3.Oyster
