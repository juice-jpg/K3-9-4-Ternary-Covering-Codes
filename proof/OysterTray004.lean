import OysterIndex
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem auditx511x448x304 : (((rootFrame.push 511).push 448).push 304).accept cached=true:=by decide +kernel
theorem auditx511x480x284 : (((rootFrame.push 511).push 480).push 284).accept cached=true:=by decide +kernel
theorem auditx510x497x399x96 : ((((rootFrame.push 510).push 497).push 399).push 96).accept cached=true:=by decide +kernel
end K3.Oyster
