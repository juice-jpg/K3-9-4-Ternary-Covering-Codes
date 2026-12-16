import MosaicData
import MosaicLogic
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem toPieces32:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow32:=audit (by decide +kernel)
theorem toPieces33:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow33:=audit (by decide +kernel)
theorem toPieces34:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow34:=audit (by decide +kernel)
theorem toPieces35:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow35:=audit (by decide +kernel)
end Marks
end K3.Fair.Reef
