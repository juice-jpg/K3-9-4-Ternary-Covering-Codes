import MosaicData
import MosaicLogic
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem toPieces44:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow44:=audit (by decide +kernel)
theorem toPieces45:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow45:=audit (by decide +kernel)
theorem toPieces46:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow46:=audit (by decide +kernel)
end Marks
end K3.Fair.Reef
