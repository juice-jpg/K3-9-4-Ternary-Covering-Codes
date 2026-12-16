import MosaicData
import MosaicLogic
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem toPieces36:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow36:=audit (by decide +kernel)
theorem toPieces37:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow37:=audit (by decide +kernel)
theorem toPieces38:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow38:=audit (by decide +kernel)
theorem toPieces39:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow39:=audit (by decide +kernel)
end Marks
end K3.Fair.Reef
