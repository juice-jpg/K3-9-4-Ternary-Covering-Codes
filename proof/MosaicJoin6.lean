import MosaicData
import MosaicLogic
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem toPieces24:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow24:=audit (by decide +kernel)
theorem toPieces25:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow25:=audit (by decide +kernel)
theorem toPieces26:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow26:=audit (by decide +kernel)
theorem toPieces27:Verified (fun v=>among v [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank]=true) reefsRow27:=audit (by decide +kernel)
end Marks
end K3.Fair.Reef
