import MosaicEnter
import MosaicLists
import MosaicSweep0
import MosaicSweep1
import MosaicSweep2
import MosaicSweep3
import MosaicSweep4
import MosaicSweep5
import MosaicSweep6
import MosaicSweep7
import MosaicSweep8
import MosaicSweep9
import MosaicSweep10
import MosaicSweep11
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem ink0 : Layer view0:=line chain0 list0
theorem chain1: Chain [pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain0 (sweep0 ink0)
theorem ink1 : Layer view1:=line chain1 list1
theorem chain2: Chain [pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain1 (sweep1 ink1)
theorem ink2 : Layer view2:=line chain2 list2
theorem chain3: Chain [pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain2 (sweep2 ink2)
theorem ink3 : Layer view3:=line chain3 list3
theorem chain4: Chain [pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain3 (sweep3 ink3)
theorem ink4 : Layer view4:=line chain4 list4
theorem chain5: Chain [pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain4 (sweep4 ink4)
theorem ink5 : Layer view5:=line chain5 list5
theorem chain6: Chain [pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain5 (sweep5 ink5)
theorem ink6 : Layer view6:=line chain6 list6
theorem chain7: Chain [pile7,pile8,pile9,pile10,pile11,openBank] :=leave chain6 (sweep6 ink6)
theorem ink7 : Layer view7:=line chain7 list7
theorem chain8: Chain [pile8,pile9,pile10,pile11,openBank] :=leave chain7 (sweep7 ink7)
theorem ink8 : Layer view8:=line chain8 list8
theorem chain9: Chain [pile9,pile10,pile11,openBank] :=leave chain8 (sweep8 ink8)
theorem ink9 : Layer view9:=line chain9 list9
theorem chain10: Chain [pile10,pile11,openBank] :=leave chain9 (sweep9 ink9)
theorem ink10 : Layer view10:=line chain10 list10
theorem chain11: Chain [pile11,openBank] :=leave chain10 (sweep10 ink10)
theorem ink11 : Layer view11:=line chain11 list11
theorem chain12: Chain [openBank] :=leave chain11 (sweep11 ink11)
theorem fresh : Stage openBank:=alone chain12
theorem ink12 : Layer view12:=line chain12 list12
#print axioms fresh
#print axioms ink12
end Marks
end K3.Fair.Reef
