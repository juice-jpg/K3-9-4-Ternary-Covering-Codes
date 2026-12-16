import MosaicLogic
import MosaicPrint0
import MosaicPrint1
import MosaicPrint2
import MosaicPrint3
import MosaicPrint4
import MosaicPrint5
import MosaicPrint6
import MosaicPrint7
import MosaicPrint8
import MosaicPrint9
import MosaicPrint10
import MosaicPrint11
import MosaicPrint12
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem list12 : Listed view12 [openBank]:=ends imprint12 (by decide +kernel)
theorem list11 : Listed view11 [pile11,openBank] :=cover imprint11 list12 (by decide +kernel)
theorem list10 : Listed view10 [pile10,pile11,openBank] :=cover imprint10 list11 (by decide +kernel)
theorem list9 : Listed view9 [pile9,pile10,pile11,openBank] :=cover imprint9 list10 (by decide +kernel)
theorem list8 : Listed view8 [pile8,pile9,pile10,pile11,openBank] :=cover imprint8 list9 (by decide +kernel)
theorem list7 : Listed view7 [pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint7 list8 (by decide +kernel)
theorem list6 : Listed view6 [pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint6 list7 (by decide +kernel)
theorem list5 : Listed view5 [pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint5 list6 (by decide +kernel)
theorem list4 : Listed view4 [pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint4 list5 (by decide +kernel)
theorem list3 : Listed view3 [pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint3 list4 (by decide +kernel)
theorem list2 : Listed view2 [pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint2 list3 (by decide +kernel)
theorem list1 : Listed view1 [pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint1 list2 (by decide +kernel)
theorem list0 : Listed view0 [pile0,pile1,pile2,pile3,pile4,pile5,pile6,pile7,pile8,pile9,pile10,pile11,openBank] :=cover imprint0 list1 (by decide +kernel)
#print axioms list0
end Marks
end K3.Fair.Reef
