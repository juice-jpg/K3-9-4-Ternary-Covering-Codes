import FjordRegion000
import FjordRegion001
import FjordRegion002
import FjordRegion003
import FjordRegion004
import FjordRegion005
import FjordRegion006
import FjordRegion007
import FjordRegion008
import FjordRegion009
import FjordRegion010
import FjordRegion011
import FjordRegion012
import FjordRegion013
import FjordRegion014
import FjordRegion015
import FjordRegion016
import FjordRegion017
import FjordRegion018
import FjordRegion019
import FjordRegion020
import FjordRegion021
import FjordRegion022
import FjordRegion023
import FjordRegion024
import FjordRegion025
import FjordRegion026
import FjordRegion027
import FjordRegion028
import FjordRegion029
import FjordRegion030
import FjordRegion031
import FjordRegion032
import FjordRegion033
import FjordRegion034
import FjordRegion035
import FjordRegion036
import FjordRegion037
import FjordRegion038
import FjordRegion039
import FjordRegion040
import FjordRegion041
import FjordRegion042
import FjordRegion043
import FjordRegion044
import FjordRegion045
import FjordRegion046
import FjordRegion047
import FjordRegion048
import FjordRegion049
import FjordRegion050
import FjordRegion051
import FjordRegion052
import FjordRegion053
import FjordRegion054
import FjordRegion055
import FjordRegion056
import FjordRegion057
import FjordRegion058
import FjordRegion059
import FjordRegion060
import FjordRegion061
import FjordRegion062
import FjordRegion063
import FjordRegion064
import FjordRegion065
import FjordRegion066
import FjordRegion067
import FjordRegion068
import FjordRegion069
import FjordRegion070
import FjordRegion071
import FjordRegion072
import FjordRegion073
import FjordRegion074
import FjordRegion075
import FjordRegion076
import FjordRegion077
import FjordRegion078
import FjordRegion079
import FjordRegion080
import FjordRegion081
import FjordRegion082
import FjordRegion083
import FjordRegion084
import FjordRegion085
import FjordRegion086
import FjordRegion087
import FjordRegion088
import FjordRegion089
import FjordRegion090
import FjordCatalog
import IceFinish
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 280000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
theorem allProved : Strip portal chart 0 2893:=
  (joinBook (joinBook (joinBook (joinBook (joinBook (joinBook region0 region1) (joinBook region2 (joinBook region3 region4))) (joinBook (joinBook region5 (joinBook region6 region7)) (joinBook region8 (joinBook region9 region10)))) (joinBook (joinBook (joinBook region11 region12) (joinBook region13 (joinBook region14 region15))) (joinBook (joinBook region16 (joinBook region17 region18)) (joinBook region19 (joinBook region20 region21))))) (joinBook (joinBook (joinBook (joinBook region22 region23) (joinBook region24 (joinBook region25 region26))) (joinBook (joinBook region27 (joinBook region28 region29)) (joinBook region30 (joinBook region31 region32)))) (joinBook (joinBook (joinBook region33 (joinBook region34 region35)) (joinBook region36 (joinBook region37 region38))) (joinBook (joinBook region39 (joinBook region40 region41)) (joinBook region42 (joinBook region43 region44)))))) (joinBook (joinBook (joinBook (joinBook (joinBook region45 region46) (joinBook region47 (joinBook region48 region49))) (joinBook (joinBook region50 (joinBook region51 region52)) (joinBook region53 (joinBook region54 region55)))) (joinBook (joinBook (joinBook region56 (joinBook region57 region58)) (joinBook region59 (joinBook region60 region61))) (joinBook (joinBook region62 (joinBook region63 region64)) (joinBook region65 (joinBook region66 region67))))) (joinBook (joinBook (joinBook (joinBook region68 region69) (joinBook region70 (joinBook region71 region72))) (joinBook (joinBook region73 (joinBook region74 region75)) (joinBook region76 (joinBook region77 region78)))) (joinBook (joinBook (joinBook region79 (joinBook region80 region81)) (joinBook region82 (joinBook region83 region84))) (joinBook (joinBook region85 (joinBook region86 region87)) (joinBook region88 (joinBook region89 region90)))))))
theorem fourthRow {A:Family} {x:Nat} {M L:List Nat} (h:A.ok x M L):
    ∃i y,i<2893 ∧ Obstacle A (liftTag (portal i)) (chart i) y:=
  stripAll allProved (narrowShelf h)
theorem mixFourth {x:Nat} {M L:List Nat} (h:Mix x M L):
    ∃i y,i<2893 ∧ Obstacle allMix (liftTag (portal i)) (chart i) y:=
  fourthRow (A:=allMix) h
#print axioms allProved
#print axioms fourthRow
#print axioms mixFourth

end K3.IceCap
