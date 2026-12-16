import CobaltJoin0
import CobaltJoin1
import CobaltJoin2
import CobaltJoin3
import CobaltJoin4
import CobaltJoin5
import CobaltJoin6
import CobaltTurn1071
import CobaltTurn1202
import CobaltTurn1206
import CobaltTurn1208
import CobaltTurn1212
import CobaltTurn1215
import CobaltTurn1216
import CobaltTurn1217
import CobaltTurn1218
import CobaltTurn1219
import CobaltTurn1220
import CobaltTurn1388
import CobaltTurn1407
import CobaltTurn1411
import CobaltTurn1412
import CobaltTurn1414
import CobaltTurn1427
import CobaltTurn1429
import MosaicEnd
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem routes : Verified (fun q=>route q=true) openBank := (Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.cut routes0 routes1) (Verified.cut routes2 (Verified.cut routes3 routes4))) (Verified.cut (Verified.cut routes5 routes6) (Verified.cut routes7 (Verified.cut routes8 routes9)))) (Verified.cut (Verified.cut (Verified.cut routes10 routes11) (Verified.cut routes12 (Verified.cut routes13 routes14))) (Verified.cut (Verified.cut routes15 routes16) (Verified.cut routes17 (Verified.cut routes18 routes19))))) (Verified.cut (Verified.cut (Verified.cut (Verified.cut routes20 routes21) (Verified.cut routes22 (Verified.cut routes23 routes24))) (Verified.cut (Verified.cut routes25 routes26) (Verified.cut routes27 (Verified.cut routes28 routes29)))) (Verified.cut (Verified.cut (Verified.cut routes30 routes31) (Verified.cut routes32 (Verified.cut routes33 routes34))) (Verified.cut (Verified.cut routes35 routes36) (Verified.cut routes37 (Verified.cut routes38 routes39))))))
theorem uniformNo : Verified Empty uniform := (Verified.cut (Verified.cut (Verified.cut (Verified.cut (Verified.leaf (b:=1080) (c:=741) (d:=2184) (cobalt1206 ink12)) (Verified.leaf (b:=1080) (c:=984) (d:=1698) (cobalt1212 ink12))) (Verified.cut (Verified.leaf (b:=1080) (c:=984) (d:=2184) (cobalt1215 ink12)) (Verified.leaf (b:=1080) (c:=1470) (d:=1455) (cobalt1208 ink12)))) (Verified.cut (Verified.cut (Verified.leaf (b:=1080) (c:=1470) (d:=2181) (cobalt1071 ink12)) (Verified.leaf (b:=1080) (c:=1713) (d:=726) (cobalt1216 ink12))) (Verified.cut (Verified.leaf (b:=1080) (c:=1713) (d:=1428) (cobalt1202 ink12)) (Verified.cut (Verified.leaf (b:=1080) (c:=1713) (d:=1455) (cobalt1217 ink12)) (Verified.leaf (b:=1080) (c:=1956) (d:=240) (cobalt1218 ink12)))))) (Verified.cut (Verified.cut (Verified.cut (Verified.leaf (b:=1080) (c:=1956) (d:=969) (cobalt1219 ink12)) (Verified.leaf (b:=1080) (c:=1956) (d:=1212) (cobalt1220 ink12))) (Verified.cut (Verified.leaf (b:=1089) (c:=975) (d:=1698) (cobalt1407 ink12)) (Verified.leaf (b:=1089) (c:=1704) (d:=1446) (cobalt1388 ink12)))) (Verified.cut (Verified.cut (Verified.leaf (b:=1089) (c:=1704) (d:=1455) (cobalt1411 ink12)) (Verified.leaf (b:=1089) (c:=1704) (d:=2184) (cobalt1412 ink12))) (Verified.cut (Verified.leaf (b:=1089) (c:=1947) (d:=1212) (cobalt1414 ink12)) (Verified.cut (Verified.leaf (b:=1089) (c:=2028) (d:=1212) (cobalt1427 ink12)) (Verified.leaf (b:=1089) (c:=2109) (d:=1860) (cobalt1429 ink12)))))))

theorem filtered : Verified (fun q=>lock q→Empty q) openBank:=by
  intro q h f
  have t:=routes q h
  simp only [route,Bool.or_eq_true,Bool.and_eq_true] at t
  exact uniformNo q (t.resolve_right fun g=>notLock g.1 f)
theorem noneFour {q:OldSheet.Quad}(g:Risk q):¬lock q:=unlocked fresh filtered g
theorem cleared : Stage clearance:=by
  intro p q s h z
  obtain ⟨u,r,f,t⟩:=fresh s h z
  have e:=routes u t
  simp only [route,Bool.or_eq_true,Bool.and_eq_true] at e
  exact ⟨u,r,f,(e.resolve_left fun k=>uniformNo u k r).2⟩
#print axioms routes
#print axioms uniformNo
#print axioms noneFour
#print axioms cleared
end Marks
end K3.Fair.Reef
