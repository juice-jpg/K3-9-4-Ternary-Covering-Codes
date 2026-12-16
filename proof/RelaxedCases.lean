import RelaxedTriples
import RelaxedPairs
import RelaxedP3
import RelaxedP4
import RelaxedP5
import RelaxedP6
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 420000000
namespace K3.Fair.Relaxed
def parts : List (List Nat) := [[0,0,0],[0,0,243],[0,0,324],[0,0,351],[0,0,360],[0,0,363],[0,0,364],[0,243,81],[0,243,108],[0,243,117],[0,243,120],[0,243,121],[0,243,486],[0,243,567],[0,243,594],[0,243,603],[0,243,606],[0,243,607],[0,324,36],[0,324,39],[0,324,40],[0,324,270],[0,324,279],[0,324,282],[0,324,283],[0,324,513],[0,324,522],[0,324,525],[0,324,526],[0,324,648],[0,324,675],[0,324,684],[0,324,687],[0,324,688],[0,351,13],[0,351,255],[0,351,256],[0,351,498],[0,351,499],[0,351,576],[0,351,579],[0,351,580],[0,351,657],[0,351,660],[0,351,661],[0,351,702],[0,351,711],[0,351,714],[0,351,715],[0,360,328],[0,360,571],[0,360,652],[0,360,678],[0,360,679],[0,360,705],[0,360,706],[0,360,720],[0,360,723],[0,360,724],[0,363,712],[0,363,721],[0,363,726],[0,363,727],[0,364,728]]
theorem sweep : OldSixBill.visit (sample parts) 6 OldSixBill.colors []=true:=by decide +kernel
theorem doneAll : Eliminated parts :=
  Eliminated.cons emptyM0 (
  Eliminated.cons emptyM243 (
  Eliminated.cons emptyM324 (
  Eliminated.cons emptyM351 (
  Eliminated.cons emptyM360 (
  Eliminated.cons emptyM363 (
  Eliminated.cons emptyM364 (
  Eliminated.cons emptyM177228 (
  Eliminated.cons emptyM177255 (
  Eliminated.cons emptyM177264 (
  Eliminated.cons emptyM177267 (
  Eliminated.cons emptyM177268 (
  Eliminated.cons emptyM177633 (
  Eliminated.cons emptyM177714 (
  Eliminated.cons emptyM177741 (
  Eliminated.cons emptyM177750 (
  Eliminated.cons emptyM177753 (
  Eliminated.cons emptyM177754 (
  Eliminated.cons emptyM236232 (
  Eliminated.cons emptyM236235 (
  Eliminated.cons emptyM236236 (
  Eliminated.cons emptyM236466 (
  Eliminated.cons emptyM236475 (
  Eliminated.cons emptyM236478 (
  Eliminated.cons emptyM236479 (
  Eliminated.cons emptyM236709 (
  Eliminated.cons emptyM236718 (
  Eliminated.cons emptyM236721 (
  Eliminated.cons emptyM236722 (
  Eliminated.cons emptyM236844 (
  Eliminated.cons emptyM236871 (
  Eliminated.cons emptyM236880 (
  Eliminated.cons emptyM236883 (
  Eliminated.cons emptyM236884 (
  Eliminated.cons emptyM255892 (
  Eliminated.cons emptyM256134 (
  Eliminated.cons emptyM256135 (
  Eliminated.cons emptyM256377 (
  Eliminated.cons emptyM256378 (
  Eliminated.cons emptyM256455 (
  Eliminated.cons emptyM256458 (
  Eliminated.cons emptyM256459 (
  Eliminated.cons emptyM256536 (
  Eliminated.cons emptyM256539 (
  Eliminated.cons emptyM256540 (
  Eliminated.cons emptyM256581 (
  Eliminated.cons emptyM256590 (
  Eliminated.cons emptyM256593 (
  Eliminated.cons emptyM256594 (
  Eliminated.cons emptyM262768 (
  Eliminated.cons emptyM263011 (
  Eliminated.cons emptyM263092 (
  Eliminated.cons emptyM263118 (
  Eliminated.cons emptyM263119 (
  Eliminated.cons emptyM263145 (
  Eliminated.cons emptyM263146 (
  Eliminated.cons emptyM263160 (
  Eliminated.cons emptyM263163 (
  Eliminated.cons emptyM263164 (
  Eliminated.cons emptyM265339 (
  Eliminated.cons emptyM265348 (
  Eliminated.cons emptyM265353 (
  Eliminated.cons emptyM265354 (
  Eliminated.cons emptyM266084 (
  Eliminated.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem noThree {H M U: List Nat} (B:OldCut.Can H M U) (w:Quota H M)
     (hi:H.length=3) (mi:M.length=4) (lo:U.length=7) : False:=
   forbidden sweep doneAll B w hi mi lo
#print axioms noThree
#check noThree
namespace Pair
theorem allDistances : Eliminated pairs :=
  Eliminated.cons emptyP0 (
  Eliminated.cons emptyP243 (
  Eliminated.cons emptyP324 (
  Eliminated.cons emptyP351 (
  Eliminated.cons emptyP360 (
  Eliminated.cons emptyP363 (
  Eliminated.cons emptyP364 (
  Eliminated.nil)))))))

end Pair
theorem noTwo {H M U: List Nat} (B:OldCut.Can H M U) (w:Quota H M)
     (hi:H.length=2) (mi:M.length=8) (lo:U.length=4) : False:=
   Pair.forbidden Pair.sweep Pair.allDistances B w hi mi lo
#print axioms noTwo
#check noTwo
end K3.Fair.Relaxed
