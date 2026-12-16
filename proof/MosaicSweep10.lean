import MosaicReject33
import MosaicReject34
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem ruled10q0 (h:Layer view10) : Verified Empty pile10Row0 := (Verified.cut (Verified.cut (Verified.cut (Verified.leaf (b:=1089) (c:=732) (d:=2184) (reject5210256309 h)) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=688) (reject5224599346 h)) (Verified.leaf (b:=1092) (c:=730) (d:=715) (reject5224599373 h)))) (Verified.cut (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=724) (reject5224599382 h)) (Verified.leaf (b:=1092) (c:=730) (d:=1443) (reject5224600101 h))) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=1452) (reject5224600110 h)) (Verified.leaf (b:=1092) (c:=730) (d:=1820) (reject5224600478 h))))) (Verified.cut (Verified.cut (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=2063) (reject5224600721 h)) (Verified.leaf (b:=1092) (c:=730) (d:=2144) (reject5224600802 h))) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=2171) (reject5224600829 h)) (Verified.leaf (b:=1092) (c:=730) (d:=2180) (reject5224600838 h)))) (Verified.cut (Verified.cut (Verified.leaf (b:=1092) (c:=1944) (d:=1171) (reject5227254847 h)) (Verified.leaf (b:=1092) (c:=1944) (d:=1198) (reject5227254874 h))) (Verified.cut (Verified.leaf (b:=1092) (c:=1944) (d:=1207) (reject5227254883 h)) (Verified.leaf (b:=1092) (c:=1944) (d:=1212) (reject5227254888 h))))))
theorem sweep10 (h:Layer view10): Verified Empty pile10 :=(ruled10q0 h)
#print axioms sweep10
end Marks
end K3.Fair.Reef
