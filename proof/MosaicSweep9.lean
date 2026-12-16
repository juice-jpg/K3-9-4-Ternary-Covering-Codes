import MosaicReject32
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem ruled9q0 (h:Layer view9) : Verified Empty pile9Row0 := (Verified.cut (Verified.cut (Verified.cut (Verified.leaf (b:=1089) (c:=732) (d:=2059) (reject5210256184 h)) (Verified.leaf (b:=1089) (c:=732) (d:=2140) (reject5210256265 h))) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=604) (reject5224599262 h)) (Verified.leaf (b:=1092) (c:=730) (d:=685) (reject5224599343 h)))) (Verified.cut (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=712) (reject5224599370 h)) (Verified.leaf (b:=1092) (c:=730) (d:=1440) (reject5224600098 h))) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=1449) (reject5224600107 h)) (Verified.leaf (b:=1092) (c:=1810) (d:=1476) (reject5226962094 h)))))
theorem sweep9 (h:Layer view9): Verified Empty pile9 :=(ruled9q0 h)
#print axioms sweep9
end Marks
end K3.Fair.Reef
