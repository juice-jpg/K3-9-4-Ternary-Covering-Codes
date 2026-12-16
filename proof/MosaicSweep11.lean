import MosaicReject35
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem ruled11q0 (h:Layer view11) : Verified Empty pile11Row0 := (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=607) (reject5224599265 h)) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=727) (reject5224599385 h)) (Verified.leaf (b:=1092) (c:=730) (d:=1455) (reject5224600113 h))))
theorem sweep11 (h:Layer view11): Verified Empty pile11 :=(ruled11q0 h)
#print axioms sweep11
end Marks
end K3.Fair.Reef
