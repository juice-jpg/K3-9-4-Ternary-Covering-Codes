import MosaicReject31
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
namespace Marks
theorem ruled8q0 (h:Layer view8) : Verified Empty pile8Row0 := (Verified.cut (Verified.cut (Verified.leaf (b:=1089) (c:=732) (d:=355) (reject5210254480 h)) (Verified.leaf (b:=1089) (c:=732) (d:=679) (reject5210254804 h))) (Verified.cut (Verified.leaf (b:=1089) (c:=732) (d:=2167) (reject5210256292 h)) (Verified.cut (Verified.leaf (b:=1092) (c:=730) (d:=361) (reject5224599019 h)) (Verified.leaf (b:=1092) (c:=730) (d:=721) (reject5224599379 h)))))
theorem sweep8 (h:Layer view8): Verified Empty pile8 :=(ruled8q0 h)
#print axioms sweep8
end Marks
end K3.Fair.Reef
