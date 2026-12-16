import IceBasisA
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1500000
namespace K3.Walrus
open K3.Packet K3.Tide
def rotate (u q p:Nat):Nat:=
 let r:=Nat.mul 24 u
 let a:=Nat.land p (tape u q)
 let b:=Nat.land (Nat.shiftRight p r) (tape u q)
 let c:=Nat.land (Nat.shiftRight p (Nat.mul 2 r)) (tape u q)
 Nat.add (Nat.add b c) (Nat.add (Nat.shiftLeft (Nat.add c a) r) (Nat.shiftLeft (Nat.add a b) (Nat.mul 2 r)))
theorem rotated (u q p:Nat):rotate u q p=spin u q p:=by
  have a:slice u q 0 p=p &&& tape u q:=by simp [slice]
  have b:slice u q 1 p=(p >>> (24*u)) &&& tape u q:=by simp [slice]
  have c:slice u q 2 p=(p >>> (2*(24*u))) &&& tape u q:=by
    have r:24*(2*u)=2*(24*u):=by omega
    rw [slice,r]
  change (((p >>> (24*u)) &&& tape u q)+((p >>> (2*(24*u))) &&& tape u q))+
    (((((p >>> (2*(24*u))) &&& tape u q)+(p &&& tape u q)) <<< (24*u))+
    (((p &&& tape u q)+((p >>> (24*u)) &&& tape u q)) <<< (2*(24*u))))=_
  rw [←a,←b,←c,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul,Nat.add_mul]
  have x:pp 0=1:=rfl
  have k (i:Nat):pp i=2^(24*i):=by rw [pp,Nat.shiftLeft_eq,Nat.one_mul]
  change _=slice u q 1 p*pp (0*u)+slice u q 2 p*pp (0*u)+
    (slice u q 2 p*pp (1*u)+slice u q 0 p*pp (1*u))+
    (slice u q 0 p*pp (2*u)+slice u q 1 p*pp (2*u))
  have r:2*(24*u)=24*(2*u):=by omega
  rw [Nat.zero_mul,x,Nat.mul_one,Nat.mul_one,Nat.one_mul,k,k,r,← Nat.add_assoc (slice u q 1 p + slice u q 2 p)]
def v0x0 (p:Nat):Nat:=p
def v0x1 (p:Nat):Nat:=p
def v0x2 (p:Nat):Nat:=p
def v0x3 (p:Nat):Nat:=p
def v0x4 (p:Nat):Nat:=p
def v1x0 (p:Nat):Nat:=p
def v1x1 (p:Nat):Nat:=Nat.add (v0x1 p) (rotate 1 729 (v0x0 p))
def v1x2 (p:Nat):Nat:=Nat.add (v0x2 p) (rotate 1 729 (v0x1 p))
def v1x3 (p:Nat):Nat:=Nat.add (v0x3 p) (rotate 1 729 (v0x2 p))
def v1x4 (p:Nat):Nat:=Nat.add (v0x4 p) (rotate 1 729 (v0x3 p))
def v2x0 (p:Nat):Nat:=p
def v2x1 (p:Nat):Nat:=Nat.add (v1x1 p) (rotate 3 243 (v1x0 p))
def v2x2 (p:Nat):Nat:=Nat.add (v1x2 p) (rotate 3 243 (v1x1 p))
def v2x3 (p:Nat):Nat:=Nat.add (v1x3 p) (rotate 3 243 (v1x2 p))
def v2x4 (p:Nat):Nat:=Nat.add (v1x4 p) (rotate 3 243 (v1x3 p))
def v3x0 (p:Nat):Nat:=p
def v3x1 (p:Nat):Nat:=Nat.add (v2x1 p) (rotate 9 81 (v2x0 p))
def v3x2 (p:Nat):Nat:=Nat.add (v2x2 p) (rotate 9 81 (v2x1 p))
def v3x3 (p:Nat):Nat:=Nat.add (v2x3 p) (rotate 9 81 (v2x2 p))
def v3x4 (p:Nat):Nat:=Nat.add (v2x4 p) (rotate 9 81 (v2x3 p))
def v4x0 (p:Nat):Nat:=p
def v4x1 (p:Nat):Nat:=Nat.add (v3x1 p) (rotate 27 27 (v3x0 p))
def v4x2 (p:Nat):Nat:=Nat.add (v3x2 p) (rotate 27 27 (v3x1 p))
def v4x3 (p:Nat):Nat:=Nat.add (v3x3 p) (rotate 27 27 (v3x2 p))
def v4x4 (p:Nat):Nat:=Nat.add (v3x4 p) (rotate 27 27 (v3x3 p))
def v5x0 (p:Nat):Nat:=p
def v5x1 (p:Nat):Nat:=Nat.add (v4x1 p) (rotate 81 9 (v4x0 p))
def v5x2 (p:Nat):Nat:=Nat.add (v4x2 p) (rotate 81 9 (v4x1 p))
def v5x3 (p:Nat):Nat:=Nat.add (v4x3 p) (rotate 81 9 (v4x2 p))
def v5x4 (p:Nat):Nat:=Nat.add (v4x4 p) (rotate 81 9 (v4x3 p))
def v6x0 (p:Nat):Nat:=p
def v6x1 (p:Nat):Nat:=Nat.add (v5x1 p) (rotate 243 3 (v5x0 p))
def v6x2 (p:Nat):Nat:=Nat.add (v5x2 p) (rotate 243 3 (v5x1 p))
def v6x3 (p:Nat):Nat:=Nat.add (v5x3 p) (rotate 243 3 (v5x2 p))
def v6x4 (p:Nat):Nat:=Nat.add (v5x4 p) (rotate 243 3 (v5x3 p))
def v7x0 (p:Nat):Nat:=p
def v7x1 (p:Nat):Nat:=Nat.add (v6x1 p) (rotate 729 1 (v6x0 p))
def v7x2 (p:Nat):Nat:=Nat.add (v6x2 p) (rotate 729 1 (v6x1 p))
def v7x3 (p:Nat):Nat:=Nat.add (v6x3 p) (rotate 729 1 (v6x2 p))
def v7x4 (p:Nat):Nat:=Nat.add (v6x4 p) (rotate 729 1 (v6x3 p))
theorem v0x0_spec (p:Nat):v0x0 p=wave 7 p 0 0:=by
  rw [v0x0,wave]
theorem v0x1_spec (p:Nat):v0x1 p=wave 7 p 0 1:=by
  rw [v0x1,wave]
theorem v0x2_spec (p:Nat):v0x2 p=wave 7 p 0 2:=by
  rw [v0x2,wave]
theorem v0x3_spec (p:Nat):v0x3 p=wave 7 p 0 3:=by
  rw [v0x3,wave]
theorem v0x4_spec (p:Nat):v0x4 p=wave 7 p 0 4:=by
  rw [v0x4,wave]
theorem v1x0_spec (p:Nat):v1x0 p=wave 7 p 1 0:=by
  rw [v1x0,wave]
theorem v1x1_spec (p:Nat):v1x1 p=wave 7 p 1 1:=by
  rw [v1x1,wave,rotated,v0x1_spec,v0x0_spec]
  rfl
theorem v1x2_spec (p:Nat):v1x2 p=wave 7 p 1 2:=by
  rw [v1x2,wave,rotated,v0x2_spec,v0x1_spec]
  rfl
theorem v1x3_spec (p:Nat):v1x3 p=wave 7 p 1 3:=by
  rw [v1x3,wave,rotated,v0x3_spec,v0x2_spec]
  rfl
theorem v1x4_spec (p:Nat):v1x4 p=wave 7 p 1 4:=by
  rw [v1x4,wave,rotated,v0x4_spec,v0x3_spec]
  rfl
theorem v2x0_spec (p:Nat):v2x0 p=wave 7 p 2 0:=by
  rw [v2x0,wave]
theorem v2x1_spec (p:Nat):v2x1 p=wave 7 p 2 1:=by
  rw [v2x1,wave,rotated,v1x1_spec,v1x0_spec]
  rfl
theorem v2x2_spec (p:Nat):v2x2 p=wave 7 p 2 2:=by
  rw [v2x2,wave,rotated,v1x2_spec,v1x1_spec]
  rfl
theorem v2x3_spec (p:Nat):v2x3 p=wave 7 p 2 3:=by
  rw [v2x3,wave,rotated,v1x3_spec,v1x2_spec]
  rfl
theorem v2x4_spec (p:Nat):v2x4 p=wave 7 p 2 4:=by
  rw [v2x4,wave,rotated,v1x4_spec,v1x3_spec]
  rfl
theorem v3x0_spec (p:Nat):v3x0 p=wave 7 p 3 0:=by
  rw [v3x0,wave]
theorem v3x1_spec (p:Nat):v3x1 p=wave 7 p 3 1:=by
  rw [v3x1,wave,rotated,v2x1_spec,v2x0_spec]
  rfl
theorem v3x2_spec (p:Nat):v3x2 p=wave 7 p 3 2:=by
  rw [v3x2,wave,rotated,v2x2_spec,v2x1_spec]
  rfl
theorem v3x3_spec (p:Nat):v3x3 p=wave 7 p 3 3:=by
  rw [v3x3,wave,rotated,v2x3_spec,v2x2_spec]
  rfl
theorem v3x4_spec (p:Nat):v3x4 p=wave 7 p 3 4:=by
  rw [v3x4,wave,rotated,v2x4_spec,v2x3_spec]
  rfl
theorem v4x0_spec (p:Nat):v4x0 p=wave 7 p 4 0:=by
  rw [v4x0,wave]
theorem v4x1_spec (p:Nat):v4x1 p=wave 7 p 4 1:=by
  rw [v4x1,wave,rotated,v3x1_spec,v3x0_spec]
  rfl
theorem v4x2_spec (p:Nat):v4x2 p=wave 7 p 4 2:=by
  rw [v4x2,wave,rotated,v3x2_spec,v3x1_spec]
  rfl
theorem v4x3_spec (p:Nat):v4x3 p=wave 7 p 4 3:=by
  rw [v4x3,wave,rotated,v3x3_spec,v3x2_spec]
  rfl
theorem v4x4_spec (p:Nat):v4x4 p=wave 7 p 4 4:=by
  rw [v4x4,wave,rotated,v3x4_spec,v3x3_spec]
  rfl
theorem v5x0_spec (p:Nat):v5x0 p=wave 7 p 5 0:=by
  rw [v5x0,wave]
theorem v5x1_spec (p:Nat):v5x1 p=wave 7 p 5 1:=by
  rw [v5x1,wave,rotated,v4x1_spec,v4x0_spec]
  rfl
theorem v5x2_spec (p:Nat):v5x2 p=wave 7 p 5 2:=by
  rw [v5x2,wave,rotated,v4x2_spec,v4x1_spec]
  rfl
theorem v5x3_spec (p:Nat):v5x3 p=wave 7 p 5 3:=by
  rw [v5x3,wave,rotated,v4x3_spec,v4x2_spec]
  rfl
theorem v5x4_spec (p:Nat):v5x4 p=wave 7 p 5 4:=by
  rw [v5x4,wave,rotated,v4x4_spec,v4x3_spec]
  rfl
theorem v6x0_spec (p:Nat):v6x0 p=wave 7 p 6 0:=by
  rw [v6x0,wave]
theorem v6x1_spec (p:Nat):v6x1 p=wave 7 p 6 1:=by
  rw [v6x1,wave,rotated,v5x1_spec,v5x0_spec]
  rfl
theorem v6x2_spec (p:Nat):v6x2 p=wave 7 p 6 2:=by
  rw [v6x2,wave,rotated,v5x2_spec,v5x1_spec]
  rfl
theorem v6x3_spec (p:Nat):v6x3 p=wave 7 p 6 3:=by
  rw [v6x3,wave,rotated,v5x3_spec,v5x2_spec]
  rfl
theorem v6x4_spec (p:Nat):v6x4 p=wave 7 p 6 4:=by
  rw [v6x4,wave,rotated,v5x4_spec,v5x3_spec]
  rfl
theorem v7x0_spec (p:Nat):v7x0 p=wave 7 p 7 0:=by
  rw [v7x0,wave]
theorem v7x1_spec (p:Nat):v7x1 p=wave 7 p 7 1:=by
  rw [v7x1,wave,rotated,v6x1_spec,v6x0_spec]
  rfl
theorem v7x2_spec (p:Nat):v7x2 p=wave 7 p 7 2:=by
  rw [v7x2,wave,rotated,v6x2_spec,v6x1_spec]
  rfl
theorem v7x3_spec (p:Nat):v7x3 p=wave 7 p 7 3:=by
  rw [v7x3,wave,rotated,v6x3_spec,v6x2_spec]
  rfl
theorem v7x4_spec (p:Nat):v7x4 p=wave 7 p 7 4:=by
  rw [v7x4,wave,rotated,v6x4_spec,v6x3_spec]
  rfl

#print axioms v7x3_spec
end K3.Walrus
