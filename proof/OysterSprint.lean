import OysterSpeed
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
namespace Direct
def cut (u v:Nat):=Nat.xor u (Nat.land u v)
def base (t z:Nat):=Nat.land (Nat.shiftRight t (Nat.mul z 512)) 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095
def width (z:Nat):=Nat.land (Nat.shiftRight digits (Nat.mul 4 z)) 15
def layer (d:Nat):=base levels d
def sheet (a b n m:Nat):=Nat.lor (base a (Nat.land m 15))
  (base b (Nat.land (Nat.shiftRight m 4) (Nat.sub (Nat.pow 2 n) 1)))
def row (x:Nat):=Nat.mul (Nat.land (Nat.mul x 1329268561842100995614854876896460801)
    340287559297026369749534115703797383169) 511
def sq (x:Nat):=Nat.land (row x) (Nat.mul x 340287559297026369749534115703797383169)
def go (r:Gauge)(x:Nat):Gauge:=
  ⟨Nat.lor r.a x,Nat.lor r.b (Nat.land r.a x),Nat.lor r.c (Nat.land r.b x),
   Nat.lor r.d (Nat.land r.c x),Nat.lor r.co (sq x),Nat.lor r.twice (Nat.land r.co (sq x)),
   Nat.lor r.broken (Nat.xor x (Nat.shiftRight x 1))⟩
def duties (r:Gauge):=Nat.land surface (Nat.lor (cut (row (Nat.land r.b 511)) r.co)
     (cut (row (Nat.land r.c 511)) r.twice))
def gate (u i:Nat):=
  let f:=Nat.land (Nat.shiftRight u (Nat.mul 16 i)) 511
  if f==0 then 0 else Nat.land (base strands i) (sheet fillLo fillHi 5 f)
def gates (u:Nat):=(Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (gate u 0) (gate u 1)) (gate u 2)) (gate u 3)) (gate u 4)) (gate u 5)) (gate u 6)) (gate u 7)) (gate u 8))
def index (z:Nat):=
  let u:=Nat.xor z (Nat.land z (Nat.sub z 1))
  let k:=Nat.land (Nat.shiftRight (Nat.mul cycleBits u) 511) 511
  Nat.land (Nat.shiftRight jumps (Nat.mul 9 k)) 511
def options (r:Gauge)(n t d z:Nat):=
  let rules:=Nat.lor (Nat.lor (sheet barLo barHi 5 r.d) (sheet fillLo fillHi 5 (must r n)))
    (sheet fallLo fallHi 4 (cut 255 r.broken))
  let initial:=cut (Nat.lor (Nat.land (layer d) (Nat.sub (Nat.pow 2 (Nat.add z 1)) 1)) (layer (Nat.sub d 1)))
    (layer (low n t))
  let p:=cut initial rules
  if p==0 then 0 else
  let u:=duties r
  if u==0 then p else cut p (gates u)
theorem standard (r:Gauge)(n t d z x:Nat):options r n t d z=offer r n t d z ∧ index x=pick x ∧ go r x=r.advance x:=
 ⟨rfl,rfl,rfl⟩
end Direct
def forceNat (x:Nat)(f:Nat→Bool):Bool:=
  Nat.casesOn (motive:=fun _=>Bool) x (f 0) (fun i=>f (Nat.succ i))
@[simp] theorem force_ok (x:Nat)(f:Nat→Bool):forceNat x f=f x:=by cases x <;> rfl
noncomputable def scan (f:Nat→Bool)(n:Nat):Nat→Bool:=
  Nat.rec (motive:=fun _ => Nat→Bool) (fun z=>z==0)
  (fun _ go u=>forceNat u fun z=> if z==0 then true else
    forceNat (Direct.index z) fun x=>f x && go (Nat.xor z (Nat.pow 2 x))) n
noncomputable def sprint (f:Nat→Bool)(m:Nat):Gauge→Nat→Nat→Nat→Nat→Bool:=
  Nat.rec (motive:=fun _=>Gauge→Nat→Nat→Nat→Nat→Bool)
  (fun _ _ _ _ p=>f p)
  (fun n go r t d z p=>forceNat t fun q=>
    if q==0 then f (p*512^(n+1))
    else let v:=r;scan (fun x=>go (Direct.go v x) (Nat.sub q (Direct.width x)) (cap x) (last x) (p*512+x))
      512 (Direct.options v (Nat.succ n) q d z)) m
theorem scanEq (f:Nat→Bool)(n:Nat):scan f n=each f n:=by
  induction n with
  | zero=>funext z;rw [each];rfl
  | succ n ih=>
    funext z
    rw [each]
    change (forceNat z fun u=>if u==0 then true else forceNat (pick u) fun y=>
      f y && scan f n (u ^^^ (2^y)))=_
    simp only [force_ok,ih]
theorem sprintEq (f:Nat→Bool)(m:Nat):sprint f m=race f m:=by
  induction m with
  | zero=>funext r t d z p;rw [race];rfl
  | succ n ih=>
    funext r t d z p
    rw [race]
    change (forceNat t fun q=>if q==0 then f (p*512^(n+1)) else
      scan (fun x=>sprint f n (r.advance x) (q-mass9 x) (cap x) (last x) (p*512+x))
      512 (offer r (n+1) q d z))=_
    simp only [force_ok,scanEq,ih]
#print axioms sprintEq
end K3.Oyster
