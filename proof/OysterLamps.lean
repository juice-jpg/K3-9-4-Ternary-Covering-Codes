import OysterMirror
import OysterRaster
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
variable {ts:List Stroke} {rs:Tiles}
def rowWord (a j num:Nat)(r:Stroke):Nat:=
   Nat.add (Nat.mul (rate a j num r false) (stroke r.2 false))
           (Nat.mul (rate a j num r true) (stroke r.2 true))
def flow (a j num:Nat):List Stroke→Nat
 | []=>Nat.mul 32256 multi
 | r::ts=>Nat.add (rowWord a j num r) (flow a j num ts)
def tapped (a j num u:Nat)(s:Bool)(r:Stroke):=rate a j num r (u.testBit r.2==s)
theorem rowGap (h:u<512)(a j num:Nat)(r:Stroke)(s:Bool):
    Gap (rowWord a j num r) (lane u s) 2046 (tapped a j num u s r):=by
  have low:=((stripeGap h r.2 s false).scale (rate a j num r false))
  have high:=((stripeGap h r.2 s true).scale (rate a j num r true))
  have m:=low.plus high
  have eq:rate a j num r false*pickSign u r.2 s false+
      rate a j num r true*pickSign u r.2 s true=tapped a j num u s r:=by
    unfold pickSign tapped
    cases (u.testBit r.2==s) <;> simp
  rw [eq,Nat.mul_one,Nat.mul_one] at m
  exact m.weaken (Nat.add_le_add (fareBound _ _ _ _ _) (fareBound _ _ _ _ _))
theorem flowGap (h:u<512)(a j num:Nat)(ts:List Stroke)(s:Bool):
    Gap (flow a j num ts) (lane u s) (ts.length*2046+32256)
      (total ts (tapped a j num u s)+32256):=by
  induction ts with
  | nil=>simpa [total,flow] using (unitGap h s).scale 32256
  | cons r ts ih=>
    have e:=(rowGap h a j num r s).plus ih
    rw [flow,List.length_cons,Nat.add_mul,Nat.one_mul,total_cons,
      Nat.add_comm (ts.length*2046) 2046,Nat.add_assoc,Nat.add_assoc]
    exact e
theorem light (h:Actual rs)(a j num:Nat)(p:j<9)(b:Bool):
    (flow a j num (ink j 0 (view a rs))).testBit (lane (label j rs) b+15)=true:=by
  let t:=ink j 0 (view a rs)
  have e:t.length=14:=by simp only [t,inkLen,view,List.length_map,h.size]
  have op:512≤total t (tapped a j num (label j rs) b):=billBoth h a j num b
  have top:=total_le t (tapped a j num (label j rs) b) (fun _=>1023)
      (fun r _=>fareBound _ _ _ _ _)
  rw [total_const,e] at top
  apply (flowGap (h.sign j p).1 a j num t b).top
  · rw [e];decide
  · omega
  · omega
def screen (a j num:Nat)(ts:List Stroke):Nat:=
  let x:=flow a j num ts
  Nat.land x (Nat.shiftRight x 16)
theorem litScreen (h:Actual rs)(a j num:Nat)(p:j<9):
    (screen a j num (ink j 0 (view a rs))).testBit (32*label j rs+15)=true:=by
  have u:=light h a j num p true
  have v:=light h a j num p false
  let z:=flow a j num (ink j 0 (view a rs))
  change (z &&& (z >>> 16)).testBit (32*label j rs+15)=true
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
  refine ⟨u,?_⟩
  simp only [lane,Bool.false_eq_true,if_false] at v
  rw [show 16+(32*label j rs+15)=32*label j rs+16+15 by omega]
  exact v
#print axioms litScreen
end K3.Oyster
