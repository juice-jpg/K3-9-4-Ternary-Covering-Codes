import OysterMasks
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def place (i j:Nat):=i*16+j
def lines (x:Nat):=((x*1329268561842100995614854876896460801) &&& 340287559297026369749534115703797383169)*511
def rectangle (x:Nat):=lines x &&& (x*340287559297026369749534115703797383169)
def field (u i:Nat):=(u >>> (16*i)) &&& 511
def fill (x i v:Nat):=if x.testBit i then v else 0
def gridAudit (x:Nat):=(List.range 9).all (fun i=>
   field (lines x) i==fill x i 511 && field (rectangle x) i==fill x i x)
theorem auditGrid:(List.range 512).all gridAudit=true:=by decide +kernel
theorem lit (hj:j<9):Nat.testBit 511 j=true:=by
  change Nat.testBit (2^9-1) j=true
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
theorem readField (h i:Nat)(hj:j<9):Nat.testBit (field h i) j=h.testBit (place i j):=by
  rw [field,Nat.testBit_and,Nat.testBit_shiftRight,lit hj,Bool.and_true,place]
  congr 1;omega
theorem cells (hx:x<512)(hi:i<9)(hj:j<9):
   (lines x).testBit (place i j)=x.testBit i ∧
   (rectangle x).testBit (place i j)=(x.testBit i && x.testBit j):=by
  have a:=List.all_eq_true.mp auditGrid _ (List.mem_range.mpr hx)
  have b:=List.all_eq_true.mp a _ (List.mem_range.mpr hi)
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at b
  rw [←readField _ _ hj,←readField _ _ hj,b.1,b.2]
  cases h:x.testBit i <;>simp [fill,h,lit hj]
def minus (u v:Nat):=u ^^^ (u &&& v)
theorem negbit (u v i:Nat):(minus u v).testBit i=true ↔ u.testBit i=true ∧ v.testBit i=false:=by
  rw [minus,Nat.testBit_xor,Nat.testBit_and]
  cases u.testBit i <;> cases v.testBit i <;> decide
def cut9 (x:Nat):=x &&& 511
theorem narrow (x:Nat):cut9 x<512:=Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem known (x:Nat)(h:i<9):(cut9 x).testBit i=x.testBit i:=by
  rw [cut9,Nat.testBit_and,lit h,Bool.and_true]
#print axioms cells
end K3.Oyster
