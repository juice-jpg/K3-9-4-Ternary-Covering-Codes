import OysterTables
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def board (t z:Nat):=(t >>> (z*512)) &&& (2^512-1)
def mass9 (z:Nat):=(digits >>> (4*z)) &&& 15
def strand (i:Nat):=board strands i
def level (d:Nat):=board levels d
def testRow (x:Nat):Bool:=mass9 x == mass 9 x &&
 ((List.range 9).all fun i=>(strand i).testBit x==x.testBit i) &&
 ((List.range 10).all fun d=>(level d).testBit x==decide (mass 9 x≤d))
theorem allRows:(List.range 512).all testRow=true:=by decide +kernel
theorem countMass (g:x<512):mass9 x=mass 9 x:=by
  have e:=List.all_eq_true.mp allRows _ (List.mem_range.mpr g)
  rw [testRow,Bool.and_eq_true,Bool.and_eq_true] at e
  exact beq_iff_eq.mp e.1.1
theorem occupied (g:x<512)(b:i<9):(strand i).testBit x=x.testBit i:=by
  have e:=List.all_eq_true.mp allRows _ (List.mem_range.mpr g)
  rw [testRow,Bool.and_eq_true,Bool.and_eq_true] at e
  exact beq_iff_eq.mp (List.all_eq_true.mp e.1.2 _ (List.mem_range.mpr b))
theorem levelTest (g:x<512)(l:d≤9):(level d).testBit x=true ↔ mass 9 x≤d:=by
  have e:=List.all_eq_true.mp allRows _ (List.mem_range.mpr g)
  rw [testRow,Bool.and_eq_true] at e
  have b:=List.all_eq_true.mp e.2 d (List.mem_range.mpr (by omega))
  rw [beq_iff_eq.mp b,decide_eq_true_eq]
def spare (i:Nat):=minus (2^512-1) (strand i)
def slope (i:Nat):=minus (strand i) (strand (i+1))
def fabric (f:Nat→Nat)(m n:Nat):=(List.range n).foldr
 (fun i z=>if m.testBit i then f i ||| z else z) 0
def correct (f:Nat→Nat)(t n:Nat):=(List.range (2^n)).all (fun m=>board t m == fabric f m n)
def pass (a b n m:Nat):=board a (m &&& 15) ||| board b ((m >>> 4) &&& (2^n-1))
def cloth (f:Nat→Nat)(a b n:Nat):=correct f a 4 && correct (fun i=>f (4+i)) b n
theorem clothA:cloth strand barLo barHi 5=true:=by decide +kernel
theorem clothB:cloth spare fillLo fillHi 5=true:=by decide +kernel
theorem clothC:cloth slope fallLo fallHi 4=true:=by decide +kernel
theorem unlit {f:Nat→Nat} (ok:correct f t n=true)(q:m<2^n)
    (h:∀i<n,m.testBit i=true→(f i).testBit x=false):(board t m).testBit x=false:=by
  have e:=List.all_eq_true.mp ok m (List.mem_range.mpr q)
  rw [beq_iff_eq.mp e,fabric]
  have r:∀xs:List Nat,(∀i∈xs,i<n)→
      (xs.foldr (fun i z=>if m.testBit i then f i ||| z else z) 0).testBit x=false:=by
    intro xs
    induction xs with
    | nil=>intro;exact Nat.zero_testBit _
    | cons i xs ih=>
      intro u;rw [List.foldr_cons]
      have j:=ih (fun y a=>u y (List.mem_cons_of_mem _ a))
      split
      · rename_i b;rw [Nat.testBit_or,h i (u _ List.mem_cons_self) b,j];rfl
      exact j
  exact r _ (fun _ hi=>List.mem_range.mp hi)
theorem unclipped {f:Nat→Nat}(check:cloth f a b n=true)
    (h:∀i<4+n,m.testBit i=true→(f i).testBit x=false):
    (pass a b n m).testBit x=false:=by
  rw [cloth,Bool.and_eq_true] at check
  have k:m &&& 15<2^4:=Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have j:(m >>> 4) &&& (2^n-1)<2^n:=by
    have p:=Nat.two_pow_pos n
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have lo:=unlit (x:=x) check.1 k (by
    intro i d e;rw [Nat.testBit_and,Bool.and_eq_true] at e
    exact h i (by omega) e.1)
  have hi:=unlit (x:=x) check.2 j (by
    intro i d e;rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at e
    exact h (4+i) (by omega) (by simpa only [Nat.add_comm] using e.1))
  rw [pass,Nat.testBit_or,lo,hi];rfl
#print axioms unlit
#print axioms unclipped
end K3.Oyster
