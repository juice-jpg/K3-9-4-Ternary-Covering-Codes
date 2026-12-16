import OysterReveal
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def pins (a j num:Nat):=cut9 ((a &&& (num >>> 9)) ||| 2^j)
theorem pinsSeen (a j num:Nat):
    ∀i,(pins a j num).testBit i=true→(a ||| 2^j).testBit i=true:=by
  intro i
  simp only [pins,cut9,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
  intro h
  obtain ⟨g,_⟩:=h
  rcases g with r|r
  · exact Or.inl r.1
  · exact Or.inr r
def rate (a j num:Nat)(r:Stroke)(b:Bool):=
   quoteRow r.1.1 (tintBit r.1.2 j b) (cut9 num) (pins a j num) ((num >>> 18) ||| 2^j)
theorem mirror (z p j w:Nat)(b v:Bool):
    agrees z (tintBit p j (!(z.testBit j) && v)) (tintBit w j b)=
      agrees z (tintBit p j (v==b)) (w ||| 2^j):=by
  apply lowBits
  · exact narrow _
  · exact narrow _
  intro i h
  apply trueBit
  rw [agreesBit _ _ _ h,agreesBit _ _ _ h]
  by_cases l:j=i
  · subst i
    rw [tintAt,tintAt,tintAt,Nat.testBit_or,Nat.testBit_two_pow_self,Bool.or_true]
    cases z.testBit j <;> cases v <;> cases b <;> decide
  · rw [tintOut _ _ l,tintOut _ _ l,tintOut _ _ l,Nat.testBit_or,Nat.testBit_two_pow_of_ne l,Bool.or_false]
theorem tilted (a j num u:Nat)(r:Stroke)(b:Bool):
    quoteRow (painted j u r).1 (painted j u r).2 (cut9 num) (pins a j num)
      (tintBit (num >>> 18) j b)=rate a j num r (u.testBit r.2==b):=by
  simp only [rate,quoteRow,painted,mirror]
theorem billBoth {rs:Tiles}(h:Actual rs)(a j num:Nat)(b:Bool):
   512≤total (ink j 0 (view a rs))
    (fun r=>rate a j num r ((label j rs).testBit r.2==b)):=by
  let S:=cut9 num
  let D:=pins a j num
  let W:=tintBit (num >>> 18) j b
  let f:Tile→Nat:=fun r=>quoteRow r.1 r.2 S D W
  have g:512≤total (view (a ||| 2^j) rs) f:=by
    rw [view,along];apply Nat.le_trans (h.paid S D W (narrow _) (narrow _))
    apply total_le
    intro r _
    exact Nat.le_of_eq (viewPrice _ _ _ S D W (pinsSeen a j num)).symm
  rw [←opened a j,develop,along] at g
  simpa only [f,S,D,W,tilted] using g
theorem fareBound (a j num:Nat)(r:Stroke)(b:Bool):rate a j num r b≤1023:=
 Nat.and_le_right
#print axioms billBoth
end K3.Oyster
