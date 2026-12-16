import OysterBlend
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
abbrev Stroke:=Tile×Nat
def glimpse (a:Nat)(r:Tile):Tile:=(r.1,minus (a &&& r.2) r.1)
def view (a:Nat)(rs:Tiles):Tiles:=rs.map (glimpse a)
def ink (j:Nat):Nat→Tiles→List Stroke
 | _,[]=>[]
 | k,r::rs=>(r,k)::ink j (if r.1.testBit j then k else k+1) rs
theorem inkLen (j k:Nat)(rs:Tiles):(ink j k rs).length=rs.length:=by
  induction rs generalizing k with
  | nil=>rfl
  | cons a rs ih=>rw [ink,List.length_cons,List.length_cons,ih]
def tintBit (p j:Nat)(v:Bool):=if v then p ||| (2^j) else minus p (2^j)
theorem tintAt (p j:Nat)(b:Bool): (tintBit p j b).testBit j=b:=by
  cases b
  · apply trueBit
    simp [tintBit,negbit]
  · simp [tintBit,Nat.testBit_or]
theorem tintOut (p:Nat)(b:Bool)(h:j≠i): (tintBit p j b).testBit i=p.testBit i:=by
  cases b <;> apply trueBit <;>
    simp [tintBit,negbit,Nat.testBit_or,Nat.testBit_two_pow_of_ne h]
def painted (j u:Nat)(r:Stroke):Tile:=
 (r.1.1,tintBit r.1.2 j (!(r.1.1.testBit j) && u.testBit r.2))
def develop (j u:Nat)(rs:List Stroke):Tiles:=rs.map (painted j u)
theorem glint (r:Tile)(h:r.1.testBit j=false → u.testBit k=r.2.testBit j):
    painted j u (glimpse a r,k)=glimpse (a ||| 2^j) r:=by
  apply Prod.ext
  · rfl
  change tintBit (minus (a &&& r.2) r.1) j (!(r.1.testBit j) && u.testBit k)=_
  apply Nat.eq_of_testBit_eq
  intro i
  change _=(minus ((a ||| 2^j) &&& r.2) r.1).testBit i
  by_cases d:j=i
  · subst i
    rw [tintAt]
    apply trueBit
    rw [negbit,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_self]
    cases g:r.1.testBit j with
    | true=>simp
    | false=>simp [h g]
  · rw [tintOut _ _ d]
    apply trueBit
    rw [negbit,negbit,Nat.testBit_and,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_of_ne d,Bool.or_false]
theorem developAt {rs:Tiles}(h:u >>> k=label j rs)(a:Nat):
    develop j u (ink j k (view a rs))=view (a ||| 2^j) rs:=by
  induction rs generalizing k with
  | nil=>rfl
  | cons r rs ih=>
    have pr:pos r.2 j≤1:=by unfold pos;split <;> decide
    have tail:u >>> (if r.1.testBit j then k else k+1)=label j rs:=by
      rw [label] at h
      split at h
      next g=>rw [if_pos g,h]
      next g=>
        rw [if_neg g,Nat.shiftRight_add,h,Nat.shiftRight_eq_div_pow]
        omega
    have g (st:r.1.testBit j=false):u.testBit k=r.2.testBit j:=by
      rw [label,if_neg (by simp [st])] at h
      rw [←Nat.add_zero k,←Nat.testBit_shiftRight,h,
        Nat.testBit_zero,show (pos r.2 j+2*label j rs)%2=pos r.2 j by omega]
      cases e:r.2.testBit j <;> simp [pos,e]
    change develop j u (ink j k (glimpse a r::view a rs))=
        glimpse (a ||| 2^j) r::view (a ||| 2^j) rs
    rw [ink]
    exact (congrArg (fun v=>v::develop j u (ink j _ (view a rs))) (glint r g)).trans
      (congrArg (List.cons (glimpse (a ||| 2^j) r)) (ih tail))
theorem opened {rs:Tiles}(a j:Nat):
    develop j (label j rs) (ink j 0 (view a rs))=view (a ||| 2^j) rs:=
  developAt (by simp) a
theorem viewPrice (z p a S D W:Nat)(h:∀i,D.testBit i=true→a.testBit i=true):
    quoteRow z (minus (a &&& p) z) S D W=quoteRow z p S D W:=by
  have k:D &&& agrees z (minus (a &&& p) z) W=D &&& agrees z p W:=by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and]
    by_cases v:i<9
    · cases e:D.testBit i with
      | false=>rfl
      | true=>
        rw [Bool.true_and,Bool.true_and]
        apply trueBit
        rw [agreesBit _ _ _ v,agreesBit _ _ _ v]
        by_cases t:z.testBit i=false
        · have b:(minus (a &&& p) z).testBit i=p.testBit i:=by
            apply trueBit
            rw [negbit,Nat.testBit_and,h i e,Bool.true_and,t];simp
          rw [b]
        · simp [t]
    · have e:512≤2^i:=Nat.pow_le_pow_right (by decide:0<2) (by omega:9≤i)
      have t (p:Nat):(agrees z p W).testBit i=false:=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (narrow _) e)
      rw [t,t]
  unfold quoteRow fixedBits;rw [k]
#print axioms opened
end K3.Oyster
