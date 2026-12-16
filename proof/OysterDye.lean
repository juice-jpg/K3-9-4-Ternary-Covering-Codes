import OysterPrice
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
abbrev Tile:=Nat×Nat
abbrev Tiles:=List Tile
def columnLabel (i:Col)(a b:Nat):List Nat→Nat
 | []=>0
 | x::xs=>if digit x i=a then columnLabel i a b xs
           else on x i b+2*columnLabel i a b xs
def Sign (u:Nat):Prop:=u<512 ∧ 4≤mass 10 u ∧ mass 10 u≤6
def Alternative (a b c:Nat):Prop:=a<3 ∧ b<3 ∧ c<3 ∧ a≠b ∧ b≠c ∧ a≠c
theorem alternatives (h:a<3):Alternative a ((a+1)%3) ((a+2)%3):=by
  unfold Alternative;omega
theorem Alternative.flip (q:Alternative a b c):Alternative a c b:=by
  unfold Alternative at *;omega
theorem pairLabel (v:Alternative a b c)(i:Col)(cs:List Nat):
    let k:=cs.length-group cs i a
    group cs i a≤cs.length ∧ columnLabel i a b cs+columnLabel i a c cs+1=2^k ∧
    mass k (columnLabel i a b cs)=group cs i b ∧
    group cs i b+group cs i c=k:=by
  dsimp only
  induction cs with
  | nil=>simp [group,total,columnLabel,mass]
  | cons x xs ih=>
    have st (d:Nat):group (x::xs) i d=on x i d+group xs i d:=total_cons _ _ _
    obtain ⟨le,sum,m,gr⟩:=ih
    rw [st,st,st,List.length_cons,columnLabel,columnLabel]
    have e:digit x i<3:=Nat.mod_lt _ (by decide)
    unfold Alternative at v
    by_cases h:digit x i=a
    · have abst:digit x i≠b:=by omega
      have dst:digit x i≠c:=by omega
      rw [if_pos h,if_pos h,show on x i a=1 from if_pos h,
        show on x i b=0 from if_neg abst,show on x i c=0 from if_neg dst,
        show xs.length+1-(1+group xs i a)=xs.length-group xs i a by omega]
      exact ⟨by omega,sum,by omega,by omega⟩
    · have t:on x i b+on x i c=1:=by unfold on;split <;> split <;> omega
      rw [if_neg h,if_neg h,show on x i a=0 from if_neg h,Nat.zero_add,
        show xs.length+1-group xs i a=xs.length-group xs i a+1 by omega,
        Nat.pow_succ,mass,
        show (on x i b+2*columnLabel i a b xs)%2=on x i b by omega,
        show (on x i b+2*columnLabel i a b xs)/2=columnLabel i a b xs by omega,m]
      exact ⟨by omega,by omega,rfl,by omega⟩
def Oriented (s p q:Tone)(cs:List Nat):Prop:=
  ∀i,Alternative (s i) (p i) (q i) ∧ Sign (columnLabel i (s i) (p i) cs)
theorem orientation (g:Polar s A cs):∃p q,Oriented s p q cs:=by
  have each (i:Col):∃b c,Alternative (s i) b c ∧ Sign (columnLabel i (s i) b cs):=by
    have a:=(g.four i).1
    have h (b c:Nat)(v:Alternative (s i) b c)(l:columnLabel i (s i) b cs<512):
        Sign (columnLabel i (s i) b cs):=by
      have e:=pairLabel v i cs
      dsimp only at e
      rw [g.shape.2.2,(g.four i).2,show (14:Nat)-4=10 by rfl] at e
      have u:=g.minimum i b v.2.1
      have w:=g.minimum i c v.2.2.1
      exact ⟨l,by omega,by omega⟩
    let b:=(s i+1)%3
    let c:=(s i+2)%3
    have v:Alternative (s i) b c:=alternatives a
    by_cases l:columnLabel i (s i) b cs<512
    · exact ⟨b,c,v,h _ _ v l⟩
    · have e:=pairLabel v i cs
      dsimp only at e
      rw [g.shape.2.2,(g.four i).2,show (14:Nat)-4=10 by rfl] at e
      have t:columnLabel i (s i) b cs+columnLabel i (s i) c cs+1=1024:=e.2.1
      exact ⟨c,b,v.flip,h _ _ v.flip (by omega)⟩
  let p:=fun i=>Classical.choose (each i)
  let q:=fun i=>Classical.choose (Classical.choose_spec (each i))
  exact ⟨p,q,fun i=>Classical.choose_spec (Classical.choose_spec (each i))⟩
def tileMap (s p:Tone)(A:List Col)(cs:List Nat):Tiles:=
  cs.map fun x=>(mask s A x,mask p A x)
def label (j:Nat):Tiles→Nat
 | []=>0
 | r::rs=>if r.1.testBit j then label j rs else pos r.2 j+2*label j rs
theorem readBit (s:Tone)(x:Nat)(h:A[i]?=some I):
    (mask s A x).testBit i=true ↔ digit x I=s I:=by
  have e:=read s x h
  unfold pos on at e
  split at e <;> split at e <;> simp_all
theorem labels (s p:Tone)(h:A[i]?=some I):
    label i (tileMap s p A cs)=columnLabel I (s I) (p I) cs:=by
  induction cs with
  | nil=>rfl
  | cons x xs ih=>
    change label i ((mask s A x, mask p A x)::tileMap s p A xs)=_
    rw [label,columnLabel]
    simp only [readBit _ _ h,read p x h,ih]
#print axioms orientation
end K3.Oyster
