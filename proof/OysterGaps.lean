import OysterPrice
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def under (i:Nat):=(2^i-1)/65535
def Gap (x i B d:Nat):Prop:=
  ∃H R:Nat,R≤B*under i ∧ x=(H*65536+d)*2^i+R
theorem Gap.zero (i:Nat):Gap 0 i 0 0:=⟨0,0,by simp,by simp⟩
theorem Gap.plus (h:Gap x i a d)(g:Gap y i b e):Gap (x+y) i (a+b) (d+e):=by
  obtain ⟨H,R,r,xh⟩:=h
  obtain ⟨K,Q,t,yk⟩:=g
  refine ⟨H+K,R+Q,?_,?_⟩
  · rw [Nat.add_mul];exact Nat.add_le_add r t
  · rw [xh,yk,Nat.add_mul H K,show H*65536+K*65536+(d+e)=H*65536+d+(K*65536+e) by omega,
      Nat.add_mul (H*65536+d) (K*65536+e)];omega
theorem Gap.scale (h:Gap x i a d)(c:Nat):Gap (c*x) i (c*a) (c*d):=by
  obtain ⟨H,R,r,xh⟩:=h
  refine ⟨c*H,c*R,?_,?_⟩
  · rw [Nat.mul_assoc];exact Nat.mul_le_mul_left c r
  · rw [xh,Nat.mul_add,←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc]
theorem Gap.weaken (h:Gap x i a d)(g:a≤b):Gap x i b d:=by
  obtain ⟨H,R,r,e⟩:=h
  exact ⟨H,R,Nat.le_trans r (Nat.mul_le_mul_right _ g),e⟩
theorem Gap.top (h:Gap x i a d)(bound:a<65536)(lo:32768≤d)(hi:d<65536):
    x.testBit (i+15)=true:=by
  obtain ⟨H,R,r,e⟩:=h
  have pos:0<2^i:=Nat.pow_pos (by decide)
  have v:R<2^i:=by
    have z:=Nat.le_trans r (Nat.mul_le_mul_right _ (show a≤65535 by omega))
    unfold under at z;omega
  have s:x/2^i=H*65536+d:=by
    rw [e,Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt v,Nat.zero_add]
  rw [Nat.add_comm i 15,Nat.testBit_add,s]
  have b:=Nat.testBit_mod_two_pow (H*65536+d) 16 15
  rw [show (H*65536+d)%2^16=d by omega,show decide (15<16)=true by rfl,Bool.true_and] at b
  rw [←b,show (15:Nat)=0+15 by rfl,Nat.testBit_add,Nat.testBit_zero]
  exact decide_eq_true (by omega)
def positioned (x i d:Nat):Bool:=
   decide (x/2^i%65536=d) && decide (x%2^i≤under i)
theorem aligned (h:positioned x i d=true):Gap x i 1 d:=by
  rw [positioned,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  refine ⟨x/2^i/65536,x%2^i,?_,?_⟩
  · rw [Nat.one_mul];exact h.2
  · have u:=Nat.div_add_mod (x/2^i) 65536
    have e:x/2^i/65536*65536+d=x/2^i:=by omega
    rw [e,Nat.mul_comm]
    exact (Nat.div_add_mod x _).symm
#print axioms Gap.top
end K3.Oyster
