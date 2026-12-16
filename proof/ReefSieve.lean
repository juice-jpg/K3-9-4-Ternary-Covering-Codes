import ReefSigns
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Reef
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
open K3.Fair.Lagoon (diff band bandHit marked correct within panel7 Price)
def trail (s p q r i j k:Nat):=
 if s.testBit ((i*8+j)*8+k) then band p i &&& band q j &&& band r k else 0
def gather (a:Nat→Nat) := (List.range 8).foldr (fun i v=>a i ||| v) 0
def stones (s p q r:Nat):=gather (fun i=>gather (fun j=>gather (trail s p q r i j)))
def box (s a b c:Nat) := (s >>> (sign a b c*512)) &&& (2^512-1)
def side (s a b c p q r:Nat):=stones (box s a b c) p q r
theorem into {a:Nat→Nat} (n:i<8)(g:flag (a i) w):flag (gather a) w:=
  marked (List.mem_range.mpr n) g
theorem lane (B:Layer s)(x:Risk ⟨a,b,c,w⟩) (u:diff p a=true)(v:diff q b=true)(e:diff r c=true):
    flag (side s a b c p q r) w:=by
  obtain ⟨ha,hb,hc,hw⟩ : a<3^7 ∧ b<3^7 ∧ c<3^7 ∧ w<3^7 := x.good
  have da:=Ridge.hits ha hw;have db:=Ridge.hits hb hw;have dc:=Ridge.hits hc hw
  have au:dist 7 a w<8:=by omega
  have bu:dist 7 b w<8:=by omega
  have cu:dist 7 c w<8:=by omega
  have bit:Nat.testBit (box s a b c) ((dist 7 a w*8+dist 7 b w)*8+dist 7 c w)=true:=by
    have tr:=head (B x)
    rw [box,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,by omega⟩
    rw [←Nat.add_assoc]
    exact tr
  unfold side stones
  apply into au;apply into bu;apply into cu
  rw [trail,if_pos bit]
  exact OldCut.shared (OldCut.shared (bandHit ha hw u) (bandHit hb hw v)) (bandHit hc hw e)
def footprint (s:Nat) (v t:Quad):=
 side s v.a v.b v.c t.a t.b t.c &&&
 side s v.a v.b v.d t.a t.b t.d &&&
 side s v.a v.c v.d t.a t.c t.d &&&
 side s v.b v.c v.d t.b t.c t.d
theorem shield {t:Quad} (h:Layer s)(B:Live (row v++M) L) (e:correct v t=true) (m:w∈M):
    flag (footprint s v t) w:=by
  simp only [correct,Bool.and_eq_true] at e
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩:=e
  have P:=B.rearrange ((List.Perm.refl (row v)).append (List.perm_cons_erase m))
  let C:=M.erase w
  change Live (v.a::v.b::v.c::v.d::w::C) L at P
  have i:=P.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have j:=P.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have k:=j.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have l:=P.rearrange (.cons _ (.swap _ _ _))
  have g:=l.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have n:=g.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  have z:=P.rearrange (.swap _ _ _)
  have t₁:=z.rearrange (.cons _ (.swap _ _ _))
  have t₂:=t₁.rearrange (.cons _ (.cons _ (.swap _ _ _)))
  have t₃:=t₂.rearrange (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  exact OldCut.shared (OldCut.shared (OldCut.shared
    (lane h ⟨v.d::C,L,i⟩ a b c)
    (lane h ⟨v.c::C,L,k⟩ a b d))
    (lane h ⟨v.b::C,L,n⟩ a c d))
    (lane h ⟨v.a::C,L,t₃⟩ b c d)
theorem screened (t:Quad) (d:Price)
    (e:(correct v t && ready (row v) (footprint s v t) d)=true) (h:Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>shield h B u m) ok
#print axioms screened
end K3.Fair.Reef
