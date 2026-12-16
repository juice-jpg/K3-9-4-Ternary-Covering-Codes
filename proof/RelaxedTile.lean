import RelaxedRule
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Relaxed
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
namespace Tile
structure State where
 c : List Nat
 m : Nat
 u : Nat
 a : Nat
 b : Nat
def wide (v:Nat):=highPrice v <<< 23
def Pass (H:List Nat) (s:State) := Known H s.c s.m s.u (wide s.a) (wide s.b)→Empty H s.c s.m s.u
inductive Slice where
 | last : Charge→Slice
 | cut : Charge→Slice→Slice
 | move : List Jump→List Jump→Slice→Slice
 | fork : Nat→Slice→Slice→Slice
 | link : State→Slice
def Need (H:List Nat) : Slice→Prop
 | .last _ => True
 | .cut _ t => Need H t
 | .move _ _ t => Need H t
 | .fork _ l r => Need H l ∧ Need H r
 | .link s => Pass H s
def accept : Slice→List Nat→List Nat→Nat→Nat→Nat→Nat→Bool
 | .last d,H,C,m,u,a,b => checked a b d && decide (locked H C d+m*d.mid+u*d.low < request H d)
 | .cut d t,H,C,m,u,a,b => checked a b d &&
     accept t H C m u (trimM H C m u a d) (trimU H C m u b d)
 | .move l r t,H,C,m,u,a,b =>
     accept t H C m u (redact H C a l) (redact H C b r)
 | .fork x s t,H,C,m,u,a,b => 0<m && x<729 &&
     accept s H (x::C) (m-1) u a b && accept t H C m u (zap a x) b
 | .link s,_,C,m,u,a,b => s.c==C && s.m==m && s.u==u && wide s.a==a && wide s.b==b
theorem accepted {t:Slice} (pr:Need H t) (w:Known H C m u a b) (e:accept t H C m u a b=true): Empty H C m u:=by
  induction t generalizing C m a b with
  | last d=>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at e
    intro M U l r B
    exact Nat.not_lt_of_le ((w.price e.1).1 l r B) e.2
  | cut d t ih=>
    rw [accept,Bool.and_eq_true] at e
    exact ih pr (w.price e.1).2 e.2
  | move l r t ih=>
    rw [accept] at e;exact ih pr (w.commute l r) e
  | fork x s t ih jh=>
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨h,y⟩,g⟩,r⟩:=e
    exact jh pr.2 (w.without y (ih pr.1 (w.claim h x) g)) r
  | link s=>
    simp only [accept,Bool.and_eq_true,beq_iff_eq] at e
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩:=e
    exact pr w
theorem segment {s:State} {t:Slice} (pr:Need H t)
    (e:accept t H s.c s.m s.u (wide s.a) (wide s.b)=true):Pass H s:=fun w=>accepted pr w e
def init (m u:Nat):State:=⟨[],m,u,(2^5832-1)/255,(2^5832-1)/255⟩
theorem initial : wide ((2^5832-1)/255)=live 6:=by decide +kernel
theorem finish (p:Pass H (init m u)) : Empty H [] m u:=by
  apply p
  simp only [init,initial]
  exact Known.start
#print axioms segment
#print axioms finish
end Tile
end K3.Fair.Relaxed
