import ReefOrder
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
def sign (a b c:Nat) := (dist 7 a b*8+dist 7 a c)*8+dist 7 b c
def code (v:Quad) := sign v.a v.b v.c*512+(dist 7 v.a v.d*8+dist 7 v.b v.d)*8+dist 7 v.c v.d
def badge (s:Nat)(v:Quad):Bool :=
  s.testBit (code ⟨v.a,v.b,v.c,v.d⟩) &&
  s.testBit (code ⟨v.a,v.b,v.d,v.c⟩) &&
  s.testBit (code ⟨v.a,v.c,v.b,v.d⟩) &&
  s.testBit (code ⟨v.a,v.c,v.d,v.b⟩) &&
  s.testBit (code ⟨v.a,v.d,v.b,v.c⟩) &&
  s.testBit (code ⟨v.a,v.d,v.c,v.b⟩) &&
  s.testBit (code ⟨v.b,v.a,v.c,v.d⟩) &&
  s.testBit (code ⟨v.b,v.a,v.d,v.c⟩) &&
  s.testBit (code ⟨v.b,v.c,v.a,v.d⟩) &&
  s.testBit (code ⟨v.b,v.c,v.d,v.a⟩) &&
  s.testBit (code ⟨v.b,v.d,v.a,v.c⟩) &&
  s.testBit (code ⟨v.b,v.d,v.c,v.a⟩) &&
  s.testBit (code ⟨v.c,v.a,v.b,v.d⟩) &&
  s.testBit (code ⟨v.c,v.a,v.d,v.b⟩) &&
  s.testBit (code ⟨v.c,v.b,v.a,v.d⟩) &&
  s.testBit (code ⟨v.c,v.b,v.d,v.a⟩) &&
  s.testBit (code ⟨v.c,v.d,v.a,v.b⟩) &&
  s.testBit (code ⟨v.c,v.d,v.b,v.a⟩) &&
  s.testBit (code ⟨v.d,v.a,v.b,v.c⟩) &&
  s.testBit (code ⟨v.d,v.a,v.c,v.b⟩) &&
  s.testBit (code ⟨v.d,v.b,v.a,v.c⟩) &&
  s.testBit (code ⟨v.d,v.b,v.c,v.a⟩) &&
  s.testBit (code ⟨v.d,v.c,v.a,v.b⟩) &&
  s.testBit (code ⟨v.d,v.c,v.b,v.a⟩)
def Marked (s:Nat) (v:Quad):=badge s v=true
theorem head (g:Marked s v):Nat.testBit s (code v)=true:=by
  simp only [Marked,badge,Bool.and_eq_true] at g
  exact g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
theorem sameCode (s:Nat) (h:Risk v) (I:Iso 7 f) : badge s (v.app f)=badge s v:=by
  obtain ⟨a,b,c,d⟩:=h.good
  simp only [badge,code,sign,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ a d,I.dists _ _ b a,I.dists _ _ b c,I.dists _ _ b d,I.dists _ _ c a,I.dists _ _ c b,I.dists _ _ c d,I.dists _ _ d a,I.dists _ _ d b,I.dists _ _ d c]
theorem moved (s:Nat) (v:Quad) (j:Nat) (h:Marked s v) : Marked s (move j v):=by
  simp only [Marked,badge,Bool.and_eq_true] at h ⊢
  match j with
  | 0 => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.2⟩, h.1.2⟩
  | 1 => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.2⟩, h.1.1.2⟩
  | k+2 => exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩, h.1.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩
theorem twice (v:Quad)(j:Nat) : move j (move j v)=v:=by
  match j with
  | 0 | 1 | _+2 =>rfl
theorem missing (s:Nat):Stable (fun q=>¬Marked s q):=by
  constructor
  · intro v f h b I
    rwa [Marked,sameCode s h I]
  intro v _ b j hp
  have m:=moved s _ j hp
  rw [twice] at m
  exact b m

def Stage (t:Catalogue):Prop:=
 ∀{P:Quad→Prop} {v:Quad},Stable P→Risk v→P v→∃u:Quad,Risk u ∧ P u ∧ shows u t=true
theorem Stage.init {t:Catalogue} (b:Order.visit t 7 palette []=true):Stage t:=
 fun h g e=>Order.reduce h b g e
def Alive (t:Catalogue) (v:Quad):Prop:=shows v t=true
def Layer (s:Nat):Prop:=∀{v:Quad}, Risk v→Marked s v
theorem Stage.next {a b:Catalogue}(h:Stage a) (f:Verified (Admits (Alive b)) a):Stage b:=by
  intro p v k g t
  obtain ⟨u,t,e,w⟩:=h k g t
  exact ⟨u,t,e,f _ w t⟩
theorem Stage.mark {t:Catalogue}(h:Stage t) (f:Verified (Marked s) t):Layer s:=by
  intro v e
  apply Classical.byContradiction
  intro z
  obtain ⟨u,_,n,g⟩:=h (missing s) e z
  exact n (f _ g)
theorem Stage.endgame {t:Catalogue} (a:Stage t) (f:Verified Empty t) : ∀ {q:Quad},Empty q:=by
  intro q h
  have S:Stable (fun _=>True):=⟨fun _ _ _=>trivial,fun _ _ _=>trivial⟩
  obtain ⟨u,h,_,w⟩:=a S h trivial
  exact f _ w h
theorem checked {t:Catalogue} (g:shows v t=true):Admits (Alive t) v:=fun _=>g
theorem resolved (p:Lagoon.Price)(e:ready (row v) Lagoon.panel7 p=true) {t:Catalogue} :
    Admits (Alive t) v:=(finish p e).admits
#print axioms Stage.mark
end K3.Fair.Reef
