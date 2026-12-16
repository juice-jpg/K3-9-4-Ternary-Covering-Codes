import OysterGrid
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
structure Gauge where
 a:Nat
 b:Nat
 c:Nat
 d:Nat
 co:Nat
 twice:Nat
 broken:Nat
def new:Gauge:=⟨0,0,0,0,0,0,0⟩
def Gauge.advance (r:Gauge)(x:Nat):Gauge:=
  ⟨r.a ||| x,r.b ||| (r.a &&& x),r.c ||| (r.b &&& x),r.d ||| (r.c &&& x),
   r.co ||| rectangle x,r.twice ||| (r.co &&& rectangle x),r.broken ||| (x ^^^ (x >>> 1))⟩
def vol (vs:List Nat)(i:Nat):=total vs (fun x=>pos x i)
def meet (vs:List Nat)(i j:Nat):=total vs (fun x=>pos x i*pos x j)
structure Tracks (r:Gauge)(vs:List Nat):Prop where
 col:∀i<9,vol vs i≤4 ∧ (r.a.testBit i=true ↔ vol vs i≤3) ∧
   (r.b.testBit i=true ↔ vol vs i≤2) ∧ (r.c.testBit i=true ↔ vol vs i≤1) ∧
   (r.d.testBit i=true ↔ vol vs i=0)
 joint:∀i<9,∀j<9,(2≤meet vs i j ∨ r.co.testBit (place i j)=true) ∧
   (1≤meet vs i j ∨ r.twice.testBit (place i j)=true)
 tie:∀i<8,r.broken.testBit i=false→Climb i vs
theorem beginning (h:Plot vs):Tracks new vs:=by
  constructor
  · intro i hi;simp [new,vol,h.col i hi]
  · intro i hi j hj
    have k:2≤meet vs i j:=h.joint _ hi _ hj
    exact ⟨Or.inl k,Or.inl (by omega)⟩
  exact fun i hi _=>h.climb _ hi
variable {r:Gauge}
theorem Tracks.next (h:Tracks r (x::vs))(f:x<512):Tracks (r.advance x) vs:=by
  constructor
  · intro i hi
    have k:=h.col i hi
    rw [show vol (x::vs) i=pos x i+vol vs i by rw [vol,total_cons];rfl] at k
    simp only [Gauge.advance,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2]
    cases v:x.testBit i <;> simp [pos,v] at k ⊢ <;> omega
  · intro i hi j hj
    have k:=h.joint _ hi _ hj
    rw [show meet (x::vs) i j=pos x i*pos x j+meet vs i j by rw [meet,total_cons];rfl] at k
    simp only [Gauge.advance,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      (cells f hi hj).2]
    cases u:x.testBit i <;>cases v:x.testBit j <;>
      simp [pos,u,v] at k ⊢ <;> try exact k
    rcases k with o|o
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr o)
  intro i hi eq
  simp only [Gauge.advance,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftRight] at eq
  have r0:r.broken.testBit i=false:=by
    cases w:r.broken.testBit i <;> simp [w] at eq ⊢
  have xy:x.testBit i=x.testBit (i+1):=by
    cases u:x.testBit i <;>cases v:x.testBit (i+1) <;>
      simp [r0,u,v,Nat.add_comm 1 i] at eq ⊢
  exact ((show pos x i≤pos x (i+1) ∧ _ from h.tie i hi r0).2) (by simp [pos,xy])
def surface:Nat:=lines 511
def needs (r:Gauge):=surface &&& (minus (lines (cut9 r.b)) r.co ||| minus (lines (cut9 r.c)) r.twice)
theorem meet_le (vs:List Nat)(i j:Nat):meet vs i j≤vol vs i:=by
  apply total_le;intro x _;simp only [pos];split <;> split <;> decide
theorem Tracks.forcePair (h:Tracks r (x::vs))(hi:i<9)(hj:j<9)
 (e:(needs r).testBit (place i j)=true)(p:x.testBit i=true):x.testBit j=true:=by
  apply Classical.byContradiction;intro u
  have g:=h.col _ hi
  have t:=h.joint _ hi _ hj
  have l:=meet_le vs i j
  rw [show vol (x::vs) i=1+vol vs i by simp [vol,total_cons,pos,p]] at g
  rw [show meet (x::vs) i j=meet vs i j by simp [meet,total_cons,pos,u]] at t
  rw [needs,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,
      negbit,negbit,(cells (narrow r.b) hi hj).1,(cells (narrow r.c) hi hj).1,
      known _ hi,known _ hi] at e
  rcases e.2 with ⟨a,b⟩|⟨a,b⟩
  · have g':=g.2.2.1.mp a
    have l':=t.1.resolve_right (by rw [b];decide)
    omega
  · have g':=g.2.2.2.1.mp a
    have l':=t.2.resolve_right (by rw [b];decide)
    omega
#print axioms Tracks.next
#print axioms Tracks.forcePair
end K3.Oyster
