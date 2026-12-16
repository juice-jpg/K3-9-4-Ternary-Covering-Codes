import FjordBulk
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}

variable {A:Family}
open K3.Cut (flag)
/-- A direct obstruction uses c as its upper price. A layer uses c as
    its first-row cutoff. survivors is an over-approximation checked in Lean. -/
structure Slate where
  layer : Bool
  k : Nat
  l : Nat
  c : Nat
  survivors : Nat
abbrev Catalog := Nat→Slate
variable {db:Ledger} {ct:Catalog}
def sweep (v:Quad)(s:Slate)(bs:List Lot):Bool:=
  let x:=v.a
  let P:=chosen v
  let p:=fields v
  if s.layer then
    let d:=v7x3 s.k
    let m:=normalize x P d (shortlist d p s.c) 7
    let free:=eraseFlags m (bundle x P p d (income x P s.k s.l) bs)
    entry x P s.k s.l s.c && ((free &&& s.survivors) == free)
  else quit x P p s.k s.l s.c

def barrier (v:Quad)(s:Slate)(y:Nat):=
  let d:=v7x3 s.k
  stride (chosen v) d (income v.a (chosen v) s.k s.l) (cell d y) (fields v)
structure Obstacle (A:Family)(v:Quad)(s:Slate)(y:Nat):Prop where
  king : Best A v
  layer : s.layer=true
  valid : entry v.a (chosen v) s.k s.l s.c=true
  small : y<3^7
  active : flag s.survivors y
  first : First A v.a (chosen v) (v7x3 s.k) y
  further : Screen A v.a (chosen v++[y]) (barrier v s y)
  extension : Extension A v.a (chosen v++[y])
theorem sweepSound {s:Slate} {bs:List Lot}
    (t:sweep v s bs=true)(h:Best A v):∃ y,Obstacle A v s y:=by
  simp only [sweep] at t
  split at t
  · next b=>
      rw [Bool.and_eq_true,beq_iff_eq] at t
      have e:(chosen v).length<6:=by simp [chosen]
      obtain ⟨y,o⟩:=firstExists (A:=A) (x:=v.a) (P:=chosen v) h.1 e (v7x3 s.k)
      have a:=o.normal (o.nominated (c:=s.c) (l:=s.l) h.screen t.1) 7
      have p:accepted s.k s.l=true:=by
        have r:=t.1;simp only [entry,Bool.and_eq_true] at r;exact r.1.1
      have z:=o.afterBundle h.screen p a bs
      have f:flag s.survivors y:=by
        rw [← t.2] at z
        rw [flag,Nat.testBit_and,Bool.and_eq_true] at z
        exact z.2
      have m:cell (v7x3 s.k) y<half:=by
        rw [v7x3_spec]
        have r:=sumsSmall (accepted.safe p) 3 y
        unfold half at r ⊢;omega
      refine ⟨y,h,b,t.1,o.1.valid,f,o,o.further p h.screen (Nat.le_refl _) m,?_⟩
      obtain ⟨M,L,u⟩:=o.1
      exact ⟨M,L,by rwa [List.append_assoc,List.singleton_append]⟩
  exact False.elim ((impossible (k:=s.k) (m:=s.c) (l:=s.l) h.screen t) h.1)

def Obstruction (db:Ledger)(ct:Catalog)(i:Nat) :=
   ∀{A:Family},Best A (liftTag (db i))→∃y,Obstacle A (liftTag (db i)) (ct i) y
def Strip (db:Ledger)(ct:Catalog)(i j:Nat) :=
   ∀u,i≤u→u<j→Obstruction db ct u
theorem stripOne (bs:List Lot)(h:sweep (liftTag (db i)) (ct i) bs=true):Strip db ct i (i+1):=by
  intro u a b;rw [show u=i by omega]
  exact fun {_} q=>sweepSound h q
theorem stripJoin (a:Strip db ct i j)(b:Strip db ct j k):Strip db ct i k:=by
  intro u g h
  by_cases s:u<j
  · exact a u g s
  exact b u (by omega) h
theorem stripAll (u:Strip db ct 0 2893)
    (h:∃i,i<2893 ∧ Best A (liftTag (db i))):
    ∃ i y,i<2893 ∧ Obstacle A (liftTag (db i)) (ct i) y:=by
  obtain ⟨i,p,q⟩:=h
  obtain ⟨y,e⟩:=u i (Nat.zero_le _) p q
  exact ⟨i,y,p,e⟩
#print axioms stripOne
#print axioms stripAll

end K3.IceCap
