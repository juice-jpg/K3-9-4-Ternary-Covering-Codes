import Duties
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
namespace Permit
open K3.Cut (flag)
variable {A:Family}

abbrev Registry:=Nat→List Nat→Bool
def Reject (A:Family) (R:Registry) :=
    ∀ {x:Nat} {P:List Nat}, Extension A x P→R x P=true→False
def blankRegistry:Registry:=fun _ _=>false
theorem rejectBlank (A:Family):Reject A blankRegistry:=by
  intro _ _ _ h
  exact Bool.false_ne_true h

mutual
  inductive Document where
   | closed (r:Price)
   | forward (r:Price) (bs:List Lot) (ks:Index)
   | refer
  inductive Index where
   | tip
   | twig (z:Nat) (doc:Document) (rest:Index)
end

def docket (r:Price)(x:Nat)(P:List Nat)(p:Nat)(bs:List Lot):=
  eraseFlags (r.limit x P p) (bundle x P p r.sheet (r.due x P) bs)
mutual
 def inspect (R:Registry)(x:Nat)(P:List Nat)(p:Nat):Document→Bool
   | .closed r=>r.ends x P p
   | .forward r bs ks=>decide (P.length<6) && r.opens x P &&
        browse R x P p r (docket r x P p bs) ks
   | .refer=>R x P
 def browse (R:Registry)(x:Nat)(P:List Nat)(p:Nat)(r:Price)(m:Nat):Index→Bool
   | .tip=>m==0
   | .twig z doc rest=>inspect R x (P++[z]) (r.next x P p z) doc &&
       browse R x P p r (eraseFlags m (pin z)) rest
end

theorem pass {r:Price} (a:Auction A x P r.sheet (r.due x P))(o:First A x P r.sheet y)
    (f:Screen A x P p) (g:flag (r.limit x P p) y) (bs:List Lot):
    flag (docket r x P p bs) y:=by
  apply erased g o.1.valid
  intro b
  have h:Extension A x (P++[y]):=by
    obtain ⟨M,L,j⟩:=o.1
    exact ⟨M,L,by rwa [List.append_assoc,List.singleton_append]⟩
  exact bundleSound bs b (fun {_ _}=>a.next o f) h

def Clear (A:Family)(R:Registry)(b:Document):=
    ∀{x:Nat}{P:List Nat}{p:Nat}, Extension A x P→Screen A x P p→
       inspect R x P p b=true→False
def Cleared (A:Family)(R:Registry)(b:Index):=
    ∀{x:Nat}{P:List Nat}{p y:Nat}{r:Price}{m:Nat},Auction A x P r.sheet (r.due x P)→
      First A x P r.sheet y→Screen A x P p→flag m y→browse R x P p r m b=true→False
theorem passes {R:Registry} (q:Quota A)(a:Reject A R) (b:Document):Clear A R b:=by
  refine @Document.rec (Clear A R) (Cleared A R) ?_ ?_ ?_ ?_ ?_ b
  · intro r x P p u f ok
    rw [inspect.eq_1] at ok
    exact prevent (r:=r) q f ok u
  · intro r bs kids ih x P p u f ok
    rw [inspect.eq_2] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨n,t⟩,e⟩:=ok
    obtain ⟨y,o⟩:=firstExists u n r.sheet
    have l:=nominated (r:=r) q f t o
    simp only [Price.opens,Bool.and_eq_true] at t
    have j:=sale (r:=r) q t.1.1
    exact ih (r:=r) (m:=docket r x P p bs) j o f (pass (r:=r) j o f l bs) e
  · intro x P p u _ ok
    rw [inspect.eq_3] at ok
    exact a u ok
  · intro x P p y r m _ _ _ g ok
    rw [browse.eq_1,beq_iff_eq] at ok
    rw [ok] at g
    exact emptyFlag g
  intro z doc ks ih it x P p y r m t o f g ok
  rw [browse.eq_2,Bool.and_eq_true] at ok
  by_cases e:y=z
  · subst z
    have h:Extension A x (P++[y]):=by
      obtain ⟨M,L,j⟩:=o.1
      exact ⟨M,L,by rwa [List.append_assoc,List.singleton_append]⟩
    exact ih (p:=r.next x P p y) h (fun {_ _}=>t.next o f) ok.1
  have u:=erased (t:=pin z) g o.1.valid (fun z=>e (pinned z))
  exact it (r:=r) (m:=eraseFlags m (pin z)) t o f u ok.2
#print axioms passes
end Permit

namespace Permit
open K3.Cut (flag)
variable {A:Family}{db:Ledger}{ct:Catalog}{R:Registry}{s:Slate}
abbrev File:=List (Nat×Document)
def checkFile (R:Registry)(v:Quad)(s:Slate):File→Nat
 | []=>0
 | (z,b)::rest=>
   let guard:=inspect R v.a (chosen v++[z]) (gate4 v s z) b
   (if guard then pin z else 0) ||| checkFile R v s rest

def Part (R:Registry) (v:Quad) (s:Slate) (m:Nat):=
    ∀ {A:Family} {y:Nat},Quota A→Reject A R→Obstacle A v s y→¬flag m y
theorem partChecked (data:File):Part R v s (checkFile R v s data):=by
  intro A y q g h t
  induction data with
  | nil=>rw [checkFile] at t;exact emptyFlag t
  | cons pair rest ih=>
     obtain ⟨z,b⟩:=pair
     rw [checkFile] at t
     rcases flagOr t with u|u
     · split at u
       · next ok=>
           have eq:=pinned u
           subst z
           exact passes q g b h.extension (fun {_ _}=>h.gate) ok
       exact emptyFlag u
     exact ih u
theorem partProof (data:File)(h:checkFile R v s data=m): Part R v s m:=by
  rw [←h]
  exact partChecked data
theorem partJoin (a:Part R v s p)(b:Part R v s m):Part R v s (p ||| m):=by
  intro A y q g h t
  rcases flagOr t with z|z
  · exact a q g h z
  exact b q g h z
def Gone (db:Ledger)(ct:Catalog)(R:Registry)(i j:Nat):=
   ∀u,i≤u→u<j→∀ {A:Family} {y:Nat},Quota A→Reject A R→Obstacle A (liftTag (db u)) (ct u) y→False
theorem goneOne (proof:Part R (liftTag (db i)) (ct i) m)
      (contain:((ct i).survivors &&& m)=(ct i).survivors):Gone db ct R i (i+1):=by
  intro u b e
  rw [show u=i by omega]
  intro A y q g h
  have c:=h.active
  rw [←contain] at c
  rw [flag,Nat.testBit_and,Bool.and_eq_true] at c
  exact proof q g h c.2
theorem goneDirect (contain:(ct i).survivors=0):Gone db ct R i (i+1):=by
  intro u b e
  rw [show u=i by omega]
  intro A y _ _ h
  have c:=h.active
  rw [contain] at c
  exact emptyFlag c
theorem goneJoin (a:Gone db ct R i j)(b:Gone db ct R j k):Gone db ct R i k:=by
  intro u t h
  by_cases z:u<j
  · exact a u t z
  exact b u (by omega) h
theorem goneAll (a:Gone db ct R 0 2893) (q:Quota A) (g:Reject A R)
    (found:∃i y,i<2893∧Obstacle A (liftTag (db i)) (ct i) y):False:=by
  obtain ⟨i,y,u,h⟩:=found
  exact a i (Nat.zero_le i) u q g h
#print axioms partChecked
#print axioms goneAll
end Permit

end K3.IceCap
