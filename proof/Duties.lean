import Harbor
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
variable {A:Family}
def qty (i a x:Nat) : Nat := if byPlace x i=a then 1 else 0
theorem dutyForm (s n x:Nat) (hx:x<3^n) :
    duty s n x = total (List.range n) (fun i=>T s i (byPlace x i)) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [duty,ih _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),List.range_succ,total_append,total_cons,total_nil,Nat.add_zero]
    congr 1
    · apply total_eq;intro i mi
      have ib:i<n:=List.mem_range.mp mi
      have d:3^i*3∣3^n :=by rw [←Nat.pow_succ];exact Nat.pow_dvd_pow 3 ib
      unfold byPlace
      rw [←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd x d,Nat.mod_mul_right_div_self]
    · unfold byPlace;rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ];exact hx))]

def hits (cs:List Nat) (i a:Nat):=total cs (qty i a)
def toll (cs:List Nat) (s i:Nat):=total cs (fun x=>T s i (byPlace x i))
theorem price (cs:List Nat) (s i:Nat) :
    toll cs s i=hits cs i 0*T s i 0 +hits cs i 1*T s i 1+hits cs i 2*T s i 2 := by
  unfold toll hits
  rw [←total_mul,←total_mul,←total_mul,←total_add,←total_add]
  apply total_eq;intro x _
  have b:byPlace x i<3:=Nat.mod_lt _ (by decide)
  rcases (show byPlace x i=0 ∨ byPlace x i=1 ∨ byPlace x i=2 by omega) with u|u|u<;>
     simp [qty,u]
def point (m i a x:Nat) (C:List Nat) :=
 if m=0 then 4-qty i a x-hits C i a else
 if qty i a x=0 then 6-2*hits C i a else 0
def bill (m x:Nat)(C:List Nat)(s:Nat):=total (List.range 7) (fun i=>
 point m i 0 x C*T s i 0+point m i 1 x C*T s i 1+point m i 2 x C*T s i 2)
theorem charge {D:List Nat} (g:Good 7 D) (m s:Nat)
    (q:∀i<7,∀a<3,point m i a x C≤hits D i a):bill m x C s ≤total D (duty s 7):=by
  rw [total_eq D _ _ (fun y z=>dutyForm s 7 y (g y z)),total_swap _ _ (fun y i=>T s i (byPlace y i))]
  apply total_le;intro i mi
  change _≤toll D s i
  rw [price]
  have k:=q i (List.mem_range.mp mi)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (k 0 (by decide))) (Nat.mul_le_mul_right _ (k 1 (by decide)))) (Nat.mul_le_mul_right _ (k 2 (by decide)))

structure EligibleCounts (x:Nat) (M L:List Nat) : Prop where
  mid:Good 7 M
  low:Good 7 L
  rich:∀i<7,∀a<3,4≤qty i a x+hits M i a+hits L i a
  depth:∀i<7,∀a<3,qty i a x=0→6≤2*hits M i a+hits L i a

def Quota (A:Family):Prop:=∀{x M L},A.ok x M L → EligibleCounts x M L
theorem middle (B:EligibleCounts x (C++M) L): Good 7 M:=fun _ m=>B.mid _ (List.mem_append.mpr (.inr m))
theorem addGood (a:Good 7 C)(b:Good 7 D):Good 7 (C++D):=by
  intro v e;rcases List.mem_append.mp e with h|h
  · exact a _ h
  exact b _ h
theorem EligibleCounts.levy (B:EligibleCounts x (C++M) L)(s t:Nat):
    bill 0 x C s + bill 1 x C t ≤
    (total M (duty s 7)+2*total M (duty t 7)) + (total L (duty s 7)+total L (duty t 7)):=by
  have p:=charge (x:=x) (C:=C) (addGood (middle B) B.low) 0 s (by
    intro i hi a ha;have r:=B.rich i hi a ha
    simp only [point,hits,total_append,if_true] at r ⊢
    omega)
  have q:=charge (x:=x) (C:=C) (addGood (addGood (middle B) (middle B)) B.low) 1 t (by
    intro i hi a ha
    by_cases k:qty i a x=0
    · have r:=B.depth i hi a ha k
      simp only [point,Nat.one_ne_zero,if_false,if_pos k,hits,total_append] at r ⊢
      omega
    simp [point,k])
  simp only [total_append] at p q
  omega
#print axioms EligibleCounts.levy
end Permit


namespace Permit
variable {A:Family}
open K3.Cut (flag)
def bars (k s t:Nat):=v7x3 k+invoice s 7+invoice t 7+invoice t 7
def pits (k s t:Nat):=v7x2 k+invoice s 7+invoice t 7

theorem highCheck (g:bounded k 511)(s t:Nat):
    bounded (bars k s t) (half-1) ∧ ∀ y<3^7,
    cell (bars k s t) y=cell (wave 7 k 7 3) y + duty s 7 y + duty t 7 y + duty t 7 y:=by
  obtain ⟨a,b⟩:=mult 7 s (by decide)
  obtain ⟨c,d⟩:=mult 7 t (by decide)
  have h:=waveBound g (by decide:7≤8) 7 3
  obtain ⟨m,e⟩:=Packet.block h a.lim (by decide)
  obtain ⟨n,j⟩:=Packet.block m c.lim (by decide)
  obtain ⟨p,q⟩:=Packet.block n c.lim (by decide)
  rw [bars,v7x3_spec]
  refine ⟨weight p (by decide),?_⟩
  intro y w;rw [q,j,e,b _ w,d _ w]
theorem lowCheck (g:bounded k 511)(s t:Nat):
    bounded (pits k s t) (half-1) ∧ ∀ y<3^7,
    cell (pits k s t) y=cell (wave 7 k 7 2) y + duty s 7 y + duty t 7 y:=by
  obtain ⟨a,b⟩:=mult 7 s (by decide)
  obtain ⟨c,d⟩:=mult 7 t (by decide)
  have h:=waveBound g (by decide:7≤8) 7 2
  obtain ⟨m,e⟩:=Packet.block h a.lim (by decide)
  obtain ⟨n,j⟩:=Packet.block m c.lim (by decide)
  rw [pits,v7x2_spec]
  refine ⟨weight n (by decide),?_⟩
  intro y w;rw [j,e,b _ w,d _ w]

theorem highSum (g:bounded k 511)(s t:Nat) (f:Good 7 M):
    total M (cell (bars k s t)) =
    sumOn M k 3 + (total M (duty s 7) + 2*total M (duty t 7)):=by
  rw [Nat.two_mul,sumOn,←total_add,←total_add,←total_add]
  apply total_eq
  intro y u;rw [(highCheck g s t).2 _ (f _ u)];omega
theorem lowSum (g:bounded k 511)(s t:Nat) (f:Good 7 L):
    total L (cell (pits k s t)) =
    sumOn L k 2 + (total L (duty s 7) + total L (duty t 7)):=by
  rw [sumOn,←total_add,←total_add]
  apply total_eq
  intro y u;rw [(lowCheck g s t).2 _ (f _ u)];omega
theorem limitScore (g:Good 7 M)(ok:bounded d (half-1))(h:∀y∈M,flag p y)
   (b:noMore p d m=true):total M (cell d)≤M.length*m:=by
  simp only [noMore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
  rw [←total_const]
  apply total_le;intro y u;exact under (h y u) ok (g y u) b.1 b.2

def credit (x:Nat)(P:List Nat)(k s t l:Nat):=
   k%(base-1)+bill 0 x P s+bill 1 x P t-(taken x P k+7*l)
def ready (k s t l:Nat):=cleanPrice k && noMore poles (pits k s t) l
theorem paid (q:Quota A) (h:A.ok x (P++M) L)(w:ready k s t l=true):
   credit x P k s t l≤total M (cell (bars k s t)):=by
  simp only [ready,Bool.and_eq_true] at w
  obtain ⟨g,d⟩:=wholePrice w.1
  have a:=prefixPayments (P:=P) (M:=M) h g
  rw [d,takenAt] at a
  have b:=q h
  have c:=b.levy s t
  have l0:=limitScore b.low (lowCheck g s t).1 (fun _ u=>inside (b.low _ u)) w.2
  rw [lowSum g s t b.low,(A.counts h).2] at l0
  rw [credit,highSum g s t (middle b)]
  omega
#print axioms paid
end Permit


namespace Permit
open K3.Cut (flag)
variable {A:Family}

structure Auction (A:Family)(x:Nat)(P:List Nat)(d w:Nat) : Prop where
  small : bounded d (half-1)
  width : w≤half
  cost : ∀{M L},A.ok x (P++M) L→w≤total M (cell d)
structure Price where
  k : Nat
  s : Nat
  t : Nat
  low : Nat
  cut : Nat
def Price.sheet (r:Price):=bars r.k r.s r.t
def Price.due (r:Price)(x:Nat)(P:List Nat):=credit x P r.k r.s r.t r.low
def Price.clean (r:Price)(x:Nat)(P:List Nat):=
  ready r.k r.s r.t r.low && decide (r.due x P≤half)
def Price.opens (r:Price)(x:Nat)(P:List Nat):=
  r.clean x P && decide (r.cut≤half) &&
  decide (r.cut=0 ∨ (6-P.length)*(r.cut-1)<r.due x P)
def Price.ends (r:Price)(x:Nat)(P:List Nat)(p:Nat):=
  r.clean x P && noMore p r.sheet r.cut &&
    decide ((6-P.length)*r.cut<r.due x P)

theorem sale (q:Quota A){r:Price} (f:r.clean x P=true):
    Auction A x P r.sheet (r.due x P):=by
  simp only [Price.clean,Bool.and_eq_true,decide_eq_true_eq] at f
  have p:=(wholePrice (show cleanPrice r.k=true from (Bool.and_eq_true _ _ |>.mp f.1).1)).1
  exact ⟨(highCheck p _ _).1,f.2,fun {_ _} h=>paid q h f.1⟩
theorem prevent (q:Quota A){r:Price}(f:Screen A x P p)(s:r.ends x P p=true):
    ¬Extension A x P:=by
  rintro ⟨M,L,a⟩
  simp only [Price.ends,Bool.and_eq_true,decide_eq_true_eq] at s
  have b:=sale (r:=r) q s.1.1
  have t:=b.cost a
  have i:=limitScore (middle (q a)) b.small (f a) s.1.2
  have c:=(A.counts a).1
  rw [List.length_append] at c;rw [show M.length=6-P.length by omega] at i
  exact Nat.not_le_of_lt s.2 (Nat.le_trans t i)

theorem Auction.large (a:Auction A x P d w)(o:First A x P d y):
    w≤(6-P.length)*cell d y:=by
  obtain ⟨M,L,r⟩:=o.1
  have s:=(A.counts r).1
  rw [List.length_append] at s
  rw [show 6-P.length=(y::M).length by omega,←total_const]
  exact Nat.le_trans (a.cost r) (total_le _ _ _ (o.upper r))

theorem Auction.next (a:Auction A x P d w)(o:First A x P d y)(g:Screen A x P p):
    Screen A x (P++[y]) (stride P d w (cell d y) p):=by
  intro M L h z m
  rw [List.append_assoc,List.singleton_append] at h
  have u:=List.mem_cons_of_mem y m
  have b:=(A.words h).2.1 z (List.mem_append.mpr (.inr u))
  have m':cell d y<half:=by have s:=a.small y;unfold half at s ⊢;omega
  have j:=hasSlot b a.small (o.upper h z u) m'
  have pm:(y::M).Perm (z::(y::M).erase z):=List.perm_cons_erase u
  have c:=A.rear h (pm.append_left P)
  have e:=a.cost c
  have n:=(A.counts c).1
  rw [List.length_append,List.length_cons] at n
  have l:=total_le ((y::M).erase z) (cell d) (fun _=>cell d y)
    (fun _ s=>o.upper h _ (pm.mem_iff.mpr (List.mem_cons_of_mem _ s)))
  rw [total_const,show ((y::M).erase z).length=5-P.length by omega] at l
  rw [total_cons] at e
  have v:=a.width
  have lift:flag (liftMask d (w-(5-P.length)*cell d y)) z:=
    (liftAt a.small b (by omega)).mpr (by omega)
  exact Cut.shared (Cut.shared (g h z u) j) lift

def Price.limit (r:Price)(x:Nat)(P:List Nat)(p:Nat):=
  normalize x P r.sheet (shortlist r.sheet p r.cut) 7
def Price.next (r:Price)(x:Nat)(P:List Nat)(p y:Nat):=
  stride P r.sheet (r.due x P) (cell r.sheet y) p
theorem nominated (q:Quota A){r:Price}(f:Screen A x P p) (s:r.opens x P=true)
    (o:First A x P r.sheet y):flag (r.limit x P p) y:=by
  simp only [Price.opens,Bool.and_eq_true,decide_eq_true_eq] at s
  have a:=sale (r:=r) q s.1.1
  have h:=a.large o
  have b:r.cut≤cell r.sheet y:=by
    by_cases j:r.cut≤cell r.sheet y
    · exact j
    have c:=Nat.mul_le_mul_left (6-P.length) (show cell r.sheet y≤r.cut-1 by omega)
    omega
  have r₁:=o.1.valid
  obtain ⟨_,_,m⟩:=o.1
  exact o.normal (Cut.shared (f m _ List.mem_cons_self) ((liftAt a.small r₁ s.1.2).mpr b)) 7
#print axioms prevent
#print axioms Auction.next
#print axioms nominated
end Permit

end K3.IceCap
