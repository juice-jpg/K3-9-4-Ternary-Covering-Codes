import IceRoute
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
/-- P lists rows already fixed.  The mask must work for *all* completions of P. -/
def Extension (A:Family) (x:Nat) (P:List Nat) := ∃M L,A.ok x (P++M) L
def Screen (A:Family) (x:Nat) (P:List Nat) (p:Nat) :=
  ∀{M L},A.ok x (P++M) L→∀y∈M,flag p y
def Eligible (A:Family) (x:Nat) (P:List Nat) (y:Nat) :=
  ∃M L,A.ok x (P++(y::M)) L

theorem Best.screen (B:Best A v):Screen A v.a (chosen v) (fields v):=
  fun {_ _} o _ m=>B.mask o m
theorem Eligible.valid (h:Eligible A x P y): y<3^7:=by
  obtain ⟨_,_,o⟩:=h
  exact (A.words o).2.1 _ (List.mem_append.mpr (.inr List.mem_cons_self))

theorem toFront (h:A.ok x (P++M) L)(m:y∈M):Eligible A x P y:=
  ⟨M.erase y,L,A.rear h ((List.perm_cons_erase m).append_left P)⟩
def First (A:Family) (x:Nat) (P:List Nat) (d y:Nat):Prop:=
  Eligible A x P y ∧ ∀z,Eligible A x P z →
    cell d z≤cell d y ∧ (cell d z=cell d y→y≤z)
theorem firstExists (a:Extension A x P) (k:P.length<6) (d:Nat):
    ∃y,First A x P d y:=by
  let rank:=fun t=> (base-cell d t)*2187+t
  have e:∃y,Eligible A x P y:=by
    obtain ⟨M,L,h⟩:=a
    have z:=(A.counts h).1
    cases M with
    | nil=>simp only [List.append_nil] at z;omega
    | cons b M=>exact ⟨b,M,L,h⟩
  obtain ⟨y,u,m⟩:=minimal rank _ e
  refine ⟨y,u,?_⟩
  intro z h
  have m':=m z h
  have i:=h.valid
  have j:=u.valid
  have s:=cell_lt d z
  have t:=cell_lt d y
  unfold rank at m'
  omega
#print axioms firstExists

theorem prefixPayments (o:A.ok x (P++M) L)(hk:bounded k 511):
    due 7 k≤ cell (wave 7 k 7 4) x+sumOn P k 3+
      sumOn M k 3+sumOn L k 2:=by
  let gain:=fun r y t=>if dist 7 y t≤r then cell k t else 0
  obtain ⟨ax,ag,lg⟩:=A.words o
  have eq {P:List Nat}(g:Good 7 P) (r:Nat):
      sumOn P k r=total (List.range (3^7)) (fun t=>total P (fun y=>gain r y t)):=by
    rw [sumOn,←total_swap P _ (gain r)]
    exact total_eq _ _ _ (fun _ m=>shore hk (by decide:7≤8) (g _ m) r)
  have da:sumOn (P++M) k 3=sumOn P k 3+sumOn M k 3:=total_append _ _ _
  rw [Nat.add_assoc (cell _ x) _ _,←da,funds hk (by decide:7≤8),shore hk (by decide:7≤8) ax,
      eq ag,eq lg,←total_add,←total_add]
  apply total_le;intro w mw
  have via {y r:Nat} {us:List Nat}(m:y∈us)(h:dist 7 y w≤r):cell k w≤total us (fun z=>gain r z w):=by
    have g:=term_le_total m (fun z=>gain r z w)
    rwa [show gain r y w=cell k w from if_pos h] at g
  rcases A.cover o w (List.mem_range.mp mw) with m|⟨y,h,t⟩|⟨y,h,t⟩
  · rw [if_pos m];omega
  · have g:=via h t;omega
  have g:=via h t;omega


def taken (x:Nat)(P:List Nat)(k:Nat):=
  cell (v7x4 k) x + total P (fun z=>cell (v7x3 k) z)
theorem takenAt (x:Nat)(P:List Nat)(k:Nat):
    cell (wave 7 k 7 4) x+sumOn P k 3=taken x P k:=by
  rw [taken,v7x3_spec,v7x4_spec,sumOn]

def income (x:Nat)(P:List Nat)(k l:Nat) :=
    k%(base-1) - (taken x P k+7*l)
def accepted (k l:Nat):= cleanPrice k && noMore poles (v7x2 k) l

theorem incomeLower (a:A.ok x (P++M) L) (t:accepted k l=true):
    income x P k l ≤ sumOn M k 3:=by
  simp only [accepted,Bool.and_eq_true,v7x2_spec] at t
  obtain ⟨ok,e⟩:=wholePrice t.1
  have g:=(A.words a).2.2
  have i:=prefixPayments (P:=P) (M:=M) a ok
  have q:=noMoreSum ok g (fun _ z=>inside (g _ z)) t.2
  rw [(A.counts a).2] at q
  rw [e,takenAt] at i
  unfold income;omega
#print axioms incomeLower


theorem accepted.safe (h:accepted k l=true):bounded k 511:=
    (wholePrice (Bool.and_eq_true _ _ |>.mp h).1).1
theorem First.upper (o:First A x P d y)(m:A.ok x (P++(y::M)) L):
    ∀z∈y::M,cell d z≤cell d y:=by
  intro z u;exact (o.2 _ (toFront m u)).1
theorem allBound (u:∀z∈M,cell (v7x3 k) z≤m):sumOn M k 3≤M.length*m:=by
  rw [←total_const]
  rw [v7x3_spec] at u
  exact total_le _ _ _ u

theorem First.large (o:First A x P (v7x3 k) y) (t:accepted k l=true):
    income x P k l ≤ (6-P.length)*cell (v7x3 k) y:=by
  obtain ⟨M,L,m⟩:=o.1
  have a:=A.counts m
  rw [List.length_append] at a
  have e:(y::M).length = 6-P.length:=by omega
  rw [←e];exact Nat.le_trans (incomeLower m t) (allBound (o.upper m))

theorem First.enough (o:First A x P (v7x3 k) y) (t:accepted k l=true)
    (s:cell (v7x3 k) y≤m) (a:A.ok x (P++(y::M)) L)(u:z∈M):
    income x P k l ≤ cell (v7x3 k) z + (5-P.length)*m:=by
  have pm : (y::M).Perm (z::(y::M).erase z):=List.perm_cons_erase (List.mem_cons_of_mem _ u)
  have e:A.ok x (P++(z::(y::M).erase z)) L:=A.rear a (pm.append_left P)
  have h:=(A.counts e).1
  rw [List.length_append,List.length_cons] at h
  have v:((y::M).erase z).length = 5-P.length:=by omega
  have j:=incomeLower e t
  have upper:∀w∈(y::M).erase z,cell (v7x3 k) w≤m:=by
    intro w g
    exact Nat.le_trans (o.upper a _ (pm.mem_iff.mpr (List.mem_cons_of_mem _ g))) s
  have b:=allBound upper
  rw [v] at b
  rw [show sumOn (z::(y::M).erase z) k 3 =
      cell (v7x3 k) z+sumOn ((y::M).erase z) k 3 by rw [sumOn,sumOn,v7x3_spec,total_cons]] at j
  exact Nat.le_trans j (Nat.add_le_add_left b _)
#print axioms First.enough


def stride (P:List Nat)(d w m p:Nat) :=
    p &&& below d m &&& liftMask d (w-(5-P.length)*m)

theorem smallIncome (t:accepted k l=true):income x P k l≤half:=by
  obtain ⟨b,e⟩:=wholePrice (Bool.and_eq_true _ _ |>.mp t).1
  have f:=total_le (List.range (3^7)) (cell k) (fun _=>511) (fun i _=>b i)
  rw [total_const,List.length_range] at f
  rw [←funds b (by decide:7≤8),e] at f
  unfold income
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans f (by decide))

theorem First.further (o:First A x P (v7x3 k) y) (t:accepted k l=true)
  (f:Screen A x P p)(s:cell (v7x3 k) y≤m)(u:m<half):
  Screen A x (P++[y]) (stride P (v7x3 k) (income x P k l) m p):=by
  intro M L a z e
  rw [List.append_assoc,List.singleton_append] at a
  have j:=List.mem_cons_of_mem y e
  have b:=(A.words a).2.1 z (List.mem_append.mpr (.inr j))
  have bound:bounded (v7x3 k) (half-1):=by rw [v7x3_spec];exact sumsSmall (accepted.safe t) 3
  have h:=hasSlot b bound (Nat.le_trans (o.upper a z j) s) u
  have r:=First.enough o t s a e
  have d:income x P k l≤half:=smallIncome t
  have g:flag (liftMask (v7x3 k) (income x P k l-(5-P.length)*m)) z:=
    (liftAt bound b (by omega)).mpr (by omega)
  exact Cut.shared (Cut.shared (f a z j) h) g

def shortlist (d p c:Nat) := p &&& liftMask d c
def entry (x:Nat)(P:List Nat)(k l c:Nat):Bool:=
  accepted k l && decide (c≤half) &&
    decide (c=0 ∨ (6-P.length)*(c-1)<income x P k l)
theorem First.nominated (o:First A x P (v7x3 k) y) (f:Screen A x P p)
    (t:entry x P k l c=true):flag (shortlist (v7x3 k) p c) y:=by
  simp only [entry,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨a,b⟩,d⟩:=t
  have l:=o.large a
  have valid:=o.1.valid
  have bound:bounded (v7x3 k) (half-1):=by rw [v7x3_spec];exact sumsSmall (accepted.safe a) 3
  have e:c≤cell (v7x3 k) y:=by
    by_cases g:c≤cell (v7x3 k) y
    · exact g
    have z:=Nat.mul_le_mul_left (6-P.length) (show cell (v7x3 k) y≤c-1 by omega);omega
  obtain ⟨_,_,m⟩:=o.1
  exact Cut.shared (f m _ List.mem_cons_self) ((liftAt bound valid b).mpr e)
#print axioms First.further
#print axioms First.nominated

end K3.IceCap
