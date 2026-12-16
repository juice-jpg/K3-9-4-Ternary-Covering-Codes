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
theorem sumBlank (x a b:Nat):blank x a b<pp 2187:=by
  exact Nat.lt_of_le_of_lt Nat.and_le_right (show ones<pp 2187 by decide +kernel)
def estimate (v:Quad):Nat:=
    (blank v.a v.b v.c)%(base-1) - cell (gains v.a v.b v.c) v.d
theorem estimateExact (g:GoodQ (3^7) v):estimate v=loss v:=by
  rcases v with ⟨x,a,b,c⟩
  obtain ⟨hx,ha,hb,hc⟩:=g
  have e:=cost (blankBound x a b) (sumBlank x a b)
  rw [funds (blankBound x a b) (by decide:7≤8)] at e
  have em:total (List.range (3^7)) (cell (blank x a b)) =
       total (List.range (3^7)) (space x a b):=by
    apply total_eq;intro i m;exact blankAt hx ha hb (List.mem_range.mp m)
  rw [em,←balance x a b c] at e
  change blank x a b % (base-1) - cell (gains x a b) c=_
  rw [←e,gainsAt hx ha hb hc,Nat.add_sub_cancel]

def radial (v:Quad):=dist 7 v.a v.b+dist 7 v.a v.c+dist 7 v.a v.d
def across (v:Quad):=dist 7 v.b v.c+dist 7 v.b v.d+dist 7 v.c v.d
def spaced (v:Quad):Prop:=
  12≤radial v ∧ 8≤across v ∧ 27≤radial v+across v ∧
  3≤dist 7 v.a v.b ∧ 3≤dist 7 v.a v.c ∧ 3≤dist 7 v.a v.d ∧
  1≤dist 7 v.b v.c ∧ 1≤dist 7 v.b v.d ∧ 1≤dist 7 v.c v.d
instance (v:Quad):Decidable (spaced v):=by unfold spaced;infer_instance
def passed (v:Quad):Bool:=decide (spaced v ∧ estimate v≤750)
def Strong (v:Quad):Prop:=spaced v ∧ loss v≤750
theorem fromPass (g:GoodQ (3^7) v)(b:passed v=true):Strong v:=by
  simp only [passed,decide_eq_true_eq,estimateExact g] at b
  exact b
#print axioms fromPass

variable {A:Family}
def focus (A:Family) (x:Nat)(M L:List Nat):Family where
  ok := fun y D P => A.ok y D P ∧ ∃f,Iso 7 f ∧ f x=y ∧ (M.map f).Perm D ∧ L.map f=P
  counts := fun h=>A.counts h.1
  words := fun h=>A.words h.1
  cover := fun h=>A.cover h.1
  act := by
    intro y D P g h I
    obtain ⟨o,f,F,t,q,r⟩:=h
    exact ⟨A.act o I,g∘f,F.seq I,congrArg _ t,
      by rw [←List.map_map];exact q.map g,
      by rw [←List.map_map,r]⟩
  rear := by
    intro y D P U h p
    obtain ⟨o,f,F,t,q,r⟩:=h
    exact ⟨A.rear o p,f,F,t,q.trans p,r⟩

theorem self (u:A.ok x M L):(focus A x M L).ok x M L:=
  ⟨u,id,idIso 7,rfl,by rw [List.map_id],List.map_id L⟩
theorem prefixMap (p:(M.map f).Perm (a::C)):
    ∃y D,M.Perm (y::D) ∧ f y=a ∧ (D.map f).Perm C:=by
  obtain ⟨y,k,rfl⟩:=List.mem_map.mp (p.mem_iff.mpr List.mem_cons_self)
  have s:=List.perm_cons_erase k
  have q:= (s.map f).symm.trans p
  rw [List.map_cons] at q
  exact ⟨y,_,s,rfl,q.cons_inv⟩

theorem strongBack (g:GoodQ (3^7) v) (I:Iso 7 f) (s:Strong (v.app f)):Strong v:=by
  rw [Strong,lossIso g I] at s
  obtain ⟨a,b,c,d⟩:=g
  simpa only [Strong,spaced,radial,across,Quad.app,I.dists _ _ a b,I.dists _ _ a c,
    I.dists _ _ a d,I.dists _ _ b c,I.dists _ _ b d,I.dists _ _ c d] using s

def Sharp (x:Nat)(M:List Nat):Prop:=
    ∃a b c:Nat,∃D:List Nat,M.Perm (a::b::c::D) ∧ Strong ⟨x,a,b,c⟩
theorem liftFocus (o:A.ok x M L)(u:Best (focus A x M L) v)(s:Strong v):Sharp x M:=by
  obtain ⟨D,P,_,f,F,t,q,_⟩:=u.1
  change (M.map f).Perm (v.b::v.c::v.d::D) at q
  obtain ⟨a,G,pa,fb,q⟩:=prefixMap q
  obtain ⟨b,H,pb,fc,q⟩:=prefixMap q
  obtain ⟨c,J,pc,fd,_⟩:=prefixMap q
  have z:=pa.trans ((pb.trans (pc.cons b)).cons a)
  obtain ⟨hx,m,_⟩:=A.words o
  have hp:Good 7 (a::b::c::J):=fun _ g=>m _ (z.mem_iff.mpr g)
  have j:GoodQ (3^7) ⟨x,a,b,c⟩:=⟨hx,hp _ (by simp),hp _ (by simp),hp _ (by simp)⟩
  have e:(Quad.app ⟨x,a,b,c⟩ f)=v:=by
    simp only [Quad.app,t,fb,fc,fd]
  exact ⟨a,b,c,J,z,strongBack j F (e.symm ▸ s)⟩
#print axioms liftFocus

def detail (db:Ledger) (i:Nat) := passed (liftTag (db i))
def rounds (db:Ledger) : Nat → Nat → Bool
 | _,0=>true
 | i,n+1=>detail db i && rounds db (i+1) n
def Round (db:Ledger)(i j:Nat):=∀u,i≤u→u<j→detail db u=true
theorem roundProof {db:Ledger}(i n:Nat)(test:rounds db i n=true):Round db i (i+n):=by
  induction n generalizing i with
  | zero=>intro u a b;omega
  | succ n ih=>
    intro u a b
    rw [rounds,Bool.and_eq_true] at test
    by_cases p:i=u
    · rw [←p];exact test.1
    exact ih _ test.2 u (by omega) (by omega)
theorem attach {db:Ledger}(p:Round db i j)(q:Round db j k):Round db i k:=by
  intro u a b
  by_cases e:u<j
  · exact p _ a e
  exact q u (by omega) b
theorem govern {db:Ledger}(p:Round db 0 2893)
    (h:∃i,i<2893 ∧ Best (focus A x M L) (liftTag (db i)))(o:A.ok x M L):Sharp x M:=by
  obtain ⟨i,r,u⟩:=h
  exact liftFocus o u (fromPass u.1.good (p i (Nat.zero_le i) r))
#print axioms govern

/-- Exact seven-coordinate statement; no assumption on frequencies or distinctness. -/
structure Mix (x:Nat)(M L:List Nat): Prop where
 high:x<3^7
 mid:Good 7 M
 low:Good 7 L
 m:M.length=6
 l:L.length=7
 cover:∀t<3^7,dist 7 x t≤4 ∨ (∃y∈M,dist 7 y t≤3) ∨ (∃z∈L,dist 7 z t≤2)

theorem Mix.image (o:Mix x M L)(I:Iso 7 f):Mix (f x) (M.map f) (L.map f):=by
  have im {C:List Nat}(g:Good 7 C) : Good 7 (C.map f):=by
    intro w h;obtain ⟨y,m,rfl⟩:=List.mem_map.mp h;exact I.valid _ (g _ m)
  refine ⟨I.valid _ o.high,im o.mid,im o.low,by rw [List.length_map,o.m],by rw [List.length_map,o.l],?_⟩
  intro t ht
  obtain ⟨w,hw,rfl⟩:=I.onto _ ht
  rcases o.cover _ hw with h|⟨a,ma,h⟩|⟨a,ma,h⟩
  · exact .inl (by rwa [I.dists _ _ o.high hw])
  · exact .inr (.inl ⟨_,List.mem_map_of_mem ma,by rwa [I.dists _ _ (o.mid _ ma) hw]⟩)
  exact .inr (.inr ⟨_,List.mem_map_of_mem ma,by rwa [I.dists _ _ (o.low _ ma) hw]⟩)
theorem Mix.rearrange (o:Mix x M L)(h:M.Perm C):Mix x C L:=by
  refine ⟨o.high,fun _ m=>o.mid _ (h.mem_iff.mpr m),o.low,h.length_eq.symm.trans o.m,o.l,?_⟩
  intro t ht
  rcases o.cover t ht with n|⟨u,hu,n⟩|n
  · exact .inl n
  · exact .inr (.inl ⟨_,h.mem_iff.mp hu,n⟩)
  exact .inr (.inr n)
def allMix : Family where
 ok := Mix
 counts := fun o=>⟨o.m,o.l⟩
 words := fun o=>⟨o.high,o.mid,o.low⟩
 act := fun o I=>o.image I
 rear := fun o p=>o.rearrange p
 cover := fun o=>o.cover
theorem fromFinite {db:Ledger} (p:Round db 0 2893)
    (r:∀{A:Family} {x:Nat}{M L:List Nat},A.ok x M L→∃i,i<2893 ∧ Best A (liftTag (db i)))
    (h:Mix x M L):Sharp x M:=by
  have g:allMix.ok x M L:=h
  exact govern p (r (self g)) g
#print axioms fromFinite

end K3.IceCap
