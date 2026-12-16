import FjordBook
import IceMeter
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
namespace Survey
open K3.Cut (flag)
variable {A:Family}{db:Ledger}{ct:Catalog}

def bits (s:Slate):Nat:=s.survivors >>> 23
def seats (s:Slate):Nat:=total (List.range (3^7)) (fun i=>if s.survivors.testBit (24*i+23)=true then 1 else 0)
def fast (s:Slate):Nat:=bits s%(base-1)
def safe (s:Slate):Bool:=decide (bits s<pp 2187) && ((bits s &&& panel 2187 1)==bits s)
theorem atSeat (s:Slate) (b:bounded (bits s) 1)(i:Nat):
   (if s.survivors.testBit (24*i+23)=true then 1 else 0)=cell (bits s) i:=by
  have t:(cell (bits s) i).testBit 0=s.survivors.testBit (24*i+23):=by
    change (((s.survivors >>> 23) >>> (24*i))%2^24).testBit 0=_
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    simp [Nat.add_comm]
  rw [← t]
  have h:=b i
  rcases (show cell (bits s) i=0 ∨ cell (bits s) i=1 by omega) with z|z <;>rw [z]<;>decide
theorem slots (s:Slate)(h:safe s=true):seats s=fast s:=by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have r:=clean (p:=1) h.2 (by decide)
  have t:=weight r (by decide:1≤511)
  rw [fast,←cost t h.1,funds t (by decide:7≤8),seats]
  exact total_eq _ _ _ (fun i _=>atSeat s r i)

structure Goal where
  missing:Nat
  hubMin:Nat
  insideMin:Nat
  hubSum:Nat
  insideSum:Nat
  six:Nat
def Fit (q:Goal) (v:Quad) :=
    q.hubMin≤dist 7 v.a v.b ∧ q.hubMin≤dist 7 v.a v.c ∧ q.hubMin≤dist 7 v.a v.d ∧
    q.insideMin≤dist 7 v.b v.c ∧ q.insideMin≤dist 7 v.b v.d ∧ q.insideMin≤dist 7 v.c v.d ∧
    q.hubSum≤radial v ∧ q.insideSum≤across v ∧ q.six≤radial v+across v
instance (q:Goal)(v:Quad):Decidable (Fit q v):=by unfold Fit;infer_instance
def Witness (q:Goal)(x:Nat)(M:List Nat):Prop:=
  ∃ a b c:Nat,∃D:List Nat,M.Perm (a::b::c::D) ∧
    Fit q ⟨x,a,b,c⟩ ∧ loss ⟨x,a,b,c⟩≤q.missing ∧
    ∀i j k:Nat,∀V:List Nat,M.Perm (i::j::k::V)→loss ⟨x,a,b,c⟩≤loss ⟨x,i,j,k⟩
def good (db:Ledger)(ct:Catalog)(q:Goal)(i:Nat):=
  safe (ct i) && ((ct i).survivors==0 ||
      decide (Fit q (liftTag (db i)) ∧ estimate (liftTag (db i))≤q.missing))
def scan (db:Ledger)(ct:Catalog)(q:Goal):Nat→Nat→Bool
 | _,0=>true
 | i,n+1=> good db ct q i && scan db ct q (i+1) n
def Checked (db:Ledger)(ct:Catalog)(q:Goal)(i j:Nat):=
  ∀k,i≤k→k<j→good db ct q k=true
variable {spec:Goal}
theorem check (i n:Nat)(h:scan db ct spec i n=true):Checked db ct spec i (i+n):=by
  induction n generalizing i with
  | zero=>intro k l u;omega
  | succ n ih=>
     rw [scan,Bool.and_eq_true] at h
     intro k l u
     by_cases e:i=k
     · rw [←e];exact h.1
     exact ih _ h.2 _ (by omega) (by omega)
theorem join (x:Checked db ct spec i j)(y:Checked db ct spec j k):Checked db ct spec i k:=by
  intro u a b
  by_cases z:u<j
  · exact x u a z
  exact y u (by omega) b
theorem fitBack (g:GoodQ (3^7) v)(I:Iso 7 f)(a:Fit spec (v.app f)):Fit spec v:=by
  obtain ⟨a₁,b,c,d⟩:=g
  simpa only [Fit,radial,across,Quad.app,I.dists _ _ a₁ b,I.dists _ _ a₁ c,
    I.dists _ _ a₁ d,I.dists _ _ b c,I.dists _ _ b d,I.dists _ _ c d] using a
theorem selected (h:A.ok x M L) (z:Best (focus A x M L) v)
    (a:Fit spec v ∧ loss v≤spec.missing):Witness spec x M:=by
  obtain ⟨D,P,_,f,F,t,q,_⟩:=z.1
  change (M.map f).Perm (v.b::v.c::v.d::D) at q
  obtain ⟨a₀,G,pa,fb,q⟩:=prefixMap q
  obtain ⟨b,H,pb,fc,q⟩:=prefixMap q
  obtain ⟨c,J,pc,fd,_⟩:=prefixMap q
  have pe:=pa.trans ((pb.trans (pc.cons b)).cons a₀)
  obtain ⟨hx,m,_⟩:=A.words h
  have hp:Good 7 (a₀::b::c::J):=fun _ g=>m _ (pe.mem_iff.mpr g)
  have j:GoodQ (3^7) ⟨x,a₀,b,c⟩:=⟨hx,hp _ (by simp),hp _ (by simp),hp _ (by simp)⟩
  have e:(Quad.app ⟨x,a₀,b,c⟩ f)=v:=by simp only [Quad.app,t,fb,fc,fd]
  have l:=a.2
  rw [←e,lossIso j F] at l
  refine ⟨a₀,b,c,J,pe,fitBack j F (e.symm ▸ a.1),l,?_⟩
  intro i k n V r
  have ready:Ready (focus A x M L) ⟨x,i,k,n⟩:=⟨V,L,(focus A x M L).rear (self h) r⟩
  have b:=z.2 _ ready
  rwa [←e,lossIso j F] at b
theorem certify (p:Checked db ct spec 0 2893)
    (u:∃ i y,i<2893∧Obstacle (focus A x M L) (liftTag (db i)) (ct i) y)
    (h:A.ok x M L):Witness spec x M:=by
  obtain ⟨i,y,l,v⟩:=u
  have g:=p i (Nat.zero_le _) l
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    estimateExact v.king.1.good] at g
  rcases g.2 with r|r
  · have a:=v.active;rw [r] at a;exact False.elim (emptyFlag a)
  exact selected h v.king r
def pairs (ct:Catalog):Nat:=total (List.range 2893) (fun i=>seats (ct i))
theorem count (p:Checked db ct spec 0 2893)
    (q:total (List.range 2893) (fun i=>fast (ct i))=n):pairs ct=n:=by
  rw [pairs,←q]
  apply total_eq
  intro i t;apply slots
  exact (Bool.and_eq_true _ _ |>.mp (p _ (Nat.zero_le _) (List.mem_range.mp t))).1
#print axioms certify
#print axioms count
end Survey

namespace Survey
variable {db:Ledger}{ct:Catalog}{spec:Goal}
def meter (ct:Catalog)(i:Nat):=total (List.range i) (fun j=>fast (ct j))
def partialCost (ct:Catalog) : Nat→Nat→Nat
  | _,0=>0
  | i,n+1=>fast (ct i)+partialCost ct (i+1) n
theorem meterNext (ct:Catalog)(i n:Nat):meter ct i+partialCost ct i n=meter ct (i+n):=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    have q:meter ct i + fast (ct i)=meter ct (i+1):=by
      rw [meter,meter,List.range_succ,total_append,total_cons,total_nil,Nat.add_zero]
    rw [partialCost,←Nat.add_assoc,q,ih,Nat.add_right_comm i 1 n,Nat.add_assoc]
def Counted (db:Ledger)(ct:Catalog)(q:Goal)(i j n:Nat):=
   Checked db ct q i j ∧ meter ct i+n=meter ct j
theorem onePart (i n:Nat)
    (t:(scan db ct spec i n && (partialCost ct i n==m))=true):
    Counted db ct spec i (i+n) m:=by
  rw [Bool.and_eq_true,beq_iff_eq] at t
  rw [←t.2];exact ⟨check _ _ t.1,meterNext _ _ _⟩
theorem plus (a:Counted db ct spec i j n)(b:Counted db ct spec j k m):
    Counted db ct spec i k (n+m):=by
  refine ⟨join a.1 b.1,?_⟩
  rw [←Nat.add_assoc,a.2,b.2]
theorem exactTotal (a:Counted db ct spec 0 2893 n):pairs ct=n:=by
  apply count a.1
  have h:=a.2.symm
  have z:meter ct 0=0:=rfl
  rw [z,Nat.zero_add] at h;exact h
#print axioms exactTotal
end Survey

end K3.IceCap
