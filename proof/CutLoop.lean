import CutBase
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldCut
set_option maxHeartbeats 16000000
open K3.OldSheet K3.OldPacket
variable {k v a b m u x y r s : Nat} {H M U : List Nat}
structure Note where
  price : Nat
  mid : Nat
  low : Nat
def possible (v k r m:Nat) := m<half && (v &&& signed (chargeShift 6 k r) (m+1) == 0)
def next (v k r bill spare : Nat) :=
  v &&& signed (chargeShift 6 k r) (min half (bill-spare))
def scan (H:List Nat) (m u:Nat) : Nat → Nat → List Note → Bool
 | _,_,[]=>false
 | a,b,n::ns=>
    let k:=highPrice n.price
    let h:=fixed H k 3
    let w:=bill 6 k
    ((k &&& mask 6)==k) && possible a k 2 n.mid && possible b k 1 n.low &&
      (decide (h+m*n.mid+u*n.low < w) ||
       scan H m u (next a k 2 w (h+(m-1)*n.mid+u*n.low)) (next b k 1 w (h+m*n.mid+(u-1)*n.low)) ns)
theorem survivors (hk:bounded k 511) (hx:x<3^6) (p:flag v (key 6 x))
    (h:a≤b+income 6 k 0 x r) : flag (next v k r a b) (key 6 x) := by
  have e:=reach hk (by decide) hx r
  apply shared p
  rw [atLeast (boundedShift hk _) (keyBound _ _ hx) (Nat.min_le_left _ _),cShift]
  unfold influence at e
  omega
theorem bound (hk:bounded k 511) (g:Good 6 M) (h:In v M)
    (test:possible v k r m=true) :
    collects M k r≤M.length*m ∧ ∀ x∈M,collects M k r≤income 6 k 0 x r+(M.length-1)*m := by
  simp only [possible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  exact pool (fun _ e=>eligible hk g h test.1 test.2 e)
theorem sound (B:Can H M U) (E:In a M) (F:In b U) {ns:List Note}
    (p:scan H M.length U.length a b ns=true) : False := by
  induction ns generalizing a b with
  | nil=>cases p
  | cons n ns ih=>
    simp only [scan,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq] at p
    obtain ⟨⟨⟨sig,l⟩,r⟩,z⟩:=p
    have hk:=clean (n:=5^6) (p:=511) sig (by decide)
    have e:=paid B hk
    obtain ⟨lm,lx⟩:=bound hk B.mid E l
    obtain ⟨um,ux⟩:=bound hk B.low F r
    rcases z with z|z
    · omega
    apply ih _ _ z
    · intro x mx
      specialize lx _ mx
      exact survivors hk (B.mid _ mx) (E _ mx) (by omega)
    · intro x mx
      specialize ux _ mx
      exact survivors hk (B.low _ mx) (F _ mx) (by omega)
theorem closed (B:Can H M U) {ns:List Note}
    (p:scan H M.length U.length first first ns=true) : False :=
  sound B (fun _ m=>initial (B.mid _ m)) (fun _ u=>initial (B.low _ u)) p
#print axioms closed


def ordered (a b c:Nat):= dist 6 a b≤dist 6 a c ∧ dist 6 a c≤dist 6 b c
instance (a b c:Nat) : Decidable (ordered a b c) := by unfold ordered;infer_instance
theorem arrange (a b c:Nat) : ∃ x y z:Nat, ordered x y z ∧ List.Perm [a,b,c] [x,y,z] := by
  have h: dist 6 a b≤dist 6 a c ∧ dist 6 a c≤dist 6 b c ∨
    dist 6 a b≤dist 6 b c ∧ dist 6 b c≤dist 6 a c ∨
    dist 6 a c≤dist 6 a b ∧ dist 6 a b≤dist 6 b c ∨
    dist 6 a c≤dist 6 b c ∧ dist 6 b c≤dist 6 a b ∨
    dist 6 b c≤dist 6 a b ∧ dist 6 a b≤dist 6 a c ∨
    dist 6 b c≤dist 6 a c ∧ dist 6 a c≤dist 6 a b := by omega
  have p:List.Perm [a,b,c] [b,a,c]:=.swap _ _ _
  have q:List.Perm [a,b,c] [a,c,b]:=.cons _ (.swap _ _ _)
  rcases h with t|t|t|t|t|t
  · exact ⟨a,b,c,t,.refl _⟩
  · refine ⟨b,a,c,?_,p⟩;rw [ordered,flipDist _ b a];exact t
  · refine ⟨a,c,b,?_,q⟩;rw [ordered,flipDist _ c b];exact t
  · refine ⟨c,a,b,?_,q.trans (.swap _ _ _)⟩
    rw [ordered,flipDist _ c a,flipDist _ c b];exact t
  · refine ⟨b,c,a,?_,p.trans (.cons _ (.swap _ _ _))⟩
    rw [ordered,flipDist _ b a,flipDist _ c a];exact t
  · refine ⟨c,b,a,?_,(p.trans (.cons _ (.swap _ _ _))).trans (.swap _ _ _)⟩
    rw [ordered,flipDist _ c b,flipDist _ c a,flipDist _ b a];exact t

structure Bundle (q:Quad) (m u:Nat) : Prop where
  same : q.a=q.d
  sort : ordered q.a q.b q.c
  risk : ∃ M U,M.length=m ∧ U.length=u ∧ Can [q.a,q.b,q.c] M U
variable {q:Quad} {f:Nat→Nat}
theorem Bundle.good (B:Bundle q m u) : GoodQ (3^6) q := by
  obtain ⟨M,U,_,_,r⟩:=B.risk
  exact ⟨r.high _ (by simp),r.high _ (by simp),r.high _ (by simp),by rw [←B.same];exact r.high _ (by simp)⟩
theorem Bundle.image (B:Bundle q m u) (F:Iso 6 f) : Bundle (q.app f) m u := by
  obtain ⟨M,U,e,r,w⟩:=B.risk
  obtain ⟨l,h,k,_⟩:=B.good
  refine ⟨congrArg f B.same,?_,M.map f,U.map f,by rwa [List.length_map],by rwa [List.length_map],w.image F⟩
  simp only [ordered,Quad.app,F.dists _ _ l h,F.dists _ _ l k,F.dists _ _ h k]
  exact B.sort
def label (q:Quad) := q.b*729+q.c
def test (m u : Nat) (f:Nat→List Note) (q:Quad) := if ordered q.a q.b q.c then
    scan [q.a,q.b,q.c] m u first first (f (label q)) else true
theorem invalid {f:Nat→List Note} (a:OldSixBill.visit (test m u f) 6 OldSixBill.colors []=true)
    (B:Bundle q m u) : False := by
  obtain ⟨xs,len,ok,p⟩:=pack B.good
  obtain ⟨h,f,I,t⟩:=convert ok
  rw [len] at I
  rw [p] at t
  have b:=B.image I
  rw [t] at b
  have s:=OldSixBill.thin h b.same
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk a s l
  rw [List.append_nil] at g
  obtain ⟨j,J,w⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [w] at live
  rw [test,if_pos live.sort] at r
  obtain ⟨M,U,e,u,d⟩:=live.risk
  apply closed d (ns:=_)
  rwa [e,u]
theorem noThree {f:Nat→List Note} (a:OldSixBill.visit (test m u f) 6 OldSixBill.colors []=true)
    (B:Can H M U) (high:H.length=3) (mid:M.length=m) (low:U.length=u) : False := by
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at high
  obtain ⟨y,r,rfl⟩:=OldTwelve.pickHead (xs:=l) (by omega)
  rw [List.length_cons] at high
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp (show r.length=1 by omega)
  obtain ⟨b,c,d,s,o⟩:=arrange x y z
  exact invalid (q:=⟨b,c,d,b⟩) a ⟨rfl,s,M,U,mid,low,B.reorder o⟩
#print axioms noThree

end K3.OldCut
