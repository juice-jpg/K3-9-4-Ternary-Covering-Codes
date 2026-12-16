import SpireBridge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.River
set_option maxHeartbeats 18000000
open K3.OldPacket K3.OldSheet K3.Fair.Spire
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds M U C D : List Nat} {f:Nat→Nat}
variable {v:Quad} 
structure Live (v:Quad)(M U:List Nat):Prop where
  fit:OldCut.Can (H true v) (tail true v++M) U
  pay:Tariff.Minimum 6 6 (v.a::v.a::v.b::v.c::(H true v++(tail true v++M)++U))
  good:GoodQ (3^6) v
theorem Live.go (B:Live v M U): Good 6 (v.a::v.a::v.b::v.c::(H true v++(tail true v++M)++U)):=by
  intro x m
  rcases List.mem_cons.mp m with rfl|p
  · exact B.good.1
  rcases List.mem_cons.mp p with rfl|q
  · exact B.good.1
  rcases List.mem_cons.mp q with rfl|r
  · exact B.good.2.1
  rcases List.mem_cons.mp r with rfl|g
  · exact B.good.2.2.1
  exact One.append (One.append B.fit.high B.fit.mid) B.fit.low _ g
theorem Live.fixed (B:Live v M U):Good 6 (tail true v):=fun _ m=>B.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.more (B:Live v M U):Good 6 M:=fun _ m=>B.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (B:Live v M U) (I:Iso 6 f):Live (v.app f) (M.map f) (U.map f):=by
  have r:=B.fit.image I
  have z:=Tariff.image B.go B.pay I
  have p:(H true v).map f=H true (v.app f):=by rfl
  have q:(tail true v).map f=tail true (v.app f):=by rfl
  simp only [List.map_append,List.map_cons,p,q] at r z
  exact ⟨r,z,I.valid _ B.good.1,I.valid _ B.good.2.1,I.valid _ B.good.2.2.1,I.valid _ B.good.2.2.2⟩
structure Charge where
  price:Nat
  tax:Nat
  medium:Nat
  low:Nat
def request (d:Charge) := bill 6 (highPrice d.price)+6*load d.tax 6
def lock (v:Quad)(d:Charge):=
 credit 6 (highPrice d.price) d.tax 3 (H true v)+credit 6 (highPrice d.price) d.tax 2 (tail true v)+duty d.tax 6 v.a+duty d.tax 6 v.a+duty d.tax 6 v.b+duty d.tax 6 v.c
def checked (v:Quad)(d:Charge) :=
 let k:=highPrice d.price
 ((k &&& panel (5^6) 255)==k) &&
   test (live 6) (board 6 k d.tax 2) d.medium &&
   test (live 6) (board 6 k d.tax 1) d.low &&
   decide (lock v d+5*d.medium+5*d.low < request d)
def Empty (v:Quad):=∀{M U:List Nat},M.length=5→U.length=5→Live v M U→False
theorem Live.budget (B:Live v M U) (hk:bounded k 255) (s:Nat):
    bill 6 k+6*load s 6≤credit 6 k s 3 (H true v)+credit 6 k s 2 (tail true v)+duty s 6 v.a+duty s 6 v.a+duty s 6 v.b+duty s 6 v.c+
      earned 6 k s 2 M+earned 6 k s 1 U:=by
  have g:=OldCut.paid B.fit (weight hk (by decide))
  have l:=Tariff.levy B.go B.pay s
  have c:=credits (s:=s) (r:=2) (.inr rfl) hk B.fixed
  have x:=credits (s:=s) (r:=3) (.inr rfl) hk B.fit.high
  unfold OldCut.fixed OldCut.collects at g
  simp only [total_cons,total_append] at g l
  unfold credit earned gain value at c x ⊢
  simp only [total_add] at c x ⊢
  omega
theorem finish (d:Charge)(h:checked v d=true):Empty v:=by
  intro M U m u B
  simp only [checked,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨sig,p⟩,q⟩,t⟩:=h
  have hk:=clean (n:=5^6) (p:=255) sig (by decide)
  have ok:Valid 6:=.inr rfl
  have a:=(bound ok hk B.more (beginSet ok B.more) p).1
  have b:=(bound ok hk B.fit.low (beginSet ok B.fit.low) q).1
  rw [m] at a;rw [u] at b
  have z:=B.budget hk d.tax
  unfold lock request at t
  omega
#print axioms finish
def valid (v:Quad):Bool := decide (4≤dist 6 v.b v.c ∧ dist 6 v.b v.c≤5 ∧ dist 6 v.a v.d=5 ∧
    6+dist 6 v.b v.d≤dist 6 v.a v.d+dist 6 v.c v.d+dist 6 v.b v.c)
structure Risk (v:Quad) : Prop where
  ab:dist 6 v.a v.b=6
  ac:dist 6 v.a v.c=6
  side:valid v=true
  here:∃M U:List Nat,M.length=5 ∧ U.length=5 ∧ Live v M U
theorem Risk.good (h:Risk v):GoodQ (3^6) v:=by obtain ⟨_,_,_,_,B⟩:=h.here;exact B.good
theorem Risk.image (h:Risk v)(I:Iso 6 f):Risk (v.app f):=by
  obtain ⟨M,U,m,u,B⟩:=h.here
  have t:=B.good
  refine ⟨(I.dists _ _ t.1 t.2.1).trans h.ab,(I.dists _ _ t.1 t.2.2.1).trans h.ac,?_,
    M.map f,U.map f,(List.length_map f).trans m,(List.length_map f).trans u,B.image I⟩
  simp only [valid,Quad.app,I.dists _ _ t.2.1 t.2.2.1,I.dists _ _ t.1 t.2.2.2,
   I.dists _ _ t.2.1 t.2.2.2,I.dists _ _ t.2.2.1 t.2.2.2]
  exact h.side
def colors:=palette.filter (fun p=>p.a != p.b && p.a != p.c)
theorem thin {xs:List Quad}(s:xs⊆palette)(ab:dist xs.length (form xs).a (form xs).b=xs.length)
    (ac:dist xs.length (form xs).a (form xs).c=xs.length)
     : xs⊆colors:=by
  induction xs with
  |nil=>exact List.nil_subset _
  |cons a xs ih=>
    have m:=List.cons_subset.mp s
    have b:=Qsmall (paletteOK m.2)
    change dist (xs.length+1) (dig _ a.a (form xs).a) (dig _ a.b (form xs).b)=xs.length+1 at ab
    change dist (xs.length+1) (dig _ a.a (form xs).a) (dig _ a.c (form xs).c)=xs.length+1 at ac
    rw [dstep _ _ b.1 b.2.1] at ab
    rw [dstep _ _ b.1 b.2.2.1] at ac
    have i:=top xs.length (form xs).a (form xs).b
    have j:=top xs.length (form xs).a (form xs).c
    have x:a.a≠a.b:=by split at ab<;>omega
    have y:a.a≠a.c:=by split at ac<;>omega
    rw [if_neg x] at ab
    rw [if_neg y] at ac
    exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨m.1,by simp [x,y]⟩,ih m.2 (by omega) (by omega)⟩

variable {D:List (Nat×Nat)} {j:Nat×Nat}
def normal (w:Nat×Nat):Quad:=⟨0,364,w.1,w.2⟩
def sample (S:List (Nat×Nat))(v:Quad) :=
 if valid v=true then v.a==0 && v.b==364 && S.contains (v.c,v.d) else true
def Eliminated (S:List (Nat×Nat)):=∀w∈S, Empty (normal w)
theorem Eliminated.nil : Eliminated []:=by intro w m;cases m
theorem Eliminated.cons (p:Empty (normal j)) (q:Eliminated D) : Eliminated (j::D):=by
  intro w m;rcases List.mem_cons.mp m with rfl|s
  · exact p
  exact q w s
theorem close (B:Risk v) (t:OldSixBill.visit (sample D) 6 colors []=true) (p:Eliminated D) : False:=by
  obtain ⟨xs,len,ok,q⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [q] at j
  have b:=B.image I
  rw [j] at b
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  have s:=thin h (by rw [l];exact b.ab) (by rw [l];exact b.ac)
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.side] at r
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at r
  obtain ⟨⟨c0,c1⟩,inD⟩:=r
  have eq:form ys=normal ((form ys).c,(form ys).d):=by rw [normal,←c0,←c1]
  obtain ⟨M,U,m,u,z⟩:=live.here
  exact p _ inD m u (eq ▸ z)
#print axioms close
end K3.Fair.River
