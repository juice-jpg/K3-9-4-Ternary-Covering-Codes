import PivotEnd
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Spire
set_option maxHeartbeats 18000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds M U C D : List Nat} {f:Nat→Nat}
variable {v:Quad} {e:Bool}
def H (e:Bool)(v:Quad) := if e then [v.a,v.b,v.d] else [v.b,v.d]
def tail (e:Bool)(v:Quad) := if e then [v.c] else [v.a,v.c]
def mid (e:Bool):Nat:=if e then 5 else 7
def lo (e:Bool):Nat:=if e then 5 else 3
structure Live (e:Bool)(v:Quad)(M U:List Nat):Prop where
  fit:OldCut.Can (H e v) (tail e v++M) U
  pay:Tariff.Minimum 5 6 (v.a::(H e v++(tail e v++M)++U))
  good:GoodQ (3^6) v
theorem Live.go (B:Live e v M U): Good 6 (v.a::(H e v++(tail e v++M)++U)):=by
  intro x m
  rcases List.mem_cons.mp m with rfl|p
  · exact B.good.1
  exact One.append (One.append B.fit.high B.fit.mid) B.fit.low _ p
theorem Live.fixed (B:Live e v M U):Good 6 (tail e v):=fun _ m=>B.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.more (B:Live e v M U):Good 6 M:=fun _ m=>B.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (B:Live e v M U) (I:Iso 6 f):Live e (v.app f) (M.map f) (U.map f):=by
  have r:=B.fit.image I
  have z:=Tariff.image B.go B.pay I
  have p:(H e v).map f=H e (v.app f):=by cases e <;> rfl
  have q:(tail e v).map f=tail e (v.app f):=by cases e <;> rfl
  simp only [List.map_append,List.map_cons,p,q] at r z
  exact ⟨r,z,I.valid _ B.good.1,I.valid _ B.good.2.1,I.valid _ B.good.2.2.1,I.valid _ B.good.2.2.2⟩
structure Charge where
  price:Nat
  tax:Nat
  medium:Nat
  low:Nat
def request (d:Charge) := bill 6 (highPrice d.price)+5*load d.tax 6
def lock (e:Bool)(v:Quad)(d:Charge):=
 credit 6 (highPrice d.price) d.tax 3 (H e v)+credit 6 (highPrice d.price) d.tax 2 (tail e v)+duty d.tax 6 v.a
def checked (e:Bool)(v:Quad)(d:Charge) :=
 let k:=highPrice d.price
 ((k &&& panel (5^6) 255)==k) &&
   test (live 6) (board 6 k d.tax 2) d.medium &&
   test (live 6) (board 6 k d.tax 1) d.low &&
   decide (lock e v d+mid e*d.medium+lo e*d.low < request d)
def Empty (e:Bool)(v:Quad):=∀{M U:List Nat},M.length=mid e→U.length=lo e→Live e v M U→False
theorem Live.budget (B:Live e v M U) (hk:bounded k 255) (s:Nat):
    bill 6 k+5*load s 6≤credit 6 k s 3 (H e v)+credit 6 k s 2 (tail e v)+duty s 6 v.a+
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
theorem finish (d:Charge)(h:checked e v d=true):Empty e v:=by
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
structure Risk (e:Bool)(v:Quad) : Prop where
  ab:dist 6 v.a v.b=6
  ac:dist 6 v.a v.c=6
  bc:dist 6 v.b v.c=6
  side:e=true → dist 6 v.b v.d<6
  here:∃M U:List Nat,M.length=mid e ∧ U.length=lo e ∧ Live e v M U
theorem Risk.good (h:Risk e v):GoodQ (3^6) v:=by obtain ⟨_,_,_,_,B⟩:=h.here;exact B.good
theorem Risk.image (h:Risk e v)(I:Iso 6 f):Risk e (v.app f):=by
  obtain ⟨M,U,m,u,B⟩:=h.here
  have t:=B.good
  exact ⟨(I.dists _ _ t.1 t.2.1).trans h.ab,(I.dists _ _ t.1 t.2.2.1).trans h.ac,
    (I.dists _ _ t.2.1 t.2.2.1).trans h.bc,fun j=>by
       change dist 6 (f v.b) (f v.d)<6
       rw [I.dists _ _ t.2.1 t.2.2.2];exact h.side j,
    M.map f,U.map f,(List.length_map f).trans m,(List.length_map f).trans u,B.image I⟩
def colors:=palette.filter (fun p=>p.a != p.b && p.a != p.c && p.b != p.c)
theorem top (n x y:Nat):dist n x y≤n:=by
  induction n generalizing x y with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    rw [dist]
    exact Nat.add_le_add (ih _ _) (by split <;> decide)
theorem thin {xs:List Quad}(s:xs⊆palette)(ab:dist xs.length (form xs).a (form xs).b=xs.length)
    (ac:dist xs.length (form xs).a (form xs).c=xs.length)
    (bc:dist xs.length (form xs).b (form xs).c=xs.length) : xs⊆colors:=by
  induction xs with
  |nil=>exact List.nil_subset _
  |cons a xs ih=>
    have m:=List.cons_subset.mp s
    have b:=Qsmall (paletteOK m.2)
    change dist (xs.length+1) (dig _ a.a (form xs).a) (dig _ a.b (form xs).b)=xs.length+1 at ab
    change dist (xs.length+1) (dig _ a.a (form xs).a) (dig _ a.c (form xs).c)=xs.length+1 at ac
    change dist (xs.length+1) (dig _ a.b (form xs).b) (dig _ a.c (form xs).c)=xs.length+1 at bc
    rw [dstep _ _ b.1 b.2.1] at ab
    rw [dstep _ _ b.1 b.2.2.1] at ac
    rw [dstep _ _ b.2.1 b.2.2.1] at bc
    have i:=top xs.length (form xs).a (form xs).b
    have j:=top xs.length (form xs).a (form xs).c
    have k:=top xs.length (form xs).b (form xs).c
    have x:a.a≠a.b:=by split at ab<;>omega
    have y:a.a≠a.c:=by split at ac<;>omega
    have z:a.b≠a.c:=by split at bc<;>omega
    rw [if_neg x] at ab
    rw [if_neg y] at ac
    rw [if_neg z] at bc
    exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨m.1,by simp [x,y,z]⟩,ih m.2 (by omega) (by omega) (by omega)⟩
def normal (w:Nat):Quad:=⟨0,364,728,w⟩
def sample (e:Bool)(S:List Nat)(v:Quad) :=
 if e=true → dist 6 v.b v.d<6 then v.a==0 && v.b==364 && v.c==728 && S.contains v.d else true
def Eliminated (e:Bool)(S:List Nat):=∀w∈S, Empty e (normal w)
theorem Eliminated.nil : Eliminated e []:=by intro w m;cases m
theorem Eliminated.cons (p:Empty e (normal x)) (q:Eliminated e D) : Eliminated e (x::D):=by
  intro w m;rcases List.mem_cons.mp m with rfl|s
  · exact p
  exact q w s
theorem close (B:Risk e v) (t:OldSixBill.visit (sample e D) 6 colors []=true) (p:Eliminated e D) : False:=by
  obtain ⟨xs,len,ok,q⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [q] at j
  have b:=B.image I
  rw [j] at b
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  have s:=thin h (by rw [l];exact b.ab) (by rw [l];exact b.ac) (by rw [l];exact b.bc)
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.side] at r
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at r
  obtain ⟨⟨⟨c0,c1⟩,c2⟩,inD⟩:=r
  have eq:form ys=normal (form ys).d:=by rw [normal,←c0,←c1,←c2]
  obtain ⟨M,U,m,u,z⟩:=live.here
  exact p _ inD m u (eq ▸ z)
#print axioms close
end K3.Fair.Spire
