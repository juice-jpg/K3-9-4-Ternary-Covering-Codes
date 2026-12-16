import CoveRule
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Cove
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1400000
open K3.OldPacket K3.OldSheet K3.OldTide
variable {n m a b c d x y z i j t s l r k p q u : Nat} {cs ds H M C D : List Nat} {f:Nat→Nat}
variable {v:Quad}
def ordered (a b c:Nat):= dist 8 a b≤dist 8 a c ∧ dist 8 a c≤dist 8 b c
instance (a b c:Nat) : Decidable (ordered a b c) := by unfold ordered;infer_instance
theorem arrange (a b c:Nat) : ∃ x y z:Nat, ordered x y z ∧ List.Perm [a,b,c] [x,y,z] := by
  have h: dist 8 a b≤dist 8 a c ∧ dist 8 a c≤dist 8 b c ∨
    dist 8 a b≤dist 8 b c ∧ dist 8 b c≤dist 8 a c ∨
    dist 8 a c≤dist 8 a b ∧ dist 8 a b≤dist 8 b c ∨
    dist 8 a c≤dist 8 b c ∧ dist 8 b c≤dist 8 a b ∨
    dist 8 b c≤dist 8 a b ∧ dist 8 a b≤dist 8 a c ∨
    dist 8 b c≤dist 8 a c ∧ dist 8 a c≤dist 8 a b := by omega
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


theorem inverse (I:Iso n f) : ∃g:Nat→Nat, Iso n g ∧ ∀x<3^n,g (f x)=x:=by
  let g:Nat→Nat:=fun x=>if h:x<3^n then Classical.choose (I.onto x h) else 0
  have ok (x:Nat) (h:x<3^n) : g x<3^n ∧ f (g x)=x := by
    dsimp only [g];rw [dif_pos h];exact Classical.choose_spec (I.onto x h)
  have u (x:Nat) (h:x<3^n) : g (f x)=x:=by
    obtain ⟨k,w⟩:=ok _ (I.valid _ h)
    apply OldTwelve.Rich.identical k h
    rw [←I.dists _ _ k h,w,OldTwelve.Rich.same]
  refine ⟨g,⟨fun x h=>(ok x h).1,fun x h=>⟨_,I.valid x h,u x h⟩,?_⟩,u⟩
  intro x y hx hy
  rw [←I.dists _ _ (ok x hx).1 (ok y hy).1,(ok x hx).2,(ok y hy).2]
theorem front (I:Iso n f) (hi:i<n) (ha:a<3) :
    ∃j<n,∃b<3,∀x<3^n,qty j b (f x)=qty i a x := by
  obtain ⟨g,J,h⟩:=inverse I
  obtain ⟨j,hj,b,hb,t⟩:=backward J hi ha
  refine ⟨j,hj,b,hb,?_⟩
  intro x hx
  have e:=t _ (I.valid _ hx)
  rwa [h _ hx,eq_comm] at e

theorem hits_total (H:List Nat) (i:Nat) : hits H i 0+hits H i 1+hits H i 2=H.length:=by
  unfold hits
  rw [←total_add,←total_add]
  have e:total H (fun _=>1)=H.length:=by rw [total_const,Nat.mul_one]
  refine Eq.trans (total_eq _ _ _ ?_) e
  intro x _
  have j:byPlace x i<3:=Nat.mod_lt _ (by decide)
  rcases (show byPlace x i=0 ∨ byPlace x i=1 ∨ byPlace x i=2 by omega) with p|p|p <;> simp [qty,p]
def feasible (H:List Nat) := (List.range 8).all (fun i=> decide (req H i 0+req H i 1+req H i 2≤11))
theorem Live.feasible (B:Live H M):Cove.feasible H=true:=by
  apply List.all_eq_true.mpr
  intro i mi
  apply decide_eq_true
  have h:=B.needM i (List.mem_range.mp mi)
  have t:=hits_total M i
  rw [B.len] at t
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide))) (Nat.le_of_eq t)

def flat (H:List Nat) := ∀i<8, ∀a<3, hits H i a≤2
def checkFlat (H:List Nat) := (List.range 8).all (fun i=>(List.range 3).all (fun a=>decide (hits H i a≤2)))
theorem flatGood (h:checkFlat H=true):flat H:=by
  intro i hi a ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) a (List.mem_range.mpr ha))
theorem flatFrom (g:Good 8 H) (I:Iso 8 f) (t:flat (H.map f)) : flat H:=by
  intro i hi a ha
  obtain ⟨j,hj,b,hb,h⟩:=front I hi ha
  have e:=t _ hj _ hb;rw [hits,recall g h] at e;exact e
def trio (x y z:Nat):= (x=2 ∧ y=7 ∧ z=7) ∨ (x=3 ∧ y=6 ∧ z=7) ∨ (x=4 ∧ y=5 ∧ z=7) ∨
  (x=4 ∧ y=6 ∧ z=6) ∨ (x=5 ∧ y=5 ∧ z=6)
instance (x y z:Nat):Decidable (trio x y z):=by unfold trio;infer_instance
def profile (v:Quad) := trio (dist 8 v.a v.b) (dist 8 v.a v.c) (dist 8 v.b v.c)
instance (v:Quad):Decidable (profile v):=by unfold profile;infer_instance
def Pass (v:Quad) := flat (H3 v) ∧ profile v
structure Risk (v:Quad) : Prop where
  same:v.a=v.d
  sort:ordered v.a v.b v.c
  live:∃ M,Live (H3 v) M
  blocked:¬Pass v
theorem Risk.good (B:Risk v) : GoodQ (3^8) v := by
  obtain ⟨M,H⟩:=B.live
  exact ⟨H.high _ (by simp [H3]),H.high _ (by simp [H3]),H.high _ (by simp [H3]),by rw [←B.same];exact H.high _ (by simp [H3])⟩
theorem Risk.image (B:Risk v) (I:Iso 8 f) : Risk (v.app f) := by
  obtain ⟨M,p⟩:=B.live
  obtain ⟨a,b,c,_⟩:=B.good
  refine ⟨congrArg f B.same,?_,⟨M.map f,p.image I⟩,?_⟩
  · simp only [ordered,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ b c]
    exact B.sort
  intro k;apply B.blocked
  refine ⟨flatFrom p.high I k.1,?_⟩
  have g:=k.2
  simp only [profile,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ b c] at g
  exact g

variable {D0:List (Nat×Nat)} {w:Nat×Nat}
def normal (w:Nat×Nat):Quad:=⟨0,w.1,w.2,0⟩
def sample (S:List (Nat×Nat))(v:Quad) :=
 if ordered v.a v.b v.c ∧ feasible (H3 v)=true then
    (checkFlat (H3 v) && decide (profile v)) || (v.a==0 && S.contains (v.b,v.c))
 else true
def Eliminated (S:List (Nat×Nat)):=∀w∈S, Empty (normal w)
theorem Eliminated.nil : Eliminated []:=by intro w m;cases m
theorem Eliminated.cons (p:Empty (normal w)) (q:Eliminated D0) : Eliminated (w::D0):=by
  intro a m;rcases List.mem_cons.mp m with rfl|s
  · exact p
  exact q a s
theorem close (B:Risk v) (t:OldSixBill.visit (sample D0) 8 OldSixBill.colors []=true) (p:Eliminated D0) : False:=by
  obtain ⟨xs,len,ok,q⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [q] at j
  have b:=B.image I
  rw [j] at b
  have l:(xs.map paint).length=8:=by rwa [List.length_map]
  have s:=OldSixBill.thin h b.same
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨f,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  obtain ⟨M,L⟩:=live.live
  rw [sample,if_pos (And.intro live.sort L.feasible)] at r
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at r
  rcases r with ⟨h1,h2⟩|⟨e,m⟩
  · exact live.blocked ⟨flatGood h1,h2⟩
  have eq:form ys=normal ((form ys).b,(form ys).c):=by
    have a:=(live.same.symm.trans e)
    rw [normal];simp only
    have s (v:Quad) (x:v.a=0)(y:v.d=0) : v=⟨0,v.b,v.c,0⟩:=by cases v; simp only at x y; simp only [x,y]
    exact s _ e a
  rw [eq] at L
  exact p _ m L
#print axioms close
end K3.Fair.Cove
