import FjordBill
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fjord
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.Fair.Cove (H3)
open K3.Fair.Inlet (counts)
variable {n m a b c d x y z w i j t s l r k p q u : Nat} {cs ds H M C D P V U : List Nat} {f:Nat→Nat}
variable {v:Quad}
def reward (H:List Nat) (i:Nat) := total H (fun x=>if Inlet.loadAt H x i=2 then 1 else 0)
def index (n:Nat) (H:List Nat) := total H (fun x=>counts n H x 2)
theorem indexSum (n:Nat)(H:List Nat): index n H=total (List.range n) (reward H):=by
  unfold index counts reward
  exact total_swap H _ (fun x i=>if Inlet.loadAt H x i=2 then 1 else 0)
theorem indexMove (I:Iso n f) (hn:n≤8)(g:Good n H):index n (H.map f)=index n H:=by
  simp only [index,total,List.map_map,Function.comp_def]
  apply congrArg List.sum;apply List.map_inj_left.mpr
  intro x m
  exact Inlet.moveCounts I hn g (g x m) _
def Duplex (n:Nat) (H:List Nat):=∀i<n,∃a<3,hits H i a=2
theorem rewardTwo (h:∃a<3,hits [x,y,z] i a=2) : reward [x,y,z] i=2:=by
  obtain ⟨a,_,w⟩:=h
  simp only [reward,Inlet.loadAt,hits,total_cons,total_nil,qty] at w ⊢
  by_cases b:byPlace x i=a <;> by_cases c:byPlace y i=a <;> by_cases d:byPlace z i=a <;>
    simp [b,c,d] at w ⊢ <;> split <;> simp_all
theorem duplexScore (h:Duplex n [x,y,z]):index n [x,y,z]=2*n:=by
  rw [indexSum,total_eq _ _ (fun _=>2) (fun i hi=>rewardTwo (h _ (List.mem_range.mp hi))),
      total_const,List.length_range,Nat.mul_comm]
def colors := palette.filter (fun v=>reward (H3 v) 0 == 2)
theorem sticker : palette.all (fun p=>decide (reward (H3 p) 0≤2))=true:=by decide +kernel
variable {xs:List Quad}
theorem valuation (p:Quad) (h:proper xs) (g:GoodQ 3 p):
    index (xs.length+1) (H3 (form (p::xs))) =
    index xs.length (H3 (form xs))+reward (H3 p) 0:=by
  have b:=Qsmall h
  have top {x y:Nat}(_a:x<3)(c:y<3^xs.length):byPlace (dig xs.length x y) xs.length=byPlace x 0:=by
    rw [byPlace,(dig_parts x c).1];simp [byPlace]
  have low {y i:Nat}(a:Nat)(c:y<3^xs.length)(u:i<xs.length):byPlace (dig xs.length a y) i=byPlace y i:=by
    rw [←One.lowPlace _ u,(dig_parts a c).2]
  rw [indexSum,indexSum,List.range_succ,total_append,total_cons,total_nil,Nat.add_zero]
  congr 1
  · apply total_eq
    intro i hi
    have k:=List.mem_range.mp hi
    simp only [reward,H3,form,place,total_cons,total_nil,Inlet.loadAt,hits,qty, low p.a b.1 k,low p.b b.2.1 k,low p.c b.2.2.1 k]
  simp only [reward,H3,form,place,total_cons,total_nil,Inlet.loadAt,hits,qty,top g.1 b.1,top g.2.1 b.2.1,top g.2.2.1 b.2.2.1]
theorem indexTop (h:xs⊆palette) : index xs.length (H3 (form xs)) ≤ 2*xs.length:=by
  induction xs with
  |nil=>simp [indexSum,total_nil]
  |cons p xs ih=>
    obtain ⟨m,n⟩:=List.cons_subset.mp h
    have t:=of_decide_eq_true (List.all_eq_true.mp sticker _ m)
    have b:=ih n
    rw [List.length_cons,valuation p (paletteOK n) (start (paletteOK h))]
    omega
theorem thin (h:xs⊆palette)(t:index xs.length (H3 (form xs))=2*xs.length): xs⊆colors:=by
  induction xs with
  |nil=>exact List.nil_subset _
  |cons p xs ih=>
    obtain ⟨m,n⟩:=List.cons_subset.mp h
    rw [List.length_cons,valuation p (paletteOK n) (start (paletteOK h))] at t
    have a:=of_decide_eq_true (List.all_eq_true.mp sticker _ m)
    have b:=indexTop n
    exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨m,beq_iff_eq.mpr (by omega)⟩,ih n (by omega)⟩

def eligible (v:Quad):= dist 6 v.a v.c ≤ dist 6 v.b v.c ∧
  (counts 6 (H3 v) v.d 0 ≤3 ∨ counts 6 (H3 v) v.d 0=6)
instance (v:Quad) : Decidable (eligible v):=by unfold eligible;infer_instance
structure Risk (v:Quad) : Prop where
  ok:eligible v
  score:index 6 (H3 v)=12
  live:∃P V U,P.length=4 ∧ V.length=1 ∧ U.length=5 ∧ Live v P V U
theorem Risk.good (B:Risk v):GoodQ 729 v:=by obtain ⟨_,_,_,_,_,_,h⟩:=B.live;exact h.good
theorem Risk.image (B:Risk v)(I:Iso 6 f):Risk (v.app f):=by
  obtain ⟨P,V,U,p,q,r,L⟩:=B.live
  obtain ⟨a,b,c,d⟩:=B.good
  have h:=three L.good
  have m:H3 (v.app f)=(H3 v).map f:=rfl
  refine ⟨?_,?_,P.map f,V.map f,U.map f,by rw [List.length_map,p],by rw [List.length_map,q],
    by rw [List.length_map,r],L.image I⟩
  · rw [eligible,m]
    simp only [Quad.app,I.dists _ _ a c,I.dists _ _ b c,Inlet.moveCounts I (by decide) h d]
    exact B.ok
  rw [m,indexMove I (by decide) h,B.score]
def sample (p:Catalogue) (v:Quad) := if eligible v then shows v p else true
theorem close (B:Risk v) {p:Catalogue} (t:OldSixBill.visit (sample p) 6 colors []=true) (h:Verified p) : False:=by
  obtain ⟨xs,len,ok,q⟩:=pack (n:=6) B.good
  obtain ⟨a,_,I,j⟩:=convert ok
  rw [len] at I
  rw [q] at j
  have b:=B.image I
  rw [j] at b
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  have s:=thin a (by rw [l];exact b.score)
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨f,J,k⟩:=permute g (paletteOK a)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  obtain ⟨_,_,_,p,q,u,z⟩:=live.live
  rw [sample,if_pos live.ok] at r
  exact h _ r p q u z
#print axioms close
def rev (v:Quad):Quad:=⟨v.b,v.a,v.c,v.d⟩
theorem revH (v:Quad):(H3 v).Perm (H3 (rev v)):=.swap _ _ _
theorem revC (v:Quad)(m:Nat):counts 6 (H3 (rev v)) (rev v).d m=counts 6 (H3 v) v.d m:=by
  apply total_eq;intro i _
  rw [Inlet.loadAt,Inlet.loadAt,hits,hits,total_perm (revH v)];rfl
theorem Duplex.swap (h:Duplex 6 (H3 v)):Duplex 6 (H3 (rev v)):=by
  intro i hi
  obtain ⟨a,ha,t⟩:=h i hi
  exact ⟨a,ha,by rw [hits,←total_perm (revH v)];exact t⟩
theorem Demand.flip (h:Demand m v C):Demand m (rev v) C:=by
  intro i hi a ha
  rw [quota,hits,←total_perm (revH v)]
  exact h i hi a ha
theorem Live.flip (h:Live v P V U):Live (rev v) P V U:=by
  have p:(large v).Perm (large (rev v)):=.swap _ _ _
  exact ⟨h.fit.reorder p,⟨h.good.2.1,h.good.1,h.good.2.2⟩,h.all.flip,h.pit.flip,h.mate.flip⟩
theorem orient (B:Live v P V U)(p:P.length=4)(q:V.length=1)(l:U.length=5)
    (h:Duplex 6 (H3 v)) (t:counts 6 (H3 v) v.d 0≤3 ∨ counts 6 (H3 v) v.d 0=6):
    ∃v:Quad,Risk v:=by
  by_cases e:dist 6 v.a v.c≤dist 6 v.b v.c
  · exact ⟨v,⟨e,t⟩,duplexScore h,P,V,U,p,q,l,B⟩
  refine ⟨rev v,⟨(Nat.le_of_not_ge e),?_⟩,duplexScore (Duplex.swap h),P,V,U,p,q,l,B.flip⟩
  rw [revC];exact t
end K3.Fair.Fjord
