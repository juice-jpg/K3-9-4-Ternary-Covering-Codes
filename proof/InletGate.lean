import InletPlace
import CovePrices
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Inlet
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 1400000
open K3.OldPacket K3.OldSheet 
variable {n m a b c d x y z w i j t s l r k p q u : Nat} {cs ds H M C D : List Nat} {f:Nat→Nat}
variable {v:Quad}
def dry (H:List Nat) (x:Nat) := counts 8 H x 2=0 ∨ 5≤counts 8 H x 0
def tags (H:List Nat) (s t:Nat) := (List.range 8).all (fun i=>(List.range 3).all (fun a=>
  (T s i a == if hits H i a=0 then 1 else 0) &&
  (T t i a == if hits H i a=2 then 0 else 1)))
def post (s a:Nat) := panel 6561 half &&& OldCut.signed (OldTide.invoice s 8) a
theorem tagEq (ok:tags H s t=true) (hx:x<3^8) :
    duty s 8 x=counts 8 H x 0 ∧ duty t 8 x+counts 8 H x 2=8 := by
  rw [dutyForm _ _ _ hx,dutyForm _ _ _ hx,counts,counts,←total_add]
  have p (i:Nat) (hi:i∈List.range 8) := List.all_eq_true.mp (List.all_eq_true.mp ok i hi)
      (byPlace x i) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [Bool.and_eq_true,beq_iff_eq] at p
  refine ⟨total_eq _ _ _ (fun i h=>(p i h).1),?_⟩
  have h:total (List.range 8) (fun _=>1) = 8:=by rw [total_const,List.length_range]
  refine Eq.trans (total_eq _ _ _ ?_) h
  intro i hi;rw [(p i hi).2,loadAt];split<;>omega

theorem posted (hx:x<3^8) (ha:a≤half) (g:a≤duty s 8 x):OldCut.flag (post s a) x:=by
  obtain ⟨b,e⟩:=OldTide.mult 8 s (by decide)
  refine OldCut.shared ?_ ((OldCut.atLeast (weight b.lim (by decide)) (by omega : x<5^6) ha).mpr ?_)
  · rw [OldCut.limb,dpanel _ _ _ (by decide),if_pos hx];exact Nat.le_refl _
  rw [e _ hx];exact g
def maskOK (k s m v:Nat) :=
 (v &&& OldCut.signed (OldTide.board 8 k s 3) (m+1) == 0)
theorem allowed {v0:Nat} (hk:bounded k 511) (hx:x<3^8) (hm:m<half)
    (flag:OldCut.flag v0 x) (good:maskOK k s m v0=true) :
    cell (OldTide.wave 8 k 8 3) x+duty s 8 x≤m:=by
  have b:=OldTide.waveBound (p:=k) hk (i:=8) (by decide) 8 3
  have i:=(OldTide.mult 8 s (by decide)).1.lim
  have t:=weight (OldPacket.block b i (by decide)).1 (by decide : OldTide.room 8+8*262143≤half-1)
  rw [←(OldTide.boardCell hk (by decide:8≤8) s 3).2 _ hx]
  exact OldCut.quota flag t (by omega) hm (beq_iff_eq.mp good)

open K3.Fair.Cove (H3)
structure Bill where
 d:Cove.Offer
 left:Nat
 right:Nat
def ready (v:Quad)(r:Bill) :=
 let k:=r.d.coins
 let s:=r.d.tax
 let m:=r.d.lim
 (k &&& panel 6561 511 == k) && decide (m < half) &&
 tags (H3 v) r.left r.right &&
 maskOK k s m (post r.left 5) && maskOK k s m (post r.right 8) &&
 decide (Cove.collected (H3 v) k 4+11*m<OldTide.due 8 k+Cove.dueTax (H3 v) s)
def Closed (v:Quad):=∀{M:List Nat},Cove.Live (H3 v) M→(∀x∈M,dry (H3 v) x)→False
theorem endBill (r:Bill) (h:ready v r=true):Closed v:=by
  intro M B wet
  simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨sig,sl⟩,ok⟩,l⟩,t⟩,z⟩:=h
  have hk:=clean (p:=511) sig (by decide)
  have pay:=B.paid hk
  have e:=B.levy r.d.tax
  have f:Cove.collected M r.d.coins 3+total M (duty r.d.tax 8)≤11*r.d.lim:=by
    rw [Cove.collected,←total_add,←B.len,←total_const]
    apply total_le;intro x mx
    have hx:=B.mid _ mx
    obtain ⟨L,R⟩:=tagEq ok hx
    rcases wet _ mx with a|a
    · exact allowed hk hx sl (posted hx (by decide) (by omega)) t
    · exact allowed hk hx sl (posted hx (by decide) (by omega)) l
  omega

structure Bunch (v:Quad):Prop where
  sort:Cove.ordered v.a v.b v.c
  same:v.a=v.d
  live:∃M,Cove.Live (H3 v) M ∧ ∀x∈M,dry (H3 v) x
theorem Bunch.good (B:Bunch v) : GoodQ (3^8) v := by
  obtain ⟨_,H,_⟩:=B.live
  exact ⟨H.high _ (by simp [H3]),H.high _ (by simp [H3]),H.high _ (by simp [H3]),by rw [←B.same];exact H.high _ (by simp [H3])⟩
theorem Bunch.image (B:Bunch v) (I:Iso 8 f) : Bunch (v.app f) := by
  obtain ⟨M,p,g⟩:=B.live
  obtain ⟨a,b,c,_⟩:=B.good
  refine ⟨?_,congrArg f B.same,M.map f,p.image I,?_⟩
  · simp only [Cove.ordered,Quad.app,I.dists _ _ a b,I.dists _ _ a c,I.dists _ _ b c]
    exact B.sort
  intro x mx
  obtain ⟨w,mw,rfl⟩:=List.mem_map.mp mx
  change dry ((H3 v).map f) (f w)
  rw [dry,moveCounts I (by decide) p.high (p.mid _ mw),moveCounts I (by decide) p.high (p.mid _ mw)]
  exact g _ mw
variable {D0:List (Nat×Nat)} {pair:Nat×Nat}
def sample (S:List (Nat×Nat))(v:Quad) :=
 if Cove.ordered v.a v.b v.c ∧ Cove.feasible (H3 v)=true ∧ Cove.profile v then
    v.a==0 && S.contains (v.b,v.c)
 else true
def Eliminated (S:List (Nat×Nat)):=∀w∈S, Closed (Cove.normal w)
theorem Eliminated.nil : Eliminated []:=by intro w m;cases m
theorem Eliminated.cons (p:Closed (Cove.normal pair)) (q:Eliminated D0) : Eliminated (pair::D0):=by
  intro x m;rcases List.mem_cons.mp m with rfl|s
  · exact p
  exact q x s
theorem close (B:Bunch v) (t:OldSixBill.visit (sample D0) 8 OldSixBill.colors []=true) (p:Eliminated D0) : False:=by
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
  obtain ⟨M,L,N⟩:=live.live
  have e:Cove.Pass (form ys):=by
    by_cases y:Cove.Pass (form ys)
    · exact y
    exact False.elim (Cove.result (v:=form ys) ⟨live.same,live.sort,⟨_,L⟩,y⟩)
  rw [sample,if_pos (And.intro live.sort (And.intro L.feasible e.2))] at r
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at r
  obtain ⟨z,m⟩:=r
  have eq:form ys=Cove.normal ((form ys).b,(form ys).c):=by
    have a:=(live.same.symm.trans z)
    rw [Cove.normal];simp only
    have g (v:Quad) (x:v.a=0)(y:v.d=0) : v=⟨0,v.b,v.c,0⟩:=by cases v;simp only at x y;simp only [x,y]
    exact g _ z a
  rw [eq] at L N
  exact p _ m L N

theorem ordered (h:Cove.Live H M) (l:H.length=3) (p:∀x∈M,dry H x) :
    ∃v:Quad,Bunch v:=by
  obtain ⟨a,b,c,e⟩:∃a b c,H=[a,b,c]:=by
    match H with
    | []=>simp at l
    | [_]=>simp at l
    | [_,_]=>simp at l
    | a::b::c::w=>
      simp only [List.length_cons] at l
      rw [List.length_eq_zero_iff.mp (by omega: w.length=0)]
      exact ⟨_,_,_,rfl⟩
  obtain ⟨x,y,z,k,u⟩:=Cove.arrange a b c
  rw [←e] at u
  refine ⟨⟨x,y,z,x⟩,k,rfl,M,h.reorder u,?_⟩
  intro w m
  have eq (i:Nat) : counts 8 [x,y,z] w i=counts 8 H w i:=by
    apply total_eq;intro t _
    rw [loadAt,loadAt,hits,hits,total_perm u]
  change dry [x,y,z] w
  rw [dry,eq,eq];exact p _ m
end K3.Fair.Inlet
