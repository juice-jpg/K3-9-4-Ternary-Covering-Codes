import RelaxedRule
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Seven
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
open Relaxed (redact preserves)
def multiset (D U:List Nat):= D++D++D++D++D++U++U
def Quota (H M U:List Nat) := Tariff.Minimum 15 6 (multiset (H++M) U)
theorem fitG (hd:Good 6 D) (hu:Good 6 U) : Good 6 (multiset D U):=
  One.append (One.append (One.append (One.append (One.append (One.append hd hd) hd) hd) hd) hu) hu
theorem fitP (p:D.Perm X) : (multiset D U).Perm (multiset X U):=
  ((((p.append p).append p).append p).append p).append_right U |>.append_right U
def chargeOK (s a:Nat):= (List.range 6).all (fun i=>
  (List.range 3).all (fun j=>T (s*a) i j==T s i j*a))
theorem scaled (h:chargeOK s a=true) (g:Good 6 D) :
    total D (duty (s*a) 6)=total D (duty s 6)*a:=by
  rw [←total_mul]
  apply total_eq;intro x m
  rw [dutyForm _ _ _ (g _ m),dutyForm _ _ _ (g _ m),←total_mul]
  apply total_eq;intro i hi
  have z:=List.all_eq_true.mp h _ hi
  exact beq_iff_eq.mp (List.all_eq_true.mp z _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))

structure Live (H C M U:List Nat) : Prop where
  fit : OldCut.Can H (C++M) U
  full : Quota H (C++M) U
theorem Live.left (h:Live H C M U) : Good 6 C:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.mid (h:Live H C M U) : Good 6 M:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (h:Live H C M U) (I:Iso 6 f):Live (H.map f) (C.map f) (M.map f) (U.map f) := by
  have z:=h.fit.image I
  have w:=Tariff.image (fitG (One.append h.fit.high h.fit.mid) h.fit.low) h.full I
  unfold Quota multiset at w
  simp only [List.map_append] at z w
  exact ⟨z,w⟩
theorem Live.reorder (h:Live H C M U) (p:H.Perm X) : Live X C M U :=
  ⟨h.fit.reorder p,Tariff.sameOrder h.full (fitP (p.append_right _))⟩
theorem Live.swap (h:Live H C M U) (p:(C++M).Perm (D++X)) : Live H D X U:=by
  refine ⟨⟨h.fit.high,(fun _ m=>h.fit.mid _ (p.mem_iff.mpr m)),h.fit.low,?_⟩,
    Tariff.sameOrder h.full (fitP (p.append_left H))⟩
  intro x hx
  rcases h.fit.cover _ hx with q|⟨y,m,g⟩|q
  · exact .inl q
  · exact .inr (.inl ⟨y,p.mem_iff.mp m,g⟩)
  · exact .inr (.inr q)
theorem Live.claim (h:Live H C M U) (mx:x∈M):Live H (x::C) (M.erase x) U :=
  h.swap (((List.perm_cons_erase mx).append_left C).trans List.perm_middle)

theorem Live.budget (h:Live H C M U) (hk:bounded k 255) (s:Nat)
    (f:chargeOK s 5=true) (a:chargeOK s 2=true) :
    bill 6 k+15*load s 6≤credit 6 k (s*5) 3 H+credit 6 k (s*5) 2 C+
      earned 6 k (s*5) 2 M+earned 6 k (s*2) 1 U:=by
  have g:=OldCut.paid h.fit (weight hk (by decide))
  have l:=Tariff.levy (fitG (One.append h.fit.high h.fit.mid) h.fit.low) h.full s
  have c:=credits (s:=s*5) (r:=2) (.inr rfl) hk h.left
  have x:=credits (s:=s*5) (r:=3) (.inr rfl) hk h.fit.high
  unfold OldCut.fixed OldCut.collects at g
  simp only [multiset,total_append] at g l
  unfold credit earned gain value at c x ⊢
  simp only [total_add, scaled f h.fit.high,scaled f h.left,scaled f h.mid,scaled a h.fit.low] at c x ⊢
  omega
def Known (H C:List Nat) (m u a b:Nat) :=
  ∀ {M U},M.length=m → U.length=u → Live H C M U → Allowed 6 a M ∧ Allowed 6 b U
def Empty (H C:List Nat) (m u:Nat) := ∀ {M U},M.length=m → U.length=u → Live H C M U → False
theorem Known.start : Known H C m u (live 6) (live 6):=by
  intro M U _ _ g
  exact ⟨beginSet (.inr rfl) g.mid,beginSet (.inr rfl) g.fit.low⟩
theorem Known.claim (h:Known H C m u a b) (mx:0<m) (x:Nat):Known H (x::C) (m-1) u a b:=by
  intro M U n l g
  have t:Live H C (x::M) U:=g.swap List.perm_middle.symm
  obtain ⟨r,v⟩:=h (by rw [List.length_cons];omega : (x::M).length=m) l t
  exact ⟨(fun _ y=>r _ (List.mem_cons_of_mem _ y)),v⟩
theorem Known.without (h:Known H C m u a b) (hx:x<3^6) (r:Empty H (x::C) (m-1) u) :
    Known H C m u (zap a x) b:=by
  intro M U n l g
  obtain ⟨p,q⟩:=h n l g
  refine ⟨?_,q⟩
  intro y m
  apply safeBit (g.mid _ m) hx _ (p _ m)
  intro e;subst y
  exact r (by rw [List.length_erase_of_mem m,n]) l (g.claim m)
#print axioms Known.without
theorem Known.commute (h:Known H C m u a b) (P Q:List Jump):
    Known H C m u (redact H C a P) (redact H C b Q):=by
  intro M U n l g
  have aux (f:Nat→Nat) (I:Iso 6 f) (e:H.map f=H) (d:C.map f=C) :
      Allowed 6 a (M.map f) ∧ Allowed 6 b (U.map f):=by
    have p:=g.image I
    rw [e,d] at p
    exact h (by rwa [List.length_map]) (by rwa [List.length_map]) p
  exact ⟨preserves g.mid (fun f I e d=>(aux f I e d).1) P,
    preserves g.fit.low (fun f I e d=>(aux f I e d).2) Q⟩
#print axioms Known.commute
structure Charge where
 price : Nat
 tax : Nat
 mid : Nat
 low : Nat
def request (_H:List Nat) (d:Charge) := bill 6 (highPrice d.price)+15*load d.tax 6
def locked (H C:List Nat) (d:Charge) := credit 6 (highPrice d.price) (d.tax*5) 3 H+credit 6 (highPrice d.price) (d.tax*5) 2 C
def table (d:Charge) (r:Nat) := board 6 (highPrice d.price) (d.tax*5) r
def checked (a b:Nat) (d:Charge) :=
 let k:=highPrice d.price
 chargeOK d.tax 5 && chargeOK d.tax 2 && ((k &&& panel (5^6) 255)==k) && test a (table d 2) d.mid && test b (board 6 (highPrice d.price) (d.tax*2) 1) d.low
def trimM (H C:List Nat) (m u a:Nat) (d:Charge):=
 keep a (table d 2) (request H d) (locked H C d+(m-1)*d.mid+u*d.low)
def trimU (H C:List Nat) (m u b:Nat) (d:Charge):=
 keep b (board 6 (highPrice d.price) (d.tax*2) 1) (request H d) (locked H C d+m*d.mid+(u-1)*d.low)
theorem Known.price (w:Known H C m u a b) {d:Charge} (v:checked a b d=true) :
    (∀{M U}, M.length=m → U.length=u → Live H C M U →
       request H d≤locked H C d+m*d.mid+u*d.low) ∧
    Known H C m u (trimM H C m u a d) (trimU H C m u b d):=by
  simp only [checked,table,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨⟨⟨⟨s5,s2⟩,sig⟩,q⟩,r⟩:=v
  have hk:=clean (n:=5^6) (p:=255) sig (by decide)
  have ok:Valid 6:=.inr rfl
  constructor
  · intro M U l e t
    subst m;subst u
    obtain ⟨x,y⟩:=w rfl rfl t
    have p:=(bound ok hk t.mid x q).1
    have g:=(bound ok hk t.fit.low y r).1
    have d:=t.budget hk d.tax s5 s2
    unfold request locked;omega
  intro M U l e t
  subst m;subst u
  obtain ⟨x,y⟩:=w rfl rfl t
  obtain ⟨mx,ox⟩:=bound ok hk t.mid x q
  obtain ⟨my,oy⟩:=bound ok hk t.fit.low y r
  have z:=t.budget hk d.tax s5 s2
  constructor
  · apply survives ok hk t.mid x
    intro v mv;specialize ox v mv;unfold request locked;omega
  · apply survives ok hk t.fit.low y
    intro v mv;specialize oy v mv;unfold request locked;omega
#print axioms Known.price
inductive Tape where
 | last : Charge→Tape
 | cut : Charge→Tape→Tape
 | move : List Jump→List Jump→Tape→Tape
 | fork : Nat→Tape→Tape→Tape
def check : Tape→List Nat→List Nat→Nat→Nat→Nat→Nat→Bool
 | .last d,H,C,m,u,a,b => checked a b d && decide (locked H C d+m*d.mid+u*d.low < request H d)
 | .cut d t,H,C,m,u,a,b => checked a b d &&
     check t H C m u (trimM H C m u a d) (trimU H C m u b d)
 | .move l r t,H,C,m,u,a,b =>
     check t H C m u (redact H C a l) (redact H C b r)
 | .fork x s t,H,C,m,u,a,b => 0<m && x<729 &&
     check s H (x::C) (m-1) u a b && check t H C m u (zap a x) b
theorem sound {t:Tape} (w:Known H C m u a b) (e:check t H C m u a b=true): Empty H C m u:=by
  induction t generalizing C m a b with
  | last d=>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
    intro M U l r B
    exact Nat.not_lt_of_le ((w.price e.1).1 l r B) e.2
  | cut d t ih=>
    rw [check,Bool.and_eq_true] at e
    exact ih (w.price e.1).2 e.2
  | move l r t ih=>
    rw [check] at e;exact ih (w.commute l r) e
  | fork x s t ih jh=>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
    obtain ⟨⟨⟨h,y⟩,g⟩,r⟩:=e
    exact jh (w.without y (ih (w.claim h x) g)) r
def clearing (H:List Nat) (m u:Nat) (t:Tape) := check t H [] m u (live 6) (live 6)
theorem closed {t:Tape} (e:clearing H m u t=true):Empty H [] m u:=sound (t:=t) Known.start e
#print axioms closed
structure Risk (q:Quad) : Prop where
  same : q.a=q.d
  sorted : OldCut.ordered q.a q.b q.c
  alive : ∃M U,M.length=5 ∧ U.length=6 ∧ Live [q.a,q.b,q.c] [] M U
variable {v:Quad}
theorem Risk.good (B:Risk v) : GoodQ (3^6) v := by
  obtain ⟨M,U,_,_,r⟩:=B.alive
  exact ⟨r.fit.high _ (by simp),r.fit.high _ (by simp),r.fit.high _ (by simp),by rw [←B.same];exact r.fit.high _ (by simp)⟩
theorem Risk.image (B:Risk v) (F:Iso 6 f) : Risk (v.app f) := by
  obtain ⟨M,U,e,r,w⟩:=B.alive
  obtain ⟨l,h,k,_⟩:=B.good
  refine ⟨congrArg f B.same,?_,M.map f,U.map f,by rwa [List.length_map],by rwa [List.length_map],w.image F⟩
  simp only [OldCut.ordered,Quad.app,F.dists _ _ l h,F.dists _ _ l k,F.dists _ _ h k]
  exact B.sorted
def sample (S:List (List Nat)) (v:Quad) := if OldCut.ordered v.a v.b v.c then S.contains [v.a,v.b,v.c] else true
def Eliminated (S:List (List Nat)) := ∀ H∈S, Empty H [] 5 6
variable {S S':List (List Nat)}
theorem Eliminated.nil : Eliminated []:= by intro H m;cases m
theorem Eliminated.cons (e:Empty H [] 5 6) (l:Eliminated S):Eliminated (H::S):=by
  intro X m;rcases List.mem_cons.mp m with rfl|m
  · exact e
  · exact l _ m
theorem Eliminated.sum (e:Eliminated S) (l:Eliminated S') : Eliminated (S++S'):=by
  intro X m;rcases List.mem_append.mp m with m|m
  · exact e _ m
  · exact l _ m
theorem exclude (B:Risk v) (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S) : False:=by
  obtain ⟨xs,len,ok,p⟩:=pack B.good
  obtain ⟨h,_,I,j⟩:=convert ok
  rw [len] at I
  rw [p] at j
  have b:=B.image I
  rw [j] at b
  have s:=OldSixBill.thin h b.same
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.sorted,List.contains_iff_mem] at r
  obtain ⟨M,U,m,u,d⟩:=live.alive
  exact e _ r m u d
theorem forbidden (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S)
    (B:OldCut.Can H M U) (w:Quota H M U) (hi:H.length=3) (mi:M.length=5) (lo:U.length=6) : False:=by
  have s:Live H [] M U:=⟨B,w⟩
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨y,r,rfl⟩:=OldTwelve.pickHead (xs:=l) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp (show r.length=1 by omega)
  obtain ⟨b,c,d,o,g⟩:=OldCut.arrange x y z
  exact exclude (v:=⟨b,c,d,b⟩) ⟨rfl,o,M,U,mi,lo,s.reorder g⟩ t e
#print axioms forbidden
end K3.Fair.Seven
