import SuffixTransfer
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Relaxed
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
structure Live (H C M U:List Nat) : Prop where
  fit : OldCut.Can H (C++M) U
  full : Tariff.Minimum (5-H.length) 6 (H++H++(C++M))
theorem Live.left (h:Live H C M U) : Good 6 C:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.mid (h:Live H C M U) : Good 6 M:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (h:Live H C M U) (I:Iso 6 f):Live (H.map f) (C.map f) (M.map f) (U.map f) := by
  have z:=h.fit.image I
  have w:=Tariff.image (One.append (One.append h.fit.high h.fit.high) h.fit.mid) h.full I
  simp only [List.map_append] at z w
  exact ⟨z,by simpa only [List.length_map] using w⟩
theorem Live.reorder (h:Live H C M U) (p:H.Perm X) : Live X C M U :=
  ⟨h.fit.reorder p,by rw [←p.length_eq]; exact Tariff.sameOrder h.full ((p.append p).append_right (C++M))⟩
theorem Live.swap (h:Live H C M U) (p:(C++M).Perm (D++X)) : Live H D X U:=by
  refine ⟨⟨h.fit.high,(fun _ m=>h.fit.mid _ (p.mem_iff.mpr m)),h.fit.low,?_⟩,
    Tariff.sameOrder h.full (p.append_left (H++H))⟩
  intro x hx
  rcases h.fit.cover _ hx with q|⟨y,m,g⟩|q
  · exact .inl q
  · exact .inr (.inl ⟨y,p.mem_iff.mp m,g⟩)
  · exact .inr (.inr q)
theorem Live.claim (h:Live H C M U) (mx:x∈M):Live H (x::C) (M.erase x) U :=
  h.swap (((List.perm_cons_erase mx).append_left C).trans List.perm_middle)
theorem Live.budget (h:Live H C M U) (hk:bounded k 255) (s:Nat) :
    bill 6 k+(5-H.length)*load s 6≤2*credit 6 k s 3 H+credit 6 k s 2 C+earned 6 k s 2 M+earned 6 k 0 1 U:=by
  have g:=OldCut.paid h.fit (weight hk (by decide))
  have l:=Tariff.levy (One.append (One.append h.fit.high h.fit.high) h.fit.mid) h.full s
  have c:=credits (s:=s) (r:=2) (.inr rfl) hk h.left
  unfold OldCut.fixed OldCut.collects at g
  simp only [total_append] at g l
  unfold credit earned gain value at c ⊢
  simp only [total_add] at c ⊢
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
def twist (d:Nat):=if d=0 then 0 else 3-d
theorem twistIso:UnitIso twist:=by
  have z (u:Nat) (e:u<3):twist (twist u)=u ∧ twist u<3:=by
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> decide
  refine ⟨fun u h=>(z u h).2,fun u h=>⟨twist u,(z u h).2,(z u h).1⟩,?_⟩
  intro x y a b
  exact ⟨fun e=>by rw [←(z x a).1,e,(z y b).1],congrArg _⟩
def negate : Nat→Nat→Nat→Nat
 | 0,_=>id
 | n+1,i=>if i=n then lift n twist id else lift n id (negate n i)
theorem negateIso (n i:Nat):Iso n (negate n i):=by
  induction n with
  | zero=>exact idIso _
  | succ n ih=>
    rw [negate]
    split
    · exact .lifted twistIso (idIso _)
    exact .lifted idUnit ih
def slide (i:Nat):=if i<5 then Star.adj i else negate 6 (i-5)
theorem slideIso (i:Nat):Iso 6 (slide i):=by
  rw [slide];split
  · exact Star.stepIso i
  exact negateIso _ _
def act : List Nat→Nat→Nat
 | []=>id
 | i::js=>act js ∘ slide i
theorem isometry (g:List Nat) : Iso 6 (act g):=by
  induction g with
  | nil=>exact idIso _
  | cons x xs ih=>exact (slideIso x).seq ih
def admitMove (H C:List Nat) (v:Nat) (r:Jump) :=
  let f:=act r.moves
  r.target<729 && H.map f==H && C.map f==C && !(bit v (f r.target))
def redact (H C:List Nat) (v:Nat) : List Jump→Nat
 | [] => v
 | j::js =>
   let out:=redact H C v js
   if admitMove H C v j then zap out j.target else out
theorem preserves {v:Nat} {G:List Nat} (g:Good 6 G)
    (ok:∀f:Nat→Nat,Iso 6 f→H.map f=H→C.map f=C→Allowed 6 v (G.map f))
    (js:List Jump) : Allowed 6 (redact H C v js) G:=by
  induction js with
  | nil=>
    have p:=ok _ (idIso 6) (by simp) (by simp)
    rw [List.map_id] at p;exact p
  | cons j js ih=>
    rw [redact]
    by_cases u:admitMove H C v j=true
    · rw [if_pos u]
      simp only [admitMove,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true'] at u
      obtain ⟨⟨⟨y,t⟩,s⟩,h⟩:=u
      intro x mx
      refine safeBit (g _ mx) y ?_ (ih x mx)
      intro k
      have a:=ok _ (isometry j.moves) t s _ (List.mem_map_of_mem mx)
      rw [k] at a
      change bit v (act j.moves j.target)=true at a
      rw [h] at a;cases a
    · rw [if_neg u];exact ih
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
def request (H:List Nat) (d:Charge) := bill 6 (highPrice d.price)+(5-H.length)*load d.tax 6
def locked (H C:List Nat) (d:Charge) := 2*credit 6 (highPrice d.price) d.tax 3 H+credit 6 (highPrice d.price) d.tax 2 C
def table (d:Charge) (r:Nat) := board 6 (highPrice d.price) d.tax r
def checked (a b:Nat) (d:Charge) :=
 let k:=highPrice d.price
 ((k &&& panel (5^6) 255)==k) && test a (table d 2) d.mid && test b (board 6 (highPrice d.price) 0 1) d.low
def trimM (H C:List Nat) (m u a:Nat) (d:Charge):=
 keep a (table d 2) (request H d) (locked H C d+(m-1)*d.mid+u*d.low)
def trimU (H C:List Nat) (m u b:Nat) (d:Charge):=
 keep b (board 6 (highPrice d.price) 0 1) (request H d) (locked H C d+m*d.mid+(u-1)*d.low)
theorem Known.price (w:Known H C m u a b) {d:Charge} (v:checked a b d=true) :
    (∀{M U}, M.length=m → U.length=u → Live H C M U →
       request H d≤locked H C d+m*d.mid+u*d.low) ∧
    Known H C m u (trimM H C m u a d) (trimU H C m u b d):=by
  simp only [checked,table,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨⟨sig,q⟩,r⟩:=v
  have hk:=clean (n:=5^6) (p:=255) sig (by decide)
  have ok:Valid 6:=.inr rfl
  constructor
  · intro M U l e t
    subst m;subst u
    obtain ⟨x,y⟩:=w rfl rfl t
    have p:=(bound ok hk t.mid x q).1
    have g:=(bound ok hk t.fit.low y r).1
    have d:=t.budget hk d.tax
    unfold request locked;omega
  intro M U l e t
  subst m;subst u
  obtain ⟨x,y⟩:=w rfl rfl t
  obtain ⟨mx,ox⟩:=bound ok hk t.mid x q
  obtain ⟨my,oy⟩:=bound ok hk t.fit.low y r
  have z:=t.budget hk d.tax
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
def Quota (H M:List Nat) := Tariff.Minimum (5-H.length) 6 (H++H++M)
structure Risk (q:Quad) : Prop where
  same : q.a=q.d
  sorted : OldCut.ordered q.a q.b q.c
  alive : ∃M U,M.length=4 ∧ U.length=7 ∧ Live [q.a,q.b,q.c] [] M U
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
def Eliminated (S:List (List Nat)) := ∀ H∈S, Empty H [] 4 7
variable {S S':List (List Nat)}
theorem Eliminated.nil : Eliminated []:= by intro H m;cases m
theorem Eliminated.cons (e:Empty H [] 4 7) (l:Eliminated S):Eliminated (H::S):=by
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
    (B:OldCut.Can H M U) (w:Quota H M) (hi:H.length=3) (mi:M.length=4) (lo:U.length=7) : False:=by
  have s:Live H [] M U:=⟨B,w⟩
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨y,r,rfl⟩:=OldTwelve.pickHead (xs:=l) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨z,rfl⟩:=List.length_eq_one_iff.mp (show r.length=1 by omega)
  obtain ⟨b,c,d,o,g⟩:=OldCut.arrange x y z
  exact exclude (v:=⟨b,c,d,b⟩) ⟨rfl,o,M,U,mi,lo,s.reorder g⟩ t e
#print axioms forbidden
namespace Pair
structure Risk (q:Quad) : Prop where
  same : q.a=q.c ∧ q.a=q.d
  alive : ∃M U,M.length=8 ∧ U.length=4 ∧ Live [q.a,q.b] [] M U
variable {v:Quad}
theorem Risk.good (B:Risk v) : GoodQ (3^6) v := by
  obtain ⟨M,U,_,_,r⟩:=B.alive
  have a:=r.fit.high v.a (by simp)
  exact ⟨a,r.fit.high _ (by simp),by rwa [←B.same.1],by rwa [←B.same.2]⟩
theorem Risk.image (B:Risk v) (F:Iso 6 f) : Risk (v.app f) := by
  obtain ⟨M,U,e,r,w⟩:=B.alive
  exact ⟨⟨congrArg f B.same.1,congrArg f B.same.2⟩,M.map f,U.map f,by rwa [List.length_map],
    by rwa [List.length_map],w.image F⟩
def sample (S:List (List Nat)) (v:Quad) := if v.a=v.c then S.contains [v.a,v.b] else true
def Eliminated (S:List (List Nat)) := ∀ H∈S, Empty H [] 8 4
variable {S S':List (List Nat)}
theorem Eliminated.nil : Eliminated []:= by intro H m;cases m
theorem Eliminated.cons (e:Empty H [] 8 4) (l:Eliminated S):Eliminated (H::S):=by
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
  have s:=OldSixBill.thin h b.same.2
  have l:(xs.map paint).length=6:=by rwa [List.length_map]
  obtain ⟨ys,g,r⟩:=OldSixBill.walk t s l
  rw [List.append_nil] at g
  obtain ⟨w,J,k⟩:=permute g (paletteOK h)
  rw [l] at J
  have live:=b.image J;rw [k] at live
  rw [sample,if_pos live.same.1,List.contains_iff_mem] at r
  obtain ⟨M,U,m,u,d⟩:=live.alive
  exact e _ r m u d
theorem forbidden (t:OldSixBill.visit (sample S) 6 OldSixBill.colors []=true) (e:Eliminated S) 
    (B:OldCut.Can H M U) (w:Quota H M) (hi:H.length=2) (mi:M.length=8) (lo:U.length=4) : False:=by
  have s:Live H [] M U:=⟨B,w⟩
  obtain ⟨x,l,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at hi
  obtain ⟨y,rfl⟩:=List.length_eq_one_iff.mp (show l.length=1 by omega)
  exact exclude (v:=⟨x,y,x,x⟩) ⟨⟨rfl,rfl⟩,M,U,mi,lo,s⟩ t e
def pairs : List (List Nat):=[[0,0],[0,243],[0,324],[0,351],[0,360],[0,363],[0,364]]
theorem sweep : OldSixBill.visit (sample pairs) 6 OldSixBill.colors []=true:=by decide +kernel
#print axioms forbidden
#print axioms sweep
end Pair
end K3.Fair.Relaxed
