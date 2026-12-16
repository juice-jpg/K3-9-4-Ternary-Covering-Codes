import StarTape
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Tariff
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump redact preserves)
variable {minCount : Nat}
def Minimum (minCount n:Nat) (cs:List Nat) := ∀ i<n,∀ a<3,minCount≤total cs (qty i a)
def Edge (minCount n:Nat) (cs:List Nat) := ∀ x<3^n,∀ y<3^n,dist n x y=1 → minCount≤total cs (Close n x y)
theorem enoughEdge (g:Good n cs) (h:Minimum minCount n cs) : Edge minCount n cs := by
  intro x hx y hy e
  obtain ⟨i,t,a,b,p⟩:=axis hx hy e
  rw [total_eq _ _ (qty i a) (fun _ m=>p _ (g _ m))]
  exact h _ t _ b
theorem imageEdge (g:Good n cs) (h:Edge minCount n cs) (I:Iso n f) : Edge minCount n (cs.map f) := by
  intro x hx y hy e
  obtain ⟨r,u,rfl⟩:=I.onto _ hx
  obtain ⟨s,v,rfl⟩:=I.onto _ hy
  rw [I.dists _ _ u v] at e
  have t:total (cs.map f) (Close n (f r) (f s))=total cs (Close n r s) := by
    change ((cs.map f).map _).sum=(cs.map _).sum
    rw [List.map_map]
    apply congrArg List.sum;apply List.map_inj_left.mpr;intro z m
    rw [Function.comp_apply,Close,Close,I.dists _ _ u (g _ m),I.dists _ _ v (g _ m)]
  rw [t];exact h _ u _ v e
theorem image (g:Good n cs) (h:Minimum minCount n cs) (I:Iso n f) : Minimum minCount n (cs.map f) := by
  have z:=imageEdge g (enoughEdge g h) I
  have gg: Good n (cs.map f):=by
    intro x m;obtain ⟨y,my,rfl⟩:=List.mem_map.mp m;exact I.valid _ (g _ my)
  intro i hi a ha
  cases n with
  | zero=>omega
  | succ n=>
    obtain ⟨f,J,t⟩:=One.liftPlace (n:=n) (show i≤n by omega)
    obtain ⟨b,c,w⟩:=Tangent.wheel ha
    have r:0<3^n:=Nat.pow_pos (by decide)
    have p:=imageEdge gg z J _ (dbnd ha r) _ (dbnd w.second r) (by rw [dstep _ _ r r,if_neg w.ab,OldTwelve.Rich.same])
    apply Nat.le_trans p
    change (((cs.map _).map f).map _).sum≤((cs.map _).map _).sum
    rw [List.map_map (l:=cs.map _)]
    apply Nat.le_of_eq;apply congrArg List.sum;apply List.map_inj_left.mpr;intro v m
    rw [Function.comp_apply]
    have e:=t v (gg _ m)
    obtain ⟨d,u,_,k,q⟩:=split1 (J.valid _ (gg _ m))
    rw [q,(dig_parts d k).1] at e
    rw [qty,←e,Close,q,dstep _ _ r k,dstep _ _ r k]
    have ne:=w.ab
    split <;> split <;> split <;> split <;> omega
#print axioms image

theorem sameOrder (h:Minimum minCount n cs) (e:cs.Perm ds) : Minimum minCount n ds := by
  intro i hi a ha
  rw [←total_perm e];exact h i hi a ha
theorem floor (e:Minimum minCount n cs) (hi:i<n) (g:Nat→Nat) :
    minCount*(g 0+g 1+g 2)≤total cs (fun x=>g (byPlace x i)) := by
  let tax:=fun j x=>qty i j x*g j
  have earn (j:Nat) (hj:j<3) : minCount*g j≤total cs (tax j):=by
    unfold tax
    rw [total_mul];exact Nat.mul_le_mul_right _ (e i hi j hj)
  rw [Nat.mul_add,Nat.mul_add]
  have u:=Nat.add_le_add (Nat.add_le_add (earn 0 (by decide)) (earn 1 (by decide))) (earn 2 (by decide))
  rw [←total_add,←total_add] at u
  apply Nat.le_trans u;apply Nat.le_of_eq;apply total_eq
  intro x _
  have j:byPlace x i<3:=Nat.mod_lt _ (by decide)
  rcases (show byPlace x i=0 ∨ byPlace x i=1 ∨ byPlace x i=2 by omega) with p|p|p <;> simp [tax,qty,p]
theorem levy (g:Good n cs) (e:Minimum minCount n cs) (s:Nat) :
    minCount*load s n≤total cs (duty s n) := by
  rw [total_eq cs _ _ (fun x m=>dutyForm s n x (g x m))]
  rw [total_swap _ _ (fun x i=>T s i (byPlace x i)),load,←total_lmul]
  apply total_le;intro i m;exact floor e (List.mem_range.mp m) (T s i)
#print axioms levy

structure Live (H C M U:List Nat) : Prop where
  fit : OldCut.Can H (C++M) U
  full : Minimum (6-H.length) 6 (H++H++H++(C++M))
theorem Live.left (h:Live H C M U) : Good 6 C:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.mid (h:Live H C M U) : Good 6 M:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (h:Live H C M U) (I:Iso 6 f):Live (H.map f) (C.map f) (M.map f) (U.map f) := by
  have z:=h.fit.image I
  have w:=Tariff.image (One.append (One.append (One.append h.fit.high h.fit.high) h.fit.high) h.fit.mid) h.full I
  simp only [List.map_append] at z w
  exact ⟨z,by simpa only [List.length_map] using w⟩
theorem Live.reorder (h:Live H C M U) (p:H.Perm X) : Live X C M U :=
  ⟨h.fit.reorder p,by rw [←p.length_eq]; exact sameOrder h.full (((p.append p).append p).append_right (C++M))⟩
theorem Live.swap (h:Live H C M U) (p:(C++M).Perm (D++X)) : Live H D X U:=by
  refine ⟨⟨h.fit.high,(fun _ m=>h.fit.mid _ (p.mem_iff.mpr m)),h.fit.low,?_⟩,
    sameOrder h.full (p.append_left (H++H++H))⟩
  intro x hx
  rcases h.fit.cover _ hx with q|⟨y,m,g⟩|q
  · exact .inl q
  · exact .inr (.inl ⟨y,p.mem_iff.mp m,g⟩)
  · exact .inr (.inr q)
theorem Live.claim (h:Live H C M U) (mx:x∈M):Live H (x::C) (M.erase x) U :=
  h.swap (((List.perm_cons_erase mx).append_left C).trans List.perm_middle)
theorem Live.budget (h:Live H C M U) (hk:bounded k 255) (s:Nat) :
    bill 6 k+(6-H.length)*load s 6≤3*credit 6 k s 3 H+credit 6 k s 2 C+earned 6 k s 2 M+earned 6 k 0 1 U:=by
  have g:=OldCut.paid h.fit (weight hk (by decide))
  have l:=levy (One.append (One.append (One.append h.fit.high h.fit.high) h.fit.high) h.fit.mid) h.full s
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
def request (H:List Nat) (d:Charge) := bill 6 (highPrice d.price)+(6-H.length)*load d.tax 6
def locked (H C:List Nat) (d:Charge) := 3*credit 6 (highPrice d.price) d.tax 3 H+credit 6 (highPrice d.price) d.tax 2 C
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
end K3.Fair.Tariff
