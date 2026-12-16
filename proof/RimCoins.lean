import RimShell
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Rim
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
open Relaxed (redact preserves)
def shellpay (s x:Nat) := 8*income 6 s 0 x 1+12*income 6 s 0 x 2+6*income 6 s 0 x 3+income 6 s 0 x 4
theorem shell_eq (s x:Nat) : shellpay s x= total (List.range (3^6)) (fun y=>cost 6 s 0 y * fee y x):=by
  unfold shellpay income
  rw [←total_lmul,←total_lmul,←total_lmul,←total_add,←total_add,←total_add]
  apply total_eq;intro y _
  dsimp only [fee,rate]
  generalize dist 6 x y=t
  rcases (show t≤1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ 4<t by omega) with h|h|h|h|h
  · simp only [if_pos h,if_pos (show t≤2 by omega),if_pos (show t≤3 by omega),if_pos (show t≤4 by omega)];omega
  · subst t; simp;omega
  · subst t; simp;omega
  · subst t; simp
  · simp [show ¬t≤1 by omega,show ¬t≤2 by omega,show ¬t≤3 by omega,show ¬t≤4 by omega,
          show t≠2 by omega,show t≠3 by omega,show t≠4 by omega]
theorem backward (B:Safe cs) (hs:bounded s 511):bill 6 s*27≤total cs (shellpay s):=by
  have h (y:Nat) (m:y∈List.range (3^6)) :
      cost 6 s 0 y*27≤total cs (fun c=>cost 6 s 0 y * fee y c):=by
    rw [total_lmul]
    exact Nat.mul_le_mul_left _ (B _ (List.mem_range.mp m))
  rw [←budget hs (by decide : 6≤6),←total_mul]
  rw [total_eq _ (shellpay s) _ (fun x _=>shell_eq s x),total_swap _ _ (fun x y=>cost 6 s 0 y * fee y x)]
  exact total_le _ _ _ h
def bonus (s x:Nat) := 8*influence 6 s 1 x+12*influence 6 s 2 x+6*influence 6 s 3 x+influence 6 s 4 x
def reward (k s r x:Nat) := influence 6 k r x + bonus s x
def due (k s:Nat) := bill 6 k+bill 6 s*27
theorem payment (B:OldCut.Can H M U) (w:Safe (H++M++U)) (hk:bounded k 511) (hs:bounded s 511):
    due k s≤total H (reward k s 3)+total M (reward k s 2)+total U (reward k s 1):=by
  have a:=OldCut.paid B hk
  have b:=backward w hs
  rw [total_append,total_append] at b
  have lift {cs:List Nat} (g:Good 6 cs) (r:Nat):
      total cs (fun y=>income 6 k 0 y r)+total cs (shellpay s)≤total cs (reward k s r):=by
    rw [←total_add]
    apply total_le;intro x mx
    have a:=reach hk (by decide:6≤6) (g x mx) r
    have b:=reach hs (by decide:6≤6) (g x mx) 1
    have c:=reach hs (by decide:6≤6) (g x mx) 2
    have d:=reach hs (by decide:6≤6) (g x mx) 3
    have e:=reach hs (by decide:6≤6) (g x mx) 4
    dsimp only [shellpay,reward,bonus];omega
  have f:total H (influence 6 k 3)+total H (shellpay s)≤total H (reward k s 3):=by
    rw [←total_add]
    apply total_le;intro x mx
    have b:=reach hs (by decide:6≤6) (B.high x mx) 1
    have c:=reach hs (by decide:6≤6) (B.high x mx) 2
    have d:=reach hs (by decide:6≤6) (B.high x mx) 3
    have e:=reach hs (by decide:6≤6) (B.high x mx) 4
    dsimp only [shellpay,reward,bonus];omega
  have h:=lift B.mid 2
  have u:=lift B.low 1
  unfold OldCut.fixed OldCut.collects at a
  unfold due;omega
#print axioms payment
theorem thinnest (hk:bounded k 7) (hn:n≤6) (r:Nat) : bounded (kernel n r*k) (5^n*7) := by
  induction n generalizing r with
  | zero=>rw [kernel,Nat.one_mul];exact hk
  | succ n ih=>
    cases r with
    | zero=>
      rw [kernel,Nat.mul_comm]
      exact weight (shiftBound hk _) (by have p:0<5^(n+1):=Nat.pow_pos (by decide);omega)
    | succ r=>
      have t:5^n≤5^5:=Nat.pow_le_pow_right (by decide) (by omega)
      rw [step,Nat.pow_succ',Nat.mul_assoc]
      exact (OldPacket.spread n (channel n r k) (fun j=>ih (by omega) _)
        (by unfold base;omega)).1

def node (k s r:Nat):=chargeShift 6 k r+(8*chargeShift 6 s 1+12*chargeShift 6 s 2+6*chargeShift 6 s 3+chargeShift 6 s 4)
theorem representation (hk:bounded k 255) (hs:bounded s 7) (t:Nat):
    bounded (node k s t) (half-1) ∧ ∀x,cell (node k s t) (key 6 x)=reward k s t x:=by
  have high:bounded (chargeShift 6 k t) (5^6*255) :=by
    intro i;rw [cShift]; exact cheap hk (by decide:6≤6) _ _
  have lo (r:Nat):bounded (chargeShift 6 s r) (5^6*7) :=by
    intro i;rw [cShift]; exact thinnest hs (by decide:6≤6) _ _
  obtain ⟨a,e⟩:=Back.many (r:=8) (lo 1) (by decide)
  obtain ⟨b,f⟩:=Back.many (r:=12) (lo 2) (by decide)
  obtain ⟨c,g⟩:=Back.many (r:=6) (lo 3) (by decide)
  obtain ⟨d,h⟩:=OldPacket.block a b (by decide)
  obtain ⟨v,i⟩:=OldPacket.block d c (by decide)
  obtain ⟨u,j⟩:=OldPacket.block v (lo 4) (by decide)
  obtain ⟨z,m⟩:=OldPacket.block high u (by decide)
  refine ⟨weight z (by decide),?_⟩
  intro x;rw [node,m,j,i,h,e,f,g,cShift,cShift,cShift,cShift,cShift];rfl
#print axioms representation
def Quota (H M U:List Nat):=Safe (H++M++U)
structure Live (H C M U:List Nat) : Prop where
  fit : OldCut.Can H (C++M) U
  full : Quota H (C++M) U
theorem Live.left (h:Live H C M U) : Good 6 C:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inl m))
theorem Live.mid (h:Live H C M U) : Good 6 M:=fun _ m=>h.fit.mid _ (List.mem_append.mpr (.inr m))
theorem Live.image (h:Live H C M U) (I:Iso 6 f):Live (H.map f) (C.map f) (M.map f) (U.map f) := by
  have z:=h.fit.image I
  have w:=Safe.image h.full (One.append (One.append h.fit.high h.fit.mid) h.fit.low) I
  simp only [List.map_append] at z w
  exact ⟨z,w⟩
theorem Live.reorder (h:Live H C M U) (p:H.Perm X) : Live X C M U :=
  ⟨h.fit.reorder p,Safe.reorder h.full ((p.append_right _).append_right _)⟩
theorem Live.swap (h:Live H C M U) (p:(C++M).Perm (D++X)) : Live H D X U:=by
  refine ⟨⟨h.fit.high,(fun _ m=>h.fit.mid _ (p.mem_iff.mpr m)),h.fit.low,?_⟩,
    Safe.reorder h.full ((p.append_left H).append_right _)⟩
  intro x hx
  rcases h.fit.cover _ hx with q|⟨y,m,g⟩|q
  · exact .inl q
  · exact .inr (.inl ⟨y,p.mem_iff.mp m,g⟩)
  · exact .inr (.inr q)
theorem Live.claim (h:Live H C M U) (mx:x∈M):Live H (x::C) (M.erase x) U :=
  h.swap (((List.perm_cons_erase mx).append_left C).trans List.perm_middle)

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
theorem bound (hk:bounded k 255) (hs:bounded s 7)
    (g:Good 6 cs) (ok:Allowed 6 a cs) (l:test a (node k s r) t=true) :
    total cs (reward k s r)≤cs.length*t ∧
    ∀ x∈cs,total cs (reward k s r)≤reward k s r x+(cs.length-1)*t := by
  have e:Valid 6:=.inr rfl
  obtain ⟨h,c⟩:=representation hk hs r
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at l
  have p (x:Nat) (m:x∈cs) : reward k s r x≤t := by
    rw [←c x]
    exact OldCut.quota (ok x m) h (e.key (g x m)) l.1 l.2
  have u (ds:List Nat) (w:ds⊆cs) : total ds (reward k s r)≤ds.length*t:=by
    rw [←total_const];exact total_le _ _ _ (fun _ m=>p _ (w m))
  refine ⟨u _ (List.Subset.refl _),?_⟩
  intro x hx
  have v:=u (cs.erase x) (fun _ m=>List.mem_of_mem_erase m)
  rw [List.length_erase_of_mem hx] at v
  rw [total_perm (List.perm_cons_erase hx),total_cons]
  exact Nat.add_le_add_left v _
theorem survives (hk:bounded k 255) (hs:bounded s 7)
    (g:Good 6 cs) (ok:Allowed 6 a cs) (p:∀x∈cs, i≤j+reward k s r x) :
    Allowed 6 (keep a (node k s r) i j) cs := by
  have e:Valid 6:=.inr rfl
  obtain ⟨h,c⟩:=representation hk hs r
  intro x m
  apply OldCut.shared (ok x m)
  rw [OldCut.atLeast h (e.key (g _ m)) (Nat.min_le_left _ _),c x]
  have l:=p x m
  omega

structure Charge where
 price : Nat
 back : Nat
 mid : Nat
 low : Nat
def request (_H:List Nat) (d:Charge) := due (highPrice d.price) (highPrice d.back)
def costOf (d:Charge) (r:Nat):=reward (highPrice d.price) (highPrice d.back) r
def locked (H C:List Nat) (d:Charge) := total H (costOf d 3)+total C (costOf d 2)
def table (d:Charge) (r:Nat) := node (highPrice d.price) (highPrice d.back) r
def checked (a b:Nat) (d:Charge) :=
 let k:=highPrice d.price
 let s:=highPrice d.back
 ((k &&& panel (5^6) 255)==k) && ((s &&& panel (5^6) 7)==s) && test a (table d 2) d.mid && test b (table d 1) d.low
def trimM (H C:List Nat) (m u a:Nat) (d:Charge):=
 keep a (table d 2) (request H d) (locked H C d+(m-1)*d.mid+u*d.low)
def trimU (H C:List Nat) (m u b:Nat) (d:Charge):=
 keep b (table d 1) (request H d) (locked H C d+m*d.mid+(u-1)*d.low)
theorem Known.price (w:Known H C m u a b) {d:Charge} (v:checked a b d=true) :
    (∀{M U}, M.length=m → U.length=u → Live H C M U →
       request H d≤locked H C d+m*d.mid+u*d.low) ∧
    Known H C m u (trimM H C m u a d) (trimU H C m u b d):=by
  simp only [checked,table,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨⟨⟨sig,sig2⟩,q⟩,r⟩:=v
  have hk:=clean (n:=5^6) (p:=255) sig (by decide)
  have hs:=clean (n:=5^6) (p:=7) sig2 (by decide)
  have bill {M U:List Nat} (t:Live H C M U) :
      request H d≤locked H C d+total M (costOf d 2)+total U (costOf d 1):=by
    have v:=payment t.fit t.full (weight hk (by decide)) (weight hs (by decide))
    rw [total_append,←Nat.add_assoc] at v
    exact v
  constructor
  · intro M U l e t
    subst m;subst u
    obtain ⟨x,y⟩:=w rfl rfl t
    have p:=(bound hk hs t.mid x q).1
    have g:=(bound hk hs t.fit.low y r).1
    have d:=bill t
    unfold request locked costOf at *;omega
  intro M U l e t
  subst m;subst u
  obtain ⟨x,y⟩:=w rfl rfl t
  obtain ⟨mx,ox⟩:=bound hk hs t.mid x q
  obtain ⟨my,oy⟩:=bound hk hs t.fit.low y r
  have z:=bill t
  constructor
  · apply survives hk hs t.mid x
    intro v mv;specialize ox v mv;unfold request locked costOf at *;omega
  · apply survives hk hs t.fit.low y
    intro v mv;specialize oy v mv;unfold request locked costOf at *;omega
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
end K3.Fair.Rim
