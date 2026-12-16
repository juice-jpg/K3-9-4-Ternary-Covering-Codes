import StarLive
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Star
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
structure Jump where
 target : Nat
 moves : List Nat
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
def request (d:Charge) := bill 6 (highPrice d.price)+4*load d.tax 6
def locked (H C:List Nat) (d:Charge) := credit 6 (highPrice d.price) d.tax 3 H+credit 6 (highPrice d.price) d.tax 2 C
def table (d:Charge) (r:Nat) := board 6 (highPrice d.price) d.tax r
def checked (a b:Nat) (d:Charge) :=
 let k:=highPrice d.price
 ((k &&& panel (5^6) 255)==k) && test a (table d 2) d.mid && test b (table d 1) d.low
def trimM (H C:List Nat) (m u a:Nat) (d:Charge):=
 keep a (table d 2) (request d) (locked H C d+(m-1)*d.mid+u*d.low)
def trimU (H C:List Nat) (m u b:Nat) (d:Charge):=
 keep b (table d 1) (request d) (locked H C d+m*d.mid+(u-1)*d.low)
theorem Known.price (w:Known H C m u a b) {d:Charge} (v:checked a b d=true) :
    (∀{M U}, M.length=m → U.length=u → Live H C M U →
       request d≤locked H C d+m*d.mid+u*d.low) ∧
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
 | .last d,H,C,m,u,a,b => checked a b d && decide (locked H C d+m*d.mid+u*d.low < request d)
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
def clearing (H:List Nat) (t:Tape) := check t H [] 6 4 (live 6) (live 6)
theorem closed {t:Tape} (e:clearing H t=true):Empty H [] 6 4:=sound (t:=t) Known.start e
#print axioms closed
end K3.Fair.Star
