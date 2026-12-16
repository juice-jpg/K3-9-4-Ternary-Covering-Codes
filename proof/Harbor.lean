import FjordBook
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}

variable {A:Family}
open K3.Cut (flag)
def spare (x a b:Nat):= (blank x a b)%(base-1)
theorem blankBelow (x a b:Nat):blank x a b<pp 2187:=by
  have b₁:panel 2187 1≤panel 2187 (base-1):=
    Nat.mul_le_mul_right _ (by decide)
  have e:panel 2187 (base-1)=pp 2187-1:=by rw [panel,Nat.mul_comm,geom]
  rw [e] at b₁
  exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_right b₁) (by have k:=pp_pos 2187;omega)

theorem spareAt (hx:x<3^7)(ha:a<3^7)(hb:b<3^7) :
    spare x a b= total (List.range (3^7)) (space x a b):=by
  rw [spare,←cost (blankBound x a b) (blankBelow x a b),funds (blankBound _ _ _) (by decide:7≤8)]
  apply total_eq;intro t ht;exact blankAt hx ha hb (List.mem_range.mp ht)
theorem spareSmall (x a b:Nat):spare x a b<half:=by
  rw [spare,←cost (blankBound x a b) (blankBelow x a b),funds (blankBound _ _ _) (by decide:7≤8)]
  have m:=total_le (List.range (3^7)) (cell (blank x a b)) (fun _=>511) (fun u _=>blankBound x a b u)
  rw [total_const,List.length_range] at m;exact Nat.lt_of_le_of_lt m (by decide)

def absence (v:Quad):Nat:=
    spare v.a v.b v.c-cell (gains v.a v.b v.c) v.d
theorem absenceAt (g:GoodQ (3^7) v):absence v=loss v:=by
  obtain ⟨a,b,c,d⟩:=g
  rw [absence,spareAt a b c,gainsAt a b c d]
  cases v
  exact Nat.sub_eq_of_eq_add (balance _ _ _ _).symm
theorem trio (h:A.ok x ((P++[y])++M) L)(m:i∈P)(k:z∈M):Ready A ⟨x,i,y,z⟩:=by
  obtain ⟨U,V,r⟩:=toFront h k
  rw [List.append_assoc,List.singleton_append] at r
  have a:=A.rear r ((List.perm_cons_erase m).append_right (y::z::U))
  have b:=A.rear a ((List.perm_append_comm (l₁:=P.erase i) (l₂:=y::z::U)).cons i)
  exact ⟨U++P.erase i,V,b⟩
#print axioms trio
#print axioms absenceAt


def side (v:Quad)(i y:Nat):Nat :=
    below (gains v.a i y) (spare v.a i y-absence v)
theorem Best.sideAt (o:Best A v)
   (h:A.ok v.a ((P++[y])++M) L)(m:i∈P)(k:z∈M):flag (side v i y) z:=by
  have c:=trio h m k
  have t:=o.2 _ c
  obtain ⟨u,a,b,d⟩:=c.good
  change v.a<3^7 at u;change i<3^7 at a;change y<3^7 at b;change z<3^7 at d
  have l:bounded (gains v.a i y) (half-1):=by
    rw [gains,v7x3_spec];exact sumsSmall (blankBound _ _ _) _
  apply hasSlot d l
  · rw [gainsAt u a b d,spareAt u a b,absenceAt o.1.good]
    have e:=balance v.a i y z;omega
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (spareSmall _ _ _)

def widen (v:Quad)(p y:Nat):List Nat→Nat
 | []=>p
 | i::U=>side v i y &&& widen v p y U

theorem Best.extended (o:Best A v)(s:Screen A v.a (P++[y]) p):
    Screen A v.a (P++[y]) (widen v p y P):=by
  intro M L h z m
  suffices r:∀ U:List Nat,U⊆P→flag (widen v p y U) z from r P (fun _ k=>k)
  intro U
  induction U with
  | nil=>intro _;exact s h z m
  | cons i U ih=>
    intro u
    exact Cut.shared (o.sideAt h (u List.mem_cons_self) m)
      (ih (fun _ g=>u (List.mem_cons_of_mem i g)))

def gate4 (v:Quad)(t:Slate)(y:Nat):=
   widen v (barrier v t y) y (chosen v)
theorem Obstacle.gate {t:Slate} (h:Obstacle A v t y):
    Screen A v.a (chosen v++[y]) (gate4 v t y):=
   fun {_ _}=>h.king.extended (P:=chosen v) (y:=y) h.further
#print axioms Obstacle.gate

end K3.IceCap
