import FjordPeak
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
def reloc (n:Nat)(f:Nat→Nat) (y:Nat) := f (y%3^n) + y/3^n*3^n
theorem relocateIso (I:Iso n f)(m:Nat)(h:n≤m):Iso m (reloc n f):=by
  induction m with
  | zero=>
    have a:n=0:=by omega
    subst n
    have e:f 0=0:=by have u:=I.valid 0 (by decide);omega
    have eq:reloc 0 f=id:=by funext x;simp [reloc,e,Nat.mod_one]
    rw [eq];exact idIso 0
  | succ m ih=>
    by_cases z:n≤m
    · have e:reloc n f = lift m id (reloc n f):=by
        have dv:3^n∣3^m:=Nat.pow_dvd_pow 3 z
        funext x
        simp only [lift,id_eq,reloc,dig,Nat.mod_mod_of_dvd x dv]
        have p:=Nat.mod_add_div x (3^m)
        have q:=Nat.mod_add_div x (3^n)
        have r:=Nat.mod_add_div (x%3^m) (3^n)
        rw [Nat.mod_mod_of_dvd x dv] at r
        rw [Nat.mul_comm (x/3^n),Nat.mul_comm (x/3^m),Nat.mul_comm (x%3^m/3^n)]
        omega
      rw [e]
      exact Iso.lifted idUnit (ih z)
    have e:n=m+1:=by omega
    subst n
    have eq {x:Nat} (hx:x<3^(m+1)):reloc (m+1) f x=f x:=by
      rw [reloc,Nat.mod_eq_of_lt hx,Nat.div_eq_of_lt hx,Nat.zero_mul,Nat.add_zero]
    exact ⟨fun x hx=>(eq hx).symm ▸ I.valid x hx,fun y hy=>by
      obtain ⟨x,a,e⟩:=I.onto y hy
      exact ⟨x,a,(eq a).trans e⟩,fun x y a b=>by rw [eq a,eq b,I.dists _ _ a b]⟩

def exchange (a:Nat):=if a=0 then 0 else 3-a
theorem exchangeIso : UnitIso exchange:=by
  constructor
  · intro x a;unfold exchange;split <;> omega
  · intro z a;by_cases t:z=0
    · exact ⟨0,by decide,by rw [t];rfl⟩
    exact ⟨3-z,by omega,by rw [exchange,if_neg (by omega)];omega⟩
  intro i j a b;unfold exchange;split <;> split <;> omega

/-- Adjacent inversion or 2-to-1 exchange. -/
def shuffle (i:Nat) (b:Bool) := if b then reloc (i+2) (switch i)
  else reloc (i+1) (lift i exchange id)
theorem shuffleIso {g:Bool} (h:i+(if g then 2 else 1)≤7) : Iso 7 (shuffle i g):=by
  cases g
  · exact relocateIso (Iso.lifted exchangeIso (idIso i)) 7 h
  exact relocateIso (switching i) 7 h
#print axioms shuffleIso


def stripe (u w t q:Nat):= stamp w q ((pp u-1)*pp t)
theorem striped (e:t+u≤w) (h:0<w) (q y:Nat)
    (z:flag (stripe u w t q) y) :
    cell (stripe u w t q) y=base-1 ∧ t≤y%w ∧ y%w<t+u:=by
  have low:(pp u-1)*pp t<pp w:=by
    have b: pp u-1<pp u:=by have k:=pp_pos u;omega
    have t':=Nat.mul_lt_mul_of_pos_right b (pp_pos t)
    rw [←pp_add, Nat.add_comm] at t'
    exact Nat.lt_of_lt_of_le t' (pp_mono e)
  rw [Cut.limb] at z
  unfold stripe at z ⊢
  induction q generalizing y with
  | zero=>simp [stamp,cell,half,pp] at z
  | succ q ih=>
    rw [stamp_step h,stitch low] at z ⊢
    by_cases r:y<w
    · rw [if_pos r] at z ⊢
      by_cases v:y<t
      · rw [belowShift _ v] at z;unfold half at z;omega
      have a:pp u-1=panel u (base-1):=by rw [panel,Nat.mul_comm,geom]
      have b:cell ((pp u-1)*pp t) y = (if y-t<u then base-1 else 0):=by
        conv=>lhs;arg 2;rw [show y=y-t+t by omega]
        rw [dshift,a,dpanel _ _ _ (by decide)]
      rw [b] at z ⊢
      rw [Nat.mod_eq_of_lt r]
      unfold half at z;by_cases g:y-t<u
      · rw [if_pos g];exact ⟨rfl,by omega,by omega⟩
      rw [if_neg g] at z;omega
    rw [if_neg r] at z ⊢
    have d:(y-w)%w=y%w:=by
      have g:=Nat.add_mod_right (y-w) w
      rw [Nat.sub_add_cancel (by omega)] at g
      exact g.symm
    specialize ih (y-w) z
    rwa [d] at ih

def agree (d mask z:Nat):Bool:=
  (d &&& mask) == ((d <<< (24*z)) &&& mask)
theorem corresponding (eq:agree d p z=true) (r:cell p y=base-1)(u:y=j+z):
    cell d y=cell d j:=by
  have c (a:Nat):cell (a &&& p) y=cell a y:=by
    rw [cAnd,r]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 24).trans (Nat.mod_eq_of_lt (cell_lt _ _))
  have t:=congrArg (fun n=>cell n y) (beq_iff_eq.mp eq)
  change cell (d &&& p) y=cell ((d <<< (24*z)) &&& p) y at t
  have sh:d <<< (24*z)=d*pp z:=by rw [pp,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul]
  rw [c,c,sh] at t
  exact t.trans (by rw [u,dshift])
#print axioms striped
#print axioms corresponding


inductive SwapKind where | flip | first | middle | last
def crossing : SwapKind→Bool | .flip=>false | _=>true
def posOf : SwapKind→Nat | .flip=>2 | .first=>3 | .middle=>6 | .last=>7
def sizeOfJump : SwapKind→Nat | .flip=>1 | .first=>2 | .middle=>4 | .last=>2
def up (i:Nat)(s:SwapKind) := i+(if crossing s then 2 else 1)
def jump (i:Nat)(s:SwapKind) := sizeOfJump s * 3^i
def bad (i:Nat)(s:SwapKind):Nat:=
  stripe (3^i) (3^(up i s)) (posOf s * 3^i) (3^(7-up i s))
theorem jumpMove (i:Nat) (s:SwapKind) (m:flag (bad i s) y):
    0<jump i s ∧ cell (bad i s) y=base-1 ∧ y=shuffle i (crossing s) y + jump i s:=by
  have g:0<3^i := Nat.pow_pos (by decide)
  have h:posOf s * 3^i + 3^i ≤ 3^(up i s):=by
    cases s <;> simp only [up,crossing,posOf,if_true,Bool.false_eq_true,if_false,Nat.pow_add] <;> omega
  have r:=striped h (Nat.pow_pos (by decide)) _ y m
  refine ⟨Nat.mul_pos (by cases s <;> decide) g,r.1,?_⟩
  let a:=y%(3^(up i s))
  let b:=a-posOf s*3^i
  have hb:b<3^i:=by change a-posOf s*3^i<_;have u:a<posOf s*3^i+3^i:=r.2.2;omega
  have e:a=posOf s*3^i+b:=by exact (Nat.add_sub_of_le r.2.1).symm
  have t:y=a+y/3^(up i s)*3^(up i s):=by rw [Nat.mul_comm];exact (Nat.mod_add_div _ _).symm
  have j:(if crossing s then switch i else lift i exchange id) a + jump i s=a:=by
    rw [e]
    cases s with
    | flip=>
      have o:lift i exchange id (dig i 2 b)=dig i 1 b:=lift_dig exchange id 2 hb
      change lift i exchange id (dig i 2 b)+1*3^i=dig i 2 b
      rw [o];unfold dig;omega
    | first=>
      have o:=sapply 1 (by decide:0<3) hb
      have k:3*3^i+b=dig (i+1) 1 (dig i 0 b):=by unfold dig;rw [Nat.pow_succ];omega
      change switch i (3*3^i+b)+2*3^i=3*3^i+b
      rw [k,o];unfold dig;rw [Nat.pow_succ];omega
    | middle=>
      have o:=sapply 2 (by decide:0<3) hb
      have k:6*3^i+b=dig (i+1) 2 (dig i 0 b):=by unfold dig;rw [Nat.pow_succ];omega
      change switch i (6*3^i+b)+4*3^i=6*3^i+b
      rw [k,o];unfold dig;rw [Nat.pow_succ];omega
    | last=>
      have o:=sapply 2 (by decide:1<3) hb
      have k:7*3^i+b=dig (i+1) 2 (dig i 1 b):=by unfold dig;rw [Nat.pow_succ];omega
      change switch i (7*3^i+b)+2*3^i=7*3^i+b
      rw [k,o];unfold dig;rw [Nat.pow_succ];omega
  have k:shuffle i (crossing s) y=(if crossing s then switch i else lift i exchange id) a+
      y/3^(up i s)*3^(up i s):=by cases s <;> rfl
  rw [k];omega
#print axioms jumpMove


def eraseFlags (p t:Nat) := p &&& (poles ^^^ (poles &&& t))
theorem erased (h:flag p y)(hy:y<3^7)(r:¬flag t y): flag (eraseFlags p t) y:=by
  apply Cut.shared h
  have g:=inside hy
  unfold flag at g r
  have f:t.testBit (24*y+23)=false:=Bool.eq_false_iff.mpr r
  simp only [flag,Nat.testBit_xor,Nat.testBit_and,g,f]
  rfl

def drop (x:Nat)(P:List Nat)(d p i:Nat)(s:SwapKind):Nat:=
  let f:=shuffle i (crossing s)
  if decide (up i s≤7) && (f x == x) && (P.map f == P) && agree d (bad i s) (jump i s)
    then eraseFlags p (bad i s) else p
theorem First.drop (o:First A x P d y)(h:flag p y)(i:Nat)(s:SwapKind):
    flag (drop x P d p i s) y:=by
  unfold IceCap.drop
  dsimp only
  split
  · next t=>
      apply erased h o.1.valid
      intro ar
      obtain ⟨a,b,c⟩:=jumpMove i s ar
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
      obtain ⟨⟨⟨left,fixed⟩,rows⟩,price⟩:=t
      have eq:=corresponding price b c
      have moved:Eligible A x P (shuffle i (crossing s) y):=by
        obtain ⟨M,L,r⟩:=o.1
        have w:=A.act r (shuffleIso (g:=crossing s) left)
        rw [fixed,List.map_append,rows,List.map_cons] at w
        exact ⟨_,_,w⟩
      have r:=(o.2 _ moved).2 eq.symm
      omega
  exact h

def normalize (x:Nat)(P:List Nat)(d p:Nat):Nat→Nat
 | 0=>p
 | n+1=> drop x P d (drop x P d (drop x P d (drop x P d (normalize x P d p n) n .flip)
        n .first) n .middle) n .last
theorem First.normal (o:First A x P d y)(h:flag p y)(n:Nat) :
    flag (normalize x P d p n) y:=by
  induction n with
  | zero=>exact h
  | succ n ih=>exact o.drop (o.drop (o.drop (o.drop ih n .flip) n .first) n .middle) n .last
#print axioms First.normal

end K3.IceCap
