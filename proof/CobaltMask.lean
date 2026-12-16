import MosaicMask
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Reef
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
namespace Marks
open K3.Fair.Lagoon (Price within panel7)
def eraseMany (t : Nat) : List Nat → Nat
 | []=>t
 | a::l=>eraseMany t l ^^^ 2^(24*a+23)
def Denied (v:Quad) : List Nat → Prop
 | []=>True
 | a::l=>Ruled v a ∧ Denied v l
theorem keptMany (h:flag t w) (B:Live (row v++M) L) (m:w∈M) (a:Denied v D) :
    flag (eraseMany t D) w:=by
  induction D with
  | nil=>exact h
  | cons x d ih=>
    have j:=ih a.2
    have e:=gone a.1 B m
    unfold flag at *
    rw [eraseMany,Nat.testBit_xor,Nat.testBit_two_pow,j,decide_eq_false (by omega)]
    rfl
theorem dropMany (t:Plan) (d:Price) (a:Denied v D)
    (e:(ordered s v t && ready (row v) (eraseMany (sanitize t) D) d)=true) (h:Layer s):Empty v:=by
  obtain ⟨p,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact paid B d (fun _ m=>keptMany (clearFlag h B p m) B m a) ok
theorem fifthMask (t:Plan)(p:Price)
    (e:(ordered s v t && ready (row v++[x]) (sanitize t) p)=true) (h:Layer s) : Ruled v x:=by
  obtain ⟨a,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  intro M L B
  have r:Live (row v++(x::M)) L:=by simpa only [List.append_assoc,List.singleton_append] using B
  exact paid B p (fun _ m=>clearFlag h r a (List.mem_cons_of_mem _ m)) ok
#print axioms dropMany
#print axioms fifthMask
end Marks
namespace Marks
def ride (b:Nat→Nat) (n:Nat) : Nat→Nat→Nat
 | 0=>b
 | r+1=>OldSheet.lift (n+r) id (ride b n r)
theorem riding (g:Iso n f) (r:Nat) : Iso (n+r) (ride f n r):=by
  induction r with
  | zero=>exact g
  | succ r ih=>exact Iso.lifted idUnit ih
def swap12 (d:Nat) := if d=0 then 0 else 3-d
theorem change12:UnitIso swap12:=by
  constructor
  · intro a u;unfold swap12;split <;>omega
  · intro a u
    refine ⟨swap12 a,?_,?_⟩
    · unfold swap12;split <;> omega
    unfold swap12;split <;> split <;> omega
  intro a b u v
  unfold swap12;split <;> split <;> omega
def alter (n:Nat) (x:Nat) :=ride (OldSheet.lift n swap12 id) (n+1) (6-n) x
def exchange (n:Nat) (x:Nat) :=ride (switch n) (n+2) (5-n) x
theorem alterIso (a:n<7) : Iso 7 (alter n):=by
  unfold alter
  have r:=riding (Iso.lifted change12 (idIso n)) (6-n)
  rw [show n+1+(6-n)=7 by omega] at r
  exact r
theorem exchangeIso (a:n<6) : Iso 7 (exchange n):=by
  unfold exchange
  have r:=riding (switching n) (5-n)
  rw [show n+2+(5-n)=7 by omega] at r
  exact r
def turnAt (j:Nat) :=if j<6 then exchange j else if j<13 then alter (j-6) else id
theorem turning (j:Nat):Iso 7 (turnAt j):=by
  unfold turnAt;split
  · exact exchangeIso (by omega)
  split
  · exact alterIso (by omega)
  exact idIso _
theorem liftFifth (e:Ruled v y)(I:Iso 7 f)(q:Quad.app v f=v)(z:f x=y):Ruled v x:=by
  intro M L B
  apply e (M.map f) (L.map f)
  have u:=B.image I
  have a:(row v).map f=row v:=congrArg row q
  simpa only [List.map_append,a,List.map_cons,List.map_nil,z] using u
def rolls (v:Quad)(j x y:Nat):Bool:=
  decide (v.app (turnAt j)=v) && (turnAt j x == y)
theorem roll (j:Nat) (e:Ruled v y) (p:rolls v j x y=true):Ruled v x:=by
  simp only [rolls,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
  exact liftFifth e (turning j) p.1 p.2
#print axioms roll
end Marks
end K3.Fair.Reef
