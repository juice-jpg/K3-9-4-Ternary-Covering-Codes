import ReefRank
import ReefWharf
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
open K3.Fair.Lagoon (rest)
theorem hasPair (b:¬M.Nodup) : ∃a C,M.Perm (a::a::C):=by
  induction M with
  | nil=>exact False.elim (b List.nodup_nil)
  | cons a M ih=>
    by_cases k:a∈M
    · exact ⟨a,M.erase a,(List.perm_cons_erase k).cons _⟩
    obtain ⟨t,C,e⟩:=ih (fun f=>b (List.nodup_cons.mpr ⟨k,f⟩))
    exact ⟨t,a::C,(e.cons _).trans ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))⟩
theorem selfDist (n a:Nat):dist n a a=0:=by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>simp only [dist,ite_true,ih,Nat.zero_add,Nat.add_zero]
theorem uniqueM (f:∀{q:Quad},Risk q→DistinctFour q) (B:Live M L):M.Nodup:=by
  apply Classical.byContradiction;intro e
  obtain ⟨a,C,r⟩:=hasPair e
  have u:=B.rearrange r
  have w:=u.m
  match C with
  | [] | [_] =>simp at w
  | b::c::cs=>
    have t:=f (q:=⟨a,a,b,c⟩) ⟨cs,L,u⟩
    have l:=t.1
    change 0<dist 7 a a at l
    rw [selfDist] at l
    exact Nat.lt_irrefl _ l

def Safe (n:Nat) (H:List Nat):Prop:=H.Nodup ∧
 ∀(v:Quad)(U:List Nat),H.Perm (row v++U)→ n≤score v
theorem survived (f:∀{q:Quad},Risk q→DistinctFour q)(g:∀{q:Quad},Risk q→n≤score q)
   (B:Live M L):Safe n M:=
  ⟨uniqueM f B,fun _ U t=>g ⟨U,L,B.rearrange t⟩⟩
theorem edge (f:∀{q:Quad},Risk q→DistinctFour q)(g:∀{q:Quad},Risk q→n≤score q)
    (sh:Shape14 cs)(cov:Covers 9 4 cs)(I J:Col)(a b:Nat)(ij:I≠J)
    (ha:a<3)(hb:b<3)(o:overlap cs I J a b=0)(s:group cs I a+group cs J b=8):
    ∃M L,Wharf cs I J a b M L ∧ Safe n (M.map (rest I J)):=by
  obtain ⟨M,L,v⟩:=wharf sh cov ij ha hb o s
  exact ⟨M,L,v,survived f g v.live⟩
#print axioms edge
end K3.Fair.Reef
