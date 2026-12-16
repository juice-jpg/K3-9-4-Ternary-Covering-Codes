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
namespace Kelp
open K3.Fair.Lagoon (node rest)
variable {I J K:Col}
def Left (cs U:List Nat)(I:Col)(a:Nat):Prop:=
 ∀f:Nat→Nat,total cs (fun u=>on u I a*f u)=total U f
theorem halves (Z:Wharf cs I J a b M L):∃U V:List Nat,M.Perm (U++V) ∧ Left cs U I a ∧ Left cs V J b:=by
  let F:=fun x=>digit x I==a
  let U:=M.filter F
  let V:=M.filter (fun x=>!(F x))
  have p:M.Perm (U++V):=(List.filter_append_perm _ _).symm
  have u:∀x∈U,on x I a=1 ∧ on x J b=0:=by
    intro x h
    obtain ⟨m,q⟩:=List.mem_filter.mp h
    have t:=Z.yes x m
    simp only [F,beq_iff_eq] at q
    have b₁:on x I a=1:=by simp [on,q]
    unfold node at t
    omega
  have v:∀x∈V,on x I a=0 ∧ on x J b=1:=by
    intro x h
    obtain ⟨m,q⟩:=List.mem_filter.mp h
    have t:=Z.yes x m
    simp only [F,Bool.not_eq_true',beq_eq_false_iff_ne] at q
    have b₀:on x I a=0:=by simp [on,q]
    unfold node at t
    omega
  have w:∀x∈L,on x I a=0 ∧ on x J b=0:=by
    intro x h
    have t:=Z.no x h
    unfold node at t
    omega
  refine ⟨U,V,p,?_,?_⟩
  · intro f
    rw [←total_perm Z.rearrange,total_append,total_perm p,total_append,
        total_eq U _ f (by intro x hx;rw [(u x hx).1,Nat.one_mul]),
        total_eq V _ (fun _=>0) (by intro x hx;rw [(v x hx).1,Nat.zero_mul]),
        total_eq L _ (fun _=>0) (by intro x hx;rw [(w x hx).1,Nat.zero_mul]),
        total_const,total_const]
    simp
  intro f
  rw [←total_perm Z.rearrange,total_append,total_perm p,total_append,
      total_eq U _ (fun _=>0) (by intro x hx;rw [(u x hx).2,Nat.zero_mul]),
      total_eq V _ f (by intro x hx;rw [(v x hx).2,Nat.one_mul]),
      total_eq L _ (fun _=>0) (by intro x hx;rw [(w x hx).2,Nat.zero_mul]),
      total_const,total_const]
  simp
theorem four (f:Left cs U I a)(s:group cs I a=4):U.length=4:=by
  have k:=f (fun _=>1)
  simp only [Nat.mul_one,total_const] at k
  exact k.symm.trans s
theorem block {g:Nat→Nat} (f:Left cs U I a)(h:∀x,byPlace (g x) i=digit x K):
    hits (U.map g) i c=overlap cs I K a c:=by
  rw [overlap,f (fun y=>on y K c)]
  simp only [hits,total,List.map_map,Function.comp_def,qty,h,on]
theorem quad (s:U.length=4):∃v:Quad,U=row v:=by
  match U with
  | [] | [_] | [_,_] | [_,_,_]=>simp at s
  | a::b::c::d::u=>
     simp at s
     exact ⟨⟨a,b,c,d⟩,by rw [s];rfl⟩
#print axioms halves
#print axioms four
#print axioms block
#print axioms quad
end Kelp
end K3.Fair.Reef
