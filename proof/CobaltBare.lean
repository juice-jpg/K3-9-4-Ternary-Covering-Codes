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
def single (v:Quad)(i:Nat):Prop:=
 byPlace v.a i=byPlace v.b i ∧ byPlace v.a i=byPlace v.c i ∧ byPlace v.a i=byPlace v.d i
def lock (v:Quad):Prop:=∃i<7,single v i
def mix (v:Quad):Bool := (List.range 7).all (fun i=>!(byPlace v.a i == byPlace v.b i &&
 byPlace v.a i == byPlace v.c i && byPlace v.a i == byPlace v.d i))
theorem locked:Stable lock:=by
  constructor
  · rintro v f g ⟨i,h,a,b,c⟩ I
    obtain ⟨u,m,r⟩:=shuffle I
    obtain ⟨j,vj,rfl⟩:=List.mem_map.mp (m.mem_iff.mpr (List.mem_range.mpr h))
    have e:=List.mem_range.mp vj
    obtain ⟨w,x,y,z⟩:=g.good
    exact ⟨j,e,((r j e).equal w x).mpr a,((r j e).equal w y).mpr b,((r j e).equal w z).mpr c⟩
  rintro v _ ⟨i,h,a,b,c⟩ j
  refine ⟨i,h,?_⟩
  match j with
  | 0 =>simp only [single,move,←a,←b,←c,and_self]
  | 1 =>simp only [single,move,←a,←b,←c,and_self]
  | _+2 =>simp only [single,move,←a,←b,←c,and_self]
theorem notLock (h:mix v=true): ¬lock v:=by
  rintro ⟨i,k,a,b,c⟩
  have r:=List.all_eq_true.mp h i (List.mem_range.mpr k)
  simp [←a,←b,←c] at r
theorem unlocked {t:Catalogue}(g:Stage t)(d:Verified (fun v=>lock v→Empty v) t)
    (h:Risk v):¬lock v:=by
  intro z
  obtain ⟨u,r,e,a⟩:=g locked h z
  exact d u a e r
#print axioms locked
#print axioms unlocked
end Marks
end K3.Fair.Reef
