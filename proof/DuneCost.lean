import DuneBill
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
namespace Dune
open K3.Fair.Lagoon (Price within panel7)
theorem flat (d:Price)(e:auditPrice (row v) panel7 d=true):Empty v:=by
  rintro ⟨M,L,B⟩
  exact finish B d (fun _ m=>within (middle B _ m)) e
theorem prune (t:Marks.Plan) (d:Price)
    (e:(Marks.ordered s v t && auditPrice (row v) (Marks.sanitize t) d)=true)
    (h:Marks.Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact finish B d (fun _ m=>Marks.clearFlag h B u m) ok
theorem dropMany (t:Marks.Plan)(d:Price)(a:Marks.Denied v D)
    (e:(Marks.ordered s v t && auditPrice (row v) (Marks.eraseMany (Marks.sanitize t) D) d)=true)
    (h:Marks.Layer s):Empty v:=by
  obtain ⟨u,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  rintro ⟨M,L,B⟩
  exact finish B d (fun _ m=>Marks.keptMany (Marks.clearFlag h B u m) B m a) ok
theorem fifth (d:Price)(e:auditPrice (row v++[x]) panel7 d=true):Marks.Ruled v x:=by
  intro M L B
  exact finish B d (fun _ m=>within (middle B _ m)) e
theorem fifthMask (t:Marks.Plan)(d:Price)
    (e:(Marks.ordered s v t && auditPrice (row v++[x]) (Marks.sanitize t) d)=true)
    (h:Marks.Layer s):Marks.Ruled v x:=by
  obtain ⟨a,ok⟩:=Bool.and_eq_true _ _ |>.mp e
  intro M L B
  have r:Live (row v++(x::M)) L:=by simpa only [List.append_assoc,List.singleton_append] using B
  exact finish B d (fun _ m=>Marks.clearFlag h r a (List.mem_cons_of_mem _ m)) ok
#print axioms flat
#print axioms prune
#print axioms dropMany
#print axioms fifth
#print axioms fifthMask
end Dune
end K3.Fair.Reef
