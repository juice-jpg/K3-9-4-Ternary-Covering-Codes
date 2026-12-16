import FairArrays
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 190000000
namespace K3.Fair.Two
open K3.OldSheet (Quad)
open K3.OldSixBill (visit visitStep)
theorem go {f:Quad→Bool} {n:Nat} {q:Quad} {ys xs:List Quad}
    (a:visit f n (q::ys) (q::xs)=true) (b:visit f (n+1) ys xs=true) :
    visit f (n+1) (q::ys) xs=true := by rw [visitStep,a,b];rfl
theorem pair0 : visit (verify fetch) 3 (colors.drop 0) [⟨0,1,0,0⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem pair1 : visit (verify fetch) 3 (colors.drop 1) [⟨0,1,0,1⟩,⟨0,1,0,0⟩]=true := by decide +kernel
end K3.Fair.Two
