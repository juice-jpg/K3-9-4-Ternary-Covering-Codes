import Histogram
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Ten
def bad2 : List Bundle := [⟨0,2,0,0⟩]
theorem proof2 : Anomaly 2 bad2 := by
  apply escalate (impossible_empty 1)
  decide +kernel
#print axioms proof2
def bad3 : List Bundle := [⟨0,4,0,0⟩,
   ⟨1,1,1,0⟩,
   ⟨1,4,0,0⟩,
   ⟨2,1,1,0⟩,
   ⟨3,1,1,0⟩]
theorem proof3 : Anomaly 3 bad3 := by
  apply escalate proof2
  decide +kernel
#print axioms proof3
def bad4 : List Bundle := [⟨2,2,2,0⟩,
   ⟨3,2,0,1⟩,
   ⟨3,2,2,0⟩,
   ⟨3,5,1,0⟩,
   ⟨4,2,2,0⟩,
   ⟨5,2,2,0⟩,
   ⟨6,1,2,0⟩,
   ⟨7,1,0,1⟩,
   ⟨7,1,2,0⟩]
theorem proof4 : Anomaly 4 bad4 := by
  apply escalate proof3
  decide +kernel
#print axioms proof4
def bad5 : List Bundle := [⟨1,5,4,0⟩,
   ⟨1,7,1,1⟩,
   ⟨2,4,4,0⟩,
   ⟨2,6,1,1⟩,
   ⟨4,3,2,1⟩]
theorem proof5 : Anomaly 5 bad5 := by
  apply escalate proof4
  decide +kernel
#print axioms proof5
def bad6 : List Bundle := [⟨0,1,8,1⟩,
   ⟨0,2,7,1⟩,
   ⟨0,4,4,2⟩,
   ⟨0,5,3,2⟩,
   ⟨0,10,0,0⟩]
theorem proof6 : Anomaly 6 bad6 := by
  apply escalate proof5
  decide +kernel
#print axioms proof6
def bad7 : List Bundle := [⟨0,0,5,5⟩]
theorem proof7 : Anomaly 7 bad7 := by
  apply escalate proof6
  decide +kernel
#print axioms proof7
end K3.Ten
