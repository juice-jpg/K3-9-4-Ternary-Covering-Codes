import ThirteenA
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.Thirteen
open K3.OldTwelve K3.OldTwelve.Rich K3.OldEleven
set_option maxHeartbeats 42000000
def shell := (1 : Nat) <<< (14*(342-4*57))
theorem validShell : valid 1 shell=true := by decide +kernel

def ruleCD (t p : Nat) :=
  if t=5 then
    let v := shell*p
    decide (allValue v=80) && decide (partWord v 0≤1) &&
      decide (lightValue v≤5) && decide (mediumValue v≤25)
  else true

theorem shellPass : Rich.go ruleCD 5 opts 1 0=true := by decide +kernel
#print axioms shellPass
end K3.Thirteen
