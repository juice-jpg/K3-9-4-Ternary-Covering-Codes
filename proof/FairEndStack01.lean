import FairEndStack00
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price8 : visit list6 4 (palette.drop 6) [⟨0,0,0,0⟩]=true := by decide +kernel
theorem price9 : visit list6 4 (palette.drop 5) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[⟨0,0,0,0⟩]) price7 price8
theorem price10 : visit list6 4 (palette.drop 4) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=list6) (ys:=palette.drop 5) (xs:=[⟨0,0,0,0⟩]) price6 price9
theorem price11 : visit list6 4 (palette.drop 3) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=list6) (ys:=palette.drop 4) (xs:=[⟨0,0,0,0⟩]) price5 price10
theorem price12 : visit list6 4 (palette.drop 2) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=list6) (ys:=palette.drop 3) (xs:=[⟨0,0,0,0⟩]) price4 price11
theorem price13 : visit list6 4 (palette.drop 1) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,1⟩) (f:=list6) (ys:=palette.drop 2) (xs:=[⟨0,0,0,0⟩]) price3 price12
theorem price14 : visit list6 4 (palette.drop 0) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,0⟩) (f:=list6) (ys:=palette.drop 1) (xs:=[⟨0,0,0,0⟩]) price2 price13

end K3.Fair.Four
