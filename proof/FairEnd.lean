import FairEndStack06
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Four
set_option maxHeartbeats 105000000
set_option maxRecDepth 20000
open K3.OldSheet (palette)
theorem price52 : visit list6 5 (palette.drop 8) []=true := by decide +kernel
theorem price53 : visit list6 5 (palette.drop 7) []=true := 
  peel (n:=4) (q:=⟨0,1,0,2⟩) (f:=list6) (ys:=palette.drop 8) (xs:=[]) price51 price52
theorem price54 : visit list6 5 (palette.drop 6) []=true := 
  peel (n:=4) (q:=⟨0,1,0,1⟩) (f:=list6) (ys:=palette.drop 7) (xs:=[]) price50 price53
theorem price55 : visit list6 5 (palette.drop 5) []=true := 
  peel (n:=4) (q:=⟨0,1,0,0⟩) (f:=list6) (ys:=palette.drop 6) (xs:=[]) price49 price54
theorem price56 : visit list6 5 (palette.drop 4) []=true := 
  peel (n:=4) (q:=⟨0,0,1,2⟩) (f:=list6) (ys:=palette.drop 5) (xs:=[]) price46 price55
theorem price57 : visit list6 5 (palette.drop 3) []=true := 
  peel (n:=4) (q:=⟨0,0,1,1⟩) (f:=list6) (ys:=palette.drop 4) (xs:=[]) price41 price56
theorem price58 : visit list6 5 (palette.drop 2) []=true := 
  peel (n:=4) (q:=⟨0,0,1,0⟩) (f:=list6) (ys:=palette.drop 3) (xs:=[]) price34 price57
theorem price59 : visit list6 5 (palette.drop 1) []=true := 
  peel (n:=4) (q:=⟨0,0,0,1⟩) (f:=list6) (ys:=palette.drop 2) (xs:=[]) price25 price58
theorem price60 : visit list6 5 (palette.drop 0) []=true := 
  peel (n:=4) (q:=⟨0,0,0,0⟩) (f:=list6) (ys:=palette.drop 1) (xs:=[]) price14 price59
theorem priced : visit list6 5 palette []=true := price60
#print axioms priced

theorem blocked {H M U:List Nat} (B:Thirteen.Loose H M U) (h:Enough 5 (H++M++U))
    (a:H.length=6) (b:M.length=4) (c:U.length=3) : False :=
  E643 priced B h a b c
#print axioms blocked
#check blocked
end K3.Fair.Four
