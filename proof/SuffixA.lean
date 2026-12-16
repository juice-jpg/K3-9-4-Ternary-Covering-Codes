import SuffixTable
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Back.Four
set_option maxHeartbeats 165000000
set_option maxRecDepth 30000
open K3.OldSheet (palette)
theorem price0 : visit data 2 (palette.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price1 : visit data 3 (palette.drop 1) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price2 : visit data 3 (palette.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := 
  peel (n:=2) (q:=⟨0,0,0,0⟩) (f:=data) (ys:=palette.drop 1) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) price0 price1
theorem price3 : visit data 3 (palette.drop 1) [⟨0,0,0,1⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price4 : visit data 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price5 : visit data 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price6 : visit data 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price7 : visit data 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price8 : visit data 4 (palette.drop 6) [⟨0,0,0,0⟩]=true := by decide +kernel
theorem price9 : visit data 4 (palette.drop 5) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[⟨0,0,0,0⟩]) price7 price8
theorem price10 : visit data 4 (palette.drop 4) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=data) (ys:=palette.drop 5) (xs:=[⟨0,0,0,0⟩]) price6 price9
theorem price11 : visit data 4 (palette.drop 3) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=data) (ys:=palette.drop 4) (xs:=[⟨0,0,0,0⟩]) price5 price10
theorem price12 : visit data 4 (palette.drop 2) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=data) (ys:=palette.drop 3) (xs:=[⟨0,0,0,0⟩]) price4 price11
theorem price13 : visit data 4 (palette.drop 1) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,1⟩) (f:=data) (ys:=palette.drop 2) (xs:=[⟨0,0,0,0⟩]) price3 price12
theorem price14 : visit data 4 (palette.drop 0) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,0⟩) (f:=data) (ys:=palette.drop 1) (xs:=[⟨0,0,0,0⟩]) price2 price13
theorem price15 : visit data 3 (palette.drop 1) [⟨0,0,0,1⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price16 : visit data 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price17 : visit data 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price18 : visit data 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price19 : visit data 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price20 : visit data 4 (palette.drop 6) [⟨0,0,0,1⟩]=true := by decide +kernel
theorem price21 : visit data 4 (palette.drop 5) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[⟨0,0,0,1⟩]) price19 price20
theorem price22 : visit data 4 (palette.drop 4) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=data) (ys:=palette.drop 5) (xs:=[⟨0,0,0,1⟩]) price18 price21
theorem price23 : visit data 4 (palette.drop 3) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=data) (ys:=palette.drop 4) (xs:=[⟨0,0,0,1⟩]) price17 price22
theorem price24 : visit data 4 (palette.drop 2) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=data) (ys:=palette.drop 3) (xs:=[⟨0,0,0,1⟩]) price16 price23
theorem price25 : visit data 4 (palette.drop 1) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,1⟩) (f:=data) (ys:=palette.drop 2) (xs:=[⟨0,0,0,1⟩]) price15 price24
theorem price26 : visit data 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price27 : visit data 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price28 : visit data 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price29 : visit data 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price30 : visit data 4 (palette.drop 6) [⟨0,0,1,0⟩]=true := by decide +kernel
theorem price31 : visit data 4 (palette.drop 5) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[⟨0,0,1,0⟩]) price29 price30
theorem price32 : visit data 4 (palette.drop 4) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=data) (ys:=palette.drop 5) (xs:=[⟨0,0,1,0⟩]) price28 price31
theorem price33 : visit data 4 (palette.drop 3) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=data) (ys:=palette.drop 4) (xs:=[⟨0,0,1,0⟩]) price27 price32
theorem price34 : visit data 4 (palette.drop 2) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=data) (ys:=palette.drop 3) (xs:=[⟨0,0,1,0⟩]) price26 price33
theorem price35 : visit data 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price36 : visit data 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price37 : visit data 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price38 : visit data 4 (palette.drop 6) [⟨0,0,1,1⟩]=true := by decide +kernel
theorem price39 : visit data 4 (palette.drop 5) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[⟨0,0,1,1⟩]) price37 price38
theorem price40 : visit data 4 (palette.drop 4) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=data) (ys:=palette.drop 5) (xs:=[⟨0,0,1,1⟩]) price36 price39
theorem price41 : visit data 4 (palette.drop 3) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=data) (ys:=palette.drop 4) (xs:=[⟨0,0,1,1⟩]) price35 price40
theorem price42 : visit data 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,2⟩]=true := by decide +kernel
theorem price43 : visit data 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,2⟩]=true := by decide +kernel
theorem price44 : visit data 4 (palette.drop 6) [⟨0,0,1,2⟩]=true := by decide +kernel
theorem price45 : visit data 4 (palette.drop 5) [⟨0,0,1,2⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[⟨0,0,1,2⟩]) price43 price44
theorem price46 : visit data 4 (palette.drop 4) [⟨0,0,1,2⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=data) (ys:=palette.drop 5) (xs:=[⟨0,0,1,2⟩]) price42 price45
theorem price47 : visit data 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem price48 : visit data 4 (palette.drop 6) [⟨0,1,0,0⟩]=true := by decide +kernel
theorem price49 : visit data 4 (palette.drop 5) [⟨0,1,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[⟨0,1,0,0⟩]) price47 price48
theorem price50 : visit data 4 (palette.drop 6) [⟨0,1,0,1⟩]=true := by decide +kernel
theorem price51 : visit data 4 (palette.drop 7) [⟨0,1,0,2⟩]=true := by decide +kernel
theorem price52 : visit data 5 (palette.drop 8) []=true := by decide +kernel
theorem price53 : visit data 5 (palette.drop 7) []=true := 
  peel (n:=4) (q:=⟨0,1,0,2⟩) (f:=data) (ys:=palette.drop 8) (xs:=[]) price51 price52
theorem price54 : visit data 5 (palette.drop 6) []=true := 
  peel (n:=4) (q:=⟨0,1,0,1⟩) (f:=data) (ys:=palette.drop 7) (xs:=[]) price50 price53
theorem price55 : visit data 5 (palette.drop 5) []=true := 
  peel (n:=4) (q:=⟨0,1,0,0⟩) (f:=data) (ys:=palette.drop 6) (xs:=[]) price49 price54
theorem price56 : visit data 5 (palette.drop 4) []=true := 
  peel (n:=4) (q:=⟨0,0,1,2⟩) (f:=data) (ys:=palette.drop 5) (xs:=[]) price46 price55
theorem price57 : visit data 5 (palette.drop 3) []=true := 
  peel (n:=4) (q:=⟨0,0,1,1⟩) (f:=data) (ys:=palette.drop 4) (xs:=[]) price41 price56
theorem price58 : visit data 5 (palette.drop 2) []=true := 
  peel (n:=4) (q:=⟨0,0,1,0⟩) (f:=data) (ys:=palette.drop 3) (xs:=[]) price34 price57
theorem price59 : visit data 5 (palette.drop 1) []=true := 
  peel (n:=4) (q:=⟨0,0,0,1⟩) (f:=data) (ys:=palette.drop 2) (xs:=[]) price25 price58
theorem price60 : visit data 5 (palette.drop 0) []=true := 
  peel (n:=4) (q:=⟨0,0,0,0⟩) (f:=data) (ys:=palette.drop 1) (xs:=[]) price14 price59
theorem priced : visit data 5 palette []=true := price60
#print axioms priced

theorem reject {H U:List Nat} (B:Fit [] H U) (h:H.length=4) (w:U.length=10):False:=
  four priced B h w
#print axioms reject
#check reject
end K3.Fair.Back.Four
