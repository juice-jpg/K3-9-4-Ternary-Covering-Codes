import SheetMap
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.OldSheet
set_option maxHeartbeats 34000000
set_option maxRecDepth 20000
theorem price0 : visit listB 2 (palette.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price1 : visit listB 3 (palette.drop 1) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price2 : visit listB 3 (palette.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := 
  peel (n:=2) (q:=⟨0,0,0,0⟩) (f:=listB) (ys:=palette.drop 1) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) price0 price1
theorem price3 : visit listB 3 (palette.drop 1) [⟨0,0,0,1⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price4 : visit listB 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price5 : visit listB 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price6 : visit listB 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price7 : visit listB 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem price8 : visit listB 4 (palette.drop 6) [⟨0,0,0,0⟩]=true := by decide +kernel
theorem price9 : visit listB 4 (palette.drop 5) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[⟨0,0,0,0⟩]) price7 price8
theorem price10 : visit listB 4 (palette.drop 4) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=listB) (ys:=palette.drop 5) (xs:=[⟨0,0,0,0⟩]) price6 price9
theorem price11 : visit listB 4 (palette.drop 3) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=listB) (ys:=palette.drop 4) (xs:=[⟨0,0,0,0⟩]) price5 price10
theorem price12 : visit listB 4 (palette.drop 2) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=listB) (ys:=palette.drop 3) (xs:=[⟨0,0,0,0⟩]) price4 price11
theorem price13 : visit listB 4 (palette.drop 1) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,1⟩) (f:=listB) (ys:=palette.drop 2) (xs:=[⟨0,0,0,0⟩]) price3 price12
theorem price14 : visit listB 4 (palette.drop 0) [⟨0,0,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,0⟩) (f:=listB) (ys:=palette.drop 1) (xs:=[⟨0,0,0,0⟩]) price2 price13
theorem price15 : visit listB 3 (palette.drop 1) [⟨0,0,0,1⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price16 : visit listB 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price17 : visit listB 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price18 : visit listB 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price19 : visit listB 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,0,1⟩]=true := by decide +kernel
theorem price20 : visit listB 4 (palette.drop 6) [⟨0,0,0,1⟩]=true := by decide +kernel
theorem price21 : visit listB 4 (palette.drop 5) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[⟨0,0,0,1⟩]) price19 price20
theorem price22 : visit listB 4 (palette.drop 4) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=listB) (ys:=palette.drop 5) (xs:=[⟨0,0,0,1⟩]) price18 price21
theorem price23 : visit listB 4 (palette.drop 3) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=listB) (ys:=palette.drop 4) (xs:=[⟨0,0,0,1⟩]) price17 price22
theorem price24 : visit listB 4 (palette.drop 2) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=listB) (ys:=palette.drop 3) (xs:=[⟨0,0,0,1⟩]) price16 price23
theorem price25 : visit listB 4 (palette.drop 1) [⟨0,0,0,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,0,1⟩) (f:=listB) (ys:=palette.drop 2) (xs:=[⟨0,0,0,1⟩]) price15 price24
theorem price26 : visit listB 3 (palette.drop 2) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price27 : visit listB 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price28 : visit listB 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price29 : visit listB 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem price30 : visit listB 4 (palette.drop 6) [⟨0,0,1,0⟩]=true := by decide +kernel
theorem price31 : visit listB 4 (palette.drop 5) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[⟨0,0,1,0⟩]) price29 price30
theorem price32 : visit listB 4 (palette.drop 4) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=listB) (ys:=palette.drop 5) (xs:=[⟨0,0,1,0⟩]) price28 price31
theorem price33 : visit listB 4 (palette.drop 3) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=listB) (ys:=palette.drop 4) (xs:=[⟨0,0,1,0⟩]) price27 price32
theorem price34 : visit listB 4 (palette.drop 2) [⟨0,0,1,0⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,0⟩) (f:=listB) (ys:=palette.drop 3) (xs:=[⟨0,0,1,0⟩]) price26 price33
theorem price35 : visit listB 3 (palette.drop 3) [⟨0,0,1,1⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price36 : visit listB 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price37 : visit listB 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,1⟩]=true := by decide +kernel
theorem price38 : visit listB 4 (palette.drop 6) [⟨0,0,1,1⟩]=true := by decide +kernel
theorem price39 : visit listB 4 (palette.drop 5) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[⟨0,0,1,1⟩]) price37 price38
theorem price40 : visit listB 4 (palette.drop 4) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=listB) (ys:=palette.drop 5) (xs:=[⟨0,0,1,1⟩]) price36 price39
theorem price41 : visit listB 4 (palette.drop 3) [⟨0,0,1,1⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,1⟩) (f:=listB) (ys:=palette.drop 4) (xs:=[⟨0,0,1,1⟩]) price35 price40
theorem price42 : visit listB 3 (palette.drop 4) [⟨0,0,1,2⟩,⟨0,0,1,2⟩]=true := by decide +kernel
theorem price43 : visit listB 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,0,1,2⟩]=true := by decide +kernel
theorem price44 : visit listB 4 (palette.drop 6) [⟨0,0,1,2⟩]=true := by decide +kernel
theorem price45 : visit listB 4 (palette.drop 5) [⟨0,0,1,2⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[⟨0,0,1,2⟩]) price43 price44
theorem price46 : visit listB 4 (palette.drop 4) [⟨0,0,1,2⟩]=true := 
  peel (n:=3) (q:=⟨0,0,1,2⟩) (f:=listB) (ys:=palette.drop 5) (xs:=[⟨0,0,1,2⟩]) price42 price45
theorem price47 : visit listB 3 (palette.drop 5) [⟨0,1,0,0⟩,⟨0,1,0,0⟩]=true := by decide +kernel
theorem price48 : visit listB 4 (palette.drop 6) [⟨0,1,0,0⟩]=true := by decide +kernel
theorem price49 : visit listB 4 (palette.drop 5) [⟨0,1,0,0⟩]=true := 
  peel (n:=3) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[⟨0,1,0,0⟩]) price47 price48
theorem price50 : visit listB 4 (palette.drop 6) [⟨0,1,0,1⟩]=true := by decide +kernel
theorem price51 : visit listB 4 (palette.drop 7) [⟨0,1,0,2⟩]=true := by decide +kernel
theorem price52 : visit listB 5 (palette.drop 8) []=true := by decide +kernel
theorem price53 : visit listB 5 (palette.drop 7) []=true := 
  peel (n:=4) (q:=⟨0,1,0,2⟩) (f:=listB) (ys:=palette.drop 8) (xs:=[]) price51 price52
theorem price54 : visit listB 5 (palette.drop 6) []=true := 
  peel (n:=4) (q:=⟨0,1,0,1⟩) (f:=listB) (ys:=palette.drop 7) (xs:=[]) price50 price53
theorem price55 : visit listB 5 (palette.drop 5) []=true := 
  peel (n:=4) (q:=⟨0,1,0,0⟩) (f:=listB) (ys:=palette.drop 6) (xs:=[]) price49 price54
theorem price56 : visit listB 5 (palette.drop 4) []=true := 
  peel (n:=4) (q:=⟨0,0,1,2⟩) (f:=listB) (ys:=palette.drop 5) (xs:=[]) price46 price55
theorem price57 : visit listB 5 (palette.drop 3) []=true := 
  peel (n:=4) (q:=⟨0,0,1,1⟩) (f:=listB) (ys:=palette.drop 4) (xs:=[]) price41 price56
theorem price58 : visit listB 5 (palette.drop 2) []=true := 
  peel (n:=4) (q:=⟨0,0,1,0⟩) (f:=listB) (ys:=palette.drop 3) (xs:=[]) price34 price57
theorem price59 : visit listB 5 (palette.drop 1) []=true := 
  peel (n:=4) (q:=⟨0,0,0,1⟩) (f:=listB) (ys:=palette.drop 2) (xs:=[]) price25 price58
theorem price60 : visit listB 5 (palette.drop 0) []=true := 
  peel (n:=4) (q:=⟨0,0,0,0⟩) (f:=listB) (ys:=palette.drop 1) (xs:=[]) price14 price59
theorem priced : visit listB 5 palette []=true := price60
#print axioms priced
end K3.OldSheet
