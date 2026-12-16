import CutQ3Map
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 200000000
namespace K3.OldCut
open K3.OldSheet (Quad)
open K3.OldSixBill
theorem split3 {n:Nat} {p:Quad} {ys xs:List Quad}
    (a:visit (test 5 5 Q3prices) n (p::ys) (p::xs)=true)
    (b:visit (test 5 5 Q3prices) (n+1) ys xs=true) :
    visit (test 5 5 Q3prices) (n+1) (p::ys) xs=true := by
  rw [visitStep,a,b];rfl
theorem h0 : visit (test 5 5 Q3prices) 3 (colors.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h1 : visit (test 5 5 Q3prices) 3 (colors.drop 1) [⟨0,0,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h2 : visit (test 5 5 Q3prices) 3 (colors.drop 2) [⟨0,1,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h3 : visit (test 5 5 Q3prices) 3 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h4 : visit (test 5 5 Q3prices) 0 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h5 : visit (test 5 5 Q3prices) 1 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h6 : visit (test 5 5 Q3prices) 1 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=0) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h4 h5
theorem h7 : visit (test 5 5 Q3prices) 2 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h8 : visit (test 5 5 Q3prices) 2 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=1) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h6 h7
theorem h9 : visit (test 5 5 Q3prices) 3 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h10 : visit (test 5 5 Q3prices) 3 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=2) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h8 h9
theorem h11 : visit (test 5 5 Q3prices) 4 (colors.drop 5) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := by decide +kernel
theorem h12 : visit (test 5 5 Q3prices) 4 (colors.drop 4) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=3) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h10 h11
theorem h13 : visit (test 5 5 Q3prices) 4 (colors.drop 3) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=3) (p:=⟨0,1,1,0⟩) (ys:=colors.drop 4) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h3 h12
theorem h14 : visit (test 5 5 Q3prices) 4 (colors.drop 2) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=3) (p:=⟨0,1,0,0⟩) (ys:=colors.drop 3) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h2 h13
theorem h15 : visit (test 5 5 Q3prices) 4 (colors.drop 1) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=3) (p:=⟨0,0,1,0⟩) (ys:=colors.drop 2) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h1 h14
theorem h16 : visit (test 5 5 Q3prices) 4 (colors.drop 0) [⟨0,0,0,0⟩,⟨0,0,0,0⟩]=true := split3 (n:=3) (p:=⟨0,0,0,0⟩) (ys:=colors.drop 1) (xs:=[⟨0,0,0,0⟩,⟨0,0,0,0⟩]) h0 h15
theorem h17 : visit (test 5 5 Q3prices) 5 (colors.drop 1) [⟨0,0,0,0⟩]=true := by decide +kernel
theorem h18 : visit (test 5 5 Q3prices) 5 (colors.drop 0) [⟨0,0,0,0⟩]=true := split3 (n:=4) (p:=⟨0,0,0,0⟩) (ys:=colors.drop 1) (xs:=[⟨0,0,0,0⟩]) h16 h17
theorem h19 : visit (test 5 5 Q3prices) 1 (colors.drop 1) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h20 : visit (test 5 5 Q3prices) 1 (colors.drop 2) [⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h21 : visit (test 5 5 Q3prices) 1 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h22 : visit (test 5 5 Q3prices) 0 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h23 : visit (test 5 5 Q3prices) 1 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h24 : visit (test 5 5 Q3prices) 1 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=0) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h22 h23
theorem h25 : visit (test 5 5 Q3prices) 2 (colors.drop 5) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h26 : visit (test 5 5 Q3prices) 2 (colors.drop 4) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=1) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h24 h25
theorem h27 : visit (test 5 5 Q3prices) 2 (colors.drop 3) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=1) (p:=⟨0,1,1,0⟩) (ys:=colors.drop 4) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h21 h26
theorem h28 : visit (test 5 5 Q3prices) 2 (colors.drop 2) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=1) (p:=⟨0,1,0,0⟩) (ys:=colors.drop 3) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h20 h27
theorem h29 : visit (test 5 5 Q3prices) 2 (colors.drop 1) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=1) (p:=⟨0,0,1,0⟩) (ys:=colors.drop 2) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h19 h28
theorem h30 : visit (test 5 5 Q3prices) 3 (colors.drop 2) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h31 : visit (test 5 5 Q3prices) 3 (colors.drop 1) [⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=2) (p:=⟨0,0,1,0⟩) (ys:=colors.drop 2) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h29 h30
theorem h32 : visit (test 5 5 Q3prices) 2 (colors.drop 2) [⟨0,1,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h33 : visit (test 5 5 Q3prices) 3 (colors.drop 3) [⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h34 : visit (test 5 5 Q3prices) 3 (colors.drop 2) [⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=2) (p:=⟨0,1,0,0⟩) (ys:=colors.drop 3) (xs:=[⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h32 h33
theorem h35 : visit (test 5 5 Q3prices) 3 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h36 : visit (test 5 5 Q3prices) 0 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h37 : visit (test 5 5 Q3prices) 1 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h38 : visit (test 5 5 Q3prices) 1 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=0) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h36 h37
theorem h39 : visit (test 5 5 Q3prices) 2 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h40 : visit (test 5 5 Q3prices) 2 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=1) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h38 h39
theorem h41 : visit (test 5 5 Q3prices) 3 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h42 : visit (test 5 5 Q3prices) 3 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=2) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h40 h41
theorem h43 : visit (test 5 5 Q3prices) 4 (colors.drop 5) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h44 : visit (test 5 5 Q3prices) 4 (colors.drop 4) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=3) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h42 h43
theorem h45 : visit (test 5 5 Q3prices) 4 (colors.drop 3) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=3) (p:=⟨0,1,1,0⟩) (ys:=colors.drop 4) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h35 h44
theorem h46 : visit (test 5 5 Q3prices) 4 (colors.drop 2) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=3) (p:=⟨0,1,0,0⟩) (ys:=colors.drop 3) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h34 h45
theorem h47 : visit (test 5 5 Q3prices) 4 (colors.drop 1) [⟨0,0,1,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=3) (p:=⟨0,0,1,0⟩) (ys:=colors.drop 2) (xs:=[⟨0,0,1,0⟩,⟨0,0,1,0⟩]) h31 h46
theorem h48 : visit (test 5 5 Q3prices) 4 (colors.drop 2) [⟨0,1,0,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h49 : visit (test 5 5 Q3prices) 4 (colors.drop 3) [⟨0,1,1,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h50 : visit (test 5 5 Q3prices) 0 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h51 : visit (test 5 5 Q3prices) 1 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h52 : visit (test 5 5 Q3prices) 1 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=0) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]) h50 h51
theorem h53 : visit (test 5 5 Q3prices) 2 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h54 : visit (test 5 5 Q3prices) 2 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=1) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]) h52 h53
theorem h55 : visit (test 5 5 Q3prices) 3 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h56 : visit (test 5 5 Q3prices) 3 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=2) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,1,2,0⟩,⟨0,0,1,0⟩]) h54 h55
theorem h57 : visit (test 5 5 Q3prices) 4 (colors.drop 5) [⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := by decide +kernel
theorem h58 : visit (test 5 5 Q3prices) 4 (colors.drop 4) [⟨0,1,2,0⟩,⟨0,0,1,0⟩]=true := split3 (n:=3) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,1,2,0⟩,⟨0,0,1,0⟩]) h56 h57
theorem h59 : visit (test 5 5 Q3prices) 5 (colors.drop 5) [⟨0,0,1,0⟩]=true := by decide +kernel
theorem h60 : visit (test 5 5 Q3prices) 5 (colors.drop 4) [⟨0,0,1,0⟩]=true := split3 (n:=4) (p:=⟨0,1,2,0⟩) (ys:=colors.drop 5) (xs:=[⟨0,0,1,0⟩]) h58 h59
theorem h61 : visit (test 5 5 Q3prices) 5 (colors.drop 3) [⟨0,0,1,0⟩]=true := split3 (n:=4) (p:=⟨0,1,1,0⟩) (ys:=colors.drop 4) (xs:=[⟨0,0,1,0⟩]) h49 h60
theorem h62 : visit (test 5 5 Q3prices) 5 (colors.drop 2) [⟨0,0,1,0⟩]=true := split3 (n:=4) (p:=⟨0,1,0,0⟩) (ys:=colors.drop 3) (xs:=[⟨0,0,1,0⟩]) h48 h61
theorem h63 : visit (test 5 5 Q3prices) 5 (colors.drop 1) [⟨0,0,1,0⟩]=true := split3 (n:=4) (p:=⟨0,0,1,0⟩) (ys:=colors.drop 2) (xs:=[⟨0,0,1,0⟩]) h47 h62
theorem h64 : visit (test 5 5 Q3prices) 6 (colors.drop 2) []=true := by decide +kernel
theorem h65 : visit (test 5 5 Q3prices) 6 (colors.drop 1) []=true := split3 (n:=5) (p:=⟨0,0,1,0⟩) (ys:=colors.drop 2) (xs:=[]) h63 h64
theorem h66 : visit (test 5 5 Q3prices) 6 (colors.drop 0) []=true := split3 (n:=5) (p:=⟨0,0,0,0⟩) (ys:=colors.drop 1) (xs:=[]) h18 h65
theorem checks : visit (test 5 5 Q3prices) 6 colors []=true := h66

theorem Q3 {H M U:List Nat} (B:Can H M U) (high:H.length=3) (mid:M.length=5) (low:U.length=5) : False :=
  noThree checks B high mid low
#print axioms Q3
#check Q3
end K3.OldCut
