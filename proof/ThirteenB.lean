import SheetRun
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Thirteen
open K3.OldSheet
variable {M H : List Nat} {a b c d e z:Nat}
theorem four (test:visit listB 5 palette []=true)
    (r:Loose [a,b,c,d,e] M [z]) (l:M.length=7) :
    tri a b c+tri a b d+tri a c d+tri b c d=1 := by
  apply Classical.byContradiction;intro h
  exact solved (q:=⟨a,b,c,d⟩) test ⟨h,z,e,M,r,l⟩
theorem parity (test:visit listB 5 palette []=true)
    (r:Loose [a,b,c,d,e] M [z]) (l:M.length=7) : False := by
  have p:=four test r l
  have q:=four test (relocate r (show List.Perm [a,b,c,d,e] [b,c,d,e,a] from
    List.perm_middle (l₁:=[b,c,d,e]) (l₂:=[]) (a:=a) |>.symm)) l
  have u:=four test (relocate r (show List.Perm [a,b,c,d,e] [a,c,d,e,b] from
    .cons _ (List.perm_middle (l₁:=[c,d,e]) (l₂:=[]) (a:=b) |>.symm))) l
  have v:=four test (relocate r (show List.Perm [a,b,c,d,e] [a,b,d,e,c] from
    .cons _ (.cons _ (List.perm_middle (l₁:=[d,e]) (l₂:=[]) (a:=c) |>.symm)))) l
  have w:=four test (relocate r (show List.Perm [a,b,c,d,e] [a,b,c,e,d] from
    .cons _ (.cons _ (.cons _ (.swap _ _ _))))) l
  have h: 2*(tri a b c+tri a b d+tri a b e+tri a c d+tri a c e+
      tri a d e+tri b c d+tri b c e+tri b d e+tri c d e)=5 := by omega
  omega
theorem fiveList (test:visit listB 5 palette []=true)
    (r:Loose H M [z]) (n:H.length=5) (l:M.length=7) : False := by
  obtain ⟨a,s,rfl⟩:=OldTwelve.pickHead (xs:=H) (by omega)
  rw [List.length_cons] at n
  obtain ⟨b,t,rfl⟩:=OldTwelve.pickHead (xs:=s) (by omega)
  rw [List.length_cons] at n
  obtain ⟨c,u,rfl⟩:=OldTwelve.pickHead (xs:=t) (by omega)
  rw [List.length_cons] at n
  obtain ⟨d,v,rfl⟩:=OldTwelve.pickHead (xs:=u) (by omega)
  rw [List.length_cons] at n
  obtain ⟨e,rfl⟩:=List.length_eq_one_iff.mp (show v.length=1 by omega)
  exact parity test r l
end K3.Thirteen
namespace K3.Thirteen
theorem B {H M : List Nat} {z:Nat} (r:Loose H M [z]) (n:H.length=5) (l:M.length=7) : False :=
  fiveList K3.OldSheet.priced r n l
#print axioms B
end K3.Thirteen
