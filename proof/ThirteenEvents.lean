import ThirteenSparse
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tangent
set_option maxHeartbeats 24000000
open K3.OldTwelve K3.Double
variable {cs:List Nat} {p q a b c d e x y z:Nat} {i j k l:Col}

structure Token (cs:List Nat) (i:Col) (a:Nat) (j:Col) (p:Nat) : Prop where
  mem:p∈cs
  mark:digit p i=a
  weight:group cs j (digit p j)=4
  touch:overlap cs i j a (digit p j)=1
def fringe (cs:List Nat) (i:Col) (a:Nat) (j:Col) (p:Nat) := avoid cs j i (digit p j) a
theorem Token.size (T:Token cs i a j p) : (fringe cs i a j p).length=3:=by
  have e:=avoidLen cs j i (digit p j) a
  rw [T.weight,transpose,T.touch] at e
  unfold fringe;omega
theorem makeToken (w:group cs j b=4) (e:overlap cs i j a b=1) :
    ∃ p, Token cs i a j p ∧ digit p j=b := by
  obtain ⟨p,⟨m,u,v⟩,_⟩:=oneCell e
  subst b;exact ⟨p,⟨m,u,w,e⟩,rfl⟩
theorem wideCut (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (T:Token cs i a j p) (hc:c<3) (ne:digit p k≠c) :
    (group cs k c≤4 → 3≤inc cs i j k a (digit p j) c) ∧
    (group cs k c≤6 → 1≤inc cs i j k a (digit p j) c) := by
  have h:=triple B ij ki kj U.range (d3 p j) hc (no3point T.touch T.mem T.mark rfl ne)
  rw [U.size,T.weight,twice,T.touch] at h
  obtain ⟨_,x,y,z⟩:=h
  unfold inc
  generalize overlap cs i k a c=t at *
  generalize overlap cs j k (digit p j) c=r at *
  constructor
  · intro g;apply Nat.le_of_not_gt;intro n
    rcases (show t+r=0 ∨ t+r=1 ∨ t+r=2 by omega) with l|l|l
    · specialize x (by omega);omega
    · specialize y (by omega);omega
    · specialize z (by omega);omega
  intro g;apply Nat.le_of_not_gt;intro n
  specialize x (by omega);omega
theorem unlike (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (T:Token cs i a j p) (R:Token cs i a k q) (ne:p≠q) :
    Two (fringe cs i a j p) (fringe cs i a k q) := by
  have bad:digit p k≠digit q k:=fun h=>ne (pointOnly R.touch R.mem R.mark rfl T.mem T.mark h)
  have h:=(wideCut B ij ki kj U T (d3 q k) bad).1 (by rw [R.weight];decide)
  unfold inc at h
  rw [R.touch] at h
  have aux (x:Nat) (u:x∈fiber cs j (digit p j)) (v:x∈fiber cs k (digit q k)) :
      x∈fringe cs i a j p ∧ x∈fringe cs i a k q := by
    obtain ⟨mx,jx⟩:=inF.mp u
    have kx:=(inF.mp v).2
    have nx:digit x i≠a:=by
      intro t
      have l:=pointOnly T.touch T.mem T.mark rfl mx t jx
      subst x;contradiction
    exact ⟨inA.mpr ⟨mx,jx,nx⟩,inA.mpr ⟨mx,kx,nx⟩⟩
  obtain ⟨x,y,m,n,r,s,v⟩:=plusTwo B (i:=j) (j:=k) (a:=digit p j) (b:=digit q k) (by omega)
  exact ⟨x,y,(aux x m n).1,(aux x m n).2,(aux y r s).1,(aux y r s).2,v⟩
theorem likeCap (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (T:Token cs i a j p) (R:Token cs i a k p) :
    overlap cs j k (digit p j) (digit p k)≤2 := by
  obtain ⟨c,d,w⟩:=wheel (d3 p k)
  have x:=w.sum B k
  rw [R.weight] at x
  have hc:=min3 B k c w.second;have hd:=min3 B k d w.third
  obtain ⟨u,v⟩:=wideCut B ij ki kj U T w.second w.ab
  obtain ⟨q,r⟩:=wideCut B ij ki kj U T w.third w.ac
  specialize v (by omega);specialize r (by omega)
  have high:4≤inc cs i j k a (digit p j) c + inc cs i j k a (digit p j) d:=by
    by_cases e:group cs k c≤4
    · specialize u e;omega
    · specialize q (by omega);omega
  have a1:=w.cross cs i k a;rw [R.touch,U.size] at a1
  have a2:=w.cross cs j k (digit p j);rw [T.weight] at a2
  unfold inc at high;omega
theorem like (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (T:Token cs i a j p) (R:Token cs i a k p) :
    ¬Two (fringe cs i a j p) (fringe cs i a k p) := by
  rintro ⟨x,y,m,n,r,s,v⟩
  obtain ⟨mx,jx,nx⟩:=inA.mp m
  obtain ⟨my,jy,ny⟩:=inA.mp r
  have cap:(fiber (fiber cs j (digit p j)) k (digit p k)).length≤2 := by
    rw [fiber_group,fiber_pair];exact likeCap B ij ki kj U T R
  apply noThree cap (shared.mpr ⟨mx,jx,(inA.mp n).2.1⟩)
    (shared.mpr ⟨my,jy,(inA.mp s).2.1⟩) (shared.mpr ⟨T.mem,rfl,rfl⟩) v
  · intro h;subst x;exact nx T.mark
  · intro h;subst y;exact ny T.mark
#print axioms like
#print axioms unlike
end K3.Tangent
