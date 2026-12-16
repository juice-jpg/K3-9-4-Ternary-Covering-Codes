import ThirteenBase
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tangent
set_option maxHeartbeats 24000000
open K3.OldTwelve K3.Double
variable {cs:List Nat} {p q a b c d e x y z:Nat} {i j k l:Col}

def inc (cs:List Nat) (i j k:Col) (a b c:Nat) := overlap cs i k a c + overlap cs j k b c
theorem offset (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (V:Sparse cs j b) (e:overlap cs i j a b=1)
    (m:p∈cs) (u:digit p i=a) (v:digit p j=b) (hc:c<3) (ne:digit p k≠c) :
    1≤inc cs i j k a b c ∧ (inc cs i j k a b c<3 → 6≤group cs k c) := by
  have r:=triple B ij ki kj U.range V.range hc (no3point e m u v ne)
  rw [U.size,V.size,twice,e] at r
  obtain ⟨_,x,y,z⟩:=r
  have h:=bound7 B k hc
  unfold inc
  constructor
  · apply Nat.le_of_not_gt;intro t
    specialize x (by omega);omega
  intro t
  rcases (show overlap cs i k a c + overlap cs j k b c=0 ∨ overlap cs i k a c + overlap cs j k b c=1 ∨ overlap cs i k a c + overlap cs j k b c=2 by omega) with l|l|l
  · specialize x (by omega);omega
  · specialize y (by omega);omega
  · specialize z (by omega);omega
theorem shapeNum {g h r x y u v:Nat} (p3:3≤g) (q3:3≤h) (r3:3≤r)
    (sum:g+h+r=13) (cap:x+y+u+v=6) (a:1≤x) (b:1≤y)
    (s:1≤u ∧ (u<3→6≤h)) (t:1≤v ∧ (v<3→6≤r)) :
    x=1 ∧ y=1 ∧ g≤4 ∧ ((g+h≤7 ∧ u=3) ∨ (g+r≤7 ∧ v=3)) := by
  by_cases m:u<3
  · have mh:=s.2 m
    have q:3≤v:=by apply Nat.le_of_not_gt;intro z;have e:=t.2 z;omega
    omega
  · have e:=t.2 (by omega)
    omega
theorem shape (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (V:Sparse cs j b) (e:overlap cs i j a b=1)
    (m:p∈cs) (u:digit p i=a) (v:digit p j=b) :
    overlap cs i k a (digit p k)=1 ∧ overlap cs j k b (digit p k)=1 ∧
    group cs k (digit p k)≤4 ∧ ∃ c<3,digit p k≠c ∧
    group cs k (digit p k)+group cs k c≤7 ∧ inc cs i j k a b c=3 := by
  obtain ⟨c,d,w⟩:=wheel (d3 p k)
  have r:=w.cross cs i k a;have s:=w.cross cs j k b
  rw [U.size] at r;rw [V.size] at s
  obtain ⟨r1,r2,r3,h⟩:=shapeNum (min3 B k _ w.first) (min3 B k c w.second) (min3 B k d w.third)
    (w.sum B k) (by unfold inc;omega) (intersects m u (rfl:digit p k=digit p k)) (intersects m v (rfl:digit p k=digit p k))
    (offset B ij ki kj U V e m u v w.second w.ab) (offset B ij ki kj U V e m u v w.third w.ac)
  refine ⟨r1,r2,r3,?_⟩
  rcases h with h|h
  · exact ⟨c,w.second,w.ab,h⟩
  · exact ⟨d,w.third,w.ac,h⟩
theorem fork (B:Context cs) (ki:k≠i)
    (U:Sparse cs i a) (V:Sparse cs j b) (W:Sparse cs k c) (e:overlap cs i j a b=1)
    (m:p∈cs) (u:digit p i=a) (v:digit p j=b) (n:digit p k≠c)
    (f:overlap cs i k a c=1) (g:overlap cs j k b c=2) : False := by
  obtain ⟨q,⟨mq,uq,wq⟩,_⟩:=oneCell f
  have nq:digit q j≠b:=by
    intro z
    exact n ((congrArg (fun x=>digit x k) (pointOnly e m u v mq uq z)).symm.trans wq)
  obtain ⟨l,li,lj,lk⟩:=fourth i j k
  obtain ⟨s,t,h,_⟩:=shape B ki.symm li lk U W f mq uq wq
  have len:(avoid cs j k b c).length=1:=by
    have r:=avoidLen cs j k b c;rw [V.size,g] at r;omega
  obtain ⟨_,_,only⟩:=oneItem len
  have d:overlap cs j l b (digit q l)=0:=by
    apply Nat.eq_zero_of_not_pos;intro z
    obtain ⟨x,xj,xl⟩:=posCell z
    obtain ⟨mx,jx⟩:=inF.mp xj
    have lx:=(inF.mp xl).2
    by_cases kx:digit x k=c
    · exact nq ((congrArg (fun r=>digit r j) (pointOnly t mq wq rfl mx kx lx)).symm.trans jx)
    · have xp:=(only x (inA.mpr ⟨mx,jx,kx⟩)).trans (only p (inA.mpr ⟨m,v,n⟩)).symm
      subst x
      exact nq ((congrArg (fun r=>digit r j) (pointOnly s mq uq rfl m u lx)).symm.trans v)
  have r:=eight B j l b _ lj.symm V.range (d3 q l) d
  rw [V.size] at r;omega

theorem propagate (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (U:Sparse cs i a) (V:Sparse cs j b) (e:overlap cs i j a b=1)
    (m:p∈cs) (u:digit p i=a) (v:digit p j=b) : Sparse cs k (digit p k) := by
  obtain ⟨_,_,_,c,hc,n,cap,h⟩:=shape B ij ki kj U V e m u v
  have r:=min3 B k _ (d3 p k)
  by_cases z:group cs k c=3
  · have A:=eight B i k a c ki.symm U.range hc
    have D:=eight B j k b c kj.symm V.range hc
    rw [U.size,z] at A;rw [V.size,z] at D
    unfold inc at h
    rcases (show overlap cs i k a c=1 ∨ overlap cs j k b c=1 by omega) with x|x
    · exact False.elim (fork B ki U V ⟨hc,z⟩ e m u v n x (by omega))
    · exact False.elim (fork B kj V U ⟨hc,z⟩ ((transpose cs j i b a).trans e)
        m v u n x (by omega))
  · have t:= min3 B k c hc
    exact ⟨d3 p k,by omega⟩
theorem noStar (B:Context cs) (m:p∈cs)
    (all:∀ i:Col, Sparse cs i (digit p i))
    (sing:∀ i j:Col, i≠j → overlap cs i j (digit p i) (digit p j)=1) : False := by
  have lo:total cs (fun x=>agreements cols p x)=9*3:=by
    simp only [agreements]
    rw [total_swap cs cols (fun x i=>on x i (digit p i))]
    rw [total_eq cols _ (fun _=>3) (by intro i _;exact (all i).size),total_const,cSize]
  have hi:total cs (fun x=>agreements cols p x) ≤ total cs (fun x=>1+(if p=x then 8 else 0)):=by
    apply total_le;intro x n
    by_cases px:p=x
    · subst x
      apply Nat.le_trans (total_le cols _ (fun _=>1) (by intro i _; change _≤1; unfold on;split <;> decide))
      rw [total_const,cSize];simp
    · rw [if_neg px,Nat.add_zero]
      apply onlyOne colsUnique
      · intro i _; unfold on;split <;> decide
      intro i _ j _ s t
      have a:digit x i=digit p i:=by unfold on at s;split at s <;> omega
      have b:digit x j=digit p j:=by unfold on at t;split at t <;> omega
      exact Classical.byContradiction (fun ij=>px (pointOnly (sing i j ij) m rfl rfl n a b).symm)
  rw [total_add,total_const,B.len,Rich.atOne cs B.unique m 8] at hi
  omega
theorem dense (B:Context cs) (ij:i≠j) (U:Sparse cs i a) (V:Sparse cs j b) :
    2≤overlap cs i j a b := by
  have h:=eight B i j a b ij U.range V.range;rw [U.size,V.size] at h
  apply Nat.le_of_not_gt;intro z
  have e:overlap cs i j a b=1:=by omega
  obtain ⟨p,⟨m,u,v⟩,_⟩:=oneCell e
  subst a;subst b
  have all (k:Col):Sparse cs k (digit p k):=by
    by_cases ki:k=i
    · subst k;exact U
    by_cases kj:k=j
    · subst k;exact V
    exact propagate B ij ki kj U V e m rfl rfl
  have left (k:Col) (ki:k≠i):overlap cs i k (digit p i) (digit p k)=1:=by
    by_cases kj:k=j
    · subst k;exact e
    exact (shape B ij ki kj U V e m rfl rfl).1
  apply noStar B m all
  intro k l kl
  by_cases ki:k=i
  · subst k;exact left l kl.symm
  by_cases li:l=i
  · subst l;exact (transpose cs k i _ _).trans (left k ki)
  exact (shape B (Ne.symm ki) li kl.symm U (all k) (left k ki) m rfl rfl).2.1
#print axioms dense
end K3.Tangent
