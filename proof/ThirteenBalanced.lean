import ThirteenRace
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tangent
set_option maxHeartbeats 24000000
open K3.OldTwelve K3.Double
variable {cs:List Nat} {p q a b c d e x y z:Nat} {i j k l:Col}

variable {js:List Col}
theorem constChoice (B:Context cs) (U:Sparse cs i a) (nd:js.Nodup) (n:7≤js.length)
    (all:∀ j∈js,i≠j) (f:Col→Nat) (F:∀ j∈js,Token cs i a j (f j)) :
    ∃ p∈fiber cs i a,∀ j∈js,f j=p := by
  let X := fun j=>fringe cs i a j (f j)
  have h:Race js f X:=by
    refine ⟨nd,fun j m=>Nat.le_of_eq (F j m).size,?_,?_⟩
    · intro j m k l jk e
      have t:=F k l
      rw [←e] at t
      dsimp only [X];rw [←e]
      exact like B (all j m) (all k l).symm jk.symm U (F j m) t
    · intro j m k l ne
      have kj:k≠j:=by intro eq;subst k;contradiction
      exact unlike B (all j m) (all k l).symm kj U (F j m) (F k l) ne
  exact constant h (s:=fiber cs i a) (B.unique.sublist List.filter_sublist)
    (by rw [fiber_group,U.size]) (fun j m=>inF.mpr ⟨(F j m).mem,(F j m).mark⟩) n
theorem littleVote (B:Context cs) (U:Sparse cs i a) (nd:js.Nodup) (n:7≤js.length)
    (all:∀ j∈js,i≠j) (ok:∀ j∈js, ∃p,Token cs i a j p) :
    ∃ p∈fiber cs i a,∀ j∈js, Token cs i a j p ∧ ∀ q, Token cs i a j q → q=p := by
  obtain ⟨f,F⟩:=choices js _ ok
  obtain ⟨p,m,h⟩:=constChoice B U nd n all f F
  refine ⟨p,m,?_⟩
  intro j mj
  refine ⟨h j mj ▸ F j mj,?_⟩
  intro q t
  let g := fun k:Col=>if k=j then q else f k
  have G (k:Col) (mk:k∈js):Token cs i a k (g k):=by
    unfold g;split
    · rename_i e;subst k;exact t
    · exact F k mk
  obtain ⟨r,_,s⟩:=constChoice B U nd n all g G
  obtain ⟨k,l⟩:=someMem (xs:=js.erase j) (by rw [List.length_erase_of_mem mj];omega)
  have ne:k≠j:=by intro e;subst k;exact nd.not_mem_erase l
  have mk:=List.mem_of_mem_erase l
  have z:=s k mk
  simp only [g,if_neg ne] at z
  have a1:=s j mj
  simp only [g,if_true] at a1
  exact a1.trans (z.symm.trans (h k mk))
theorem small (B:Context cs) (U:Sparse cs i a) (ij:i≠j)
    (hb:b<3) (n:group cs j b≤4) :
    2≤overlap cs i j a b ∨ ∃ p,Token cs i a j p ∧ digit p j=b := by
  have s:=min3 B j b hb
  have e:=eight B i j a b ij U.range hb;rw [U.size] at e
  by_cases t:2≤overlap cs i j a b
  · exact .inl t
  have w:group cs j b=4 := by
    by_cases z:group cs j b=3
    · exact False.elim (t (dense B ij U ⟨hb,z⟩))
    · omega
  exact .inr (makeToken w (by omega))
theorem missing (B:Context cs) (U:Sparse cs i a) (ij:i≠j) (no:¬∃p,Token cs i a j p) :
    (∃ b,Sparse cs j b) ∧ ∃ b<3,group cs j b=5 ∧ overlap cs i j a b=0 := by
  have h (b:Nat) (hb:b<3) : group cs j b≤4 → 2≤overlap cs i j a b:=by
    intro s
    rcases small B U ij hb s with e|⟨p,m,_⟩
    · exact e
    exact False.elim (no ⟨p,m⟩)
  have a0:=min3 B j 0 (by decide);have a1:=min3 B j 1 (by decide);have a2:=min3 B j 2 (by decide)
  have v0:=h 0 (by decide);have v1:=h 1 (by decide);have v2:=h 2 (by decide)
  have g:=sum_groups cs j;rw [B.len] at g
  have f:=split_overlaps cs i j a;rw [U.size] at f
  constructor
  · rcases (show group cs j 0=3 ∨ group cs j 1=3 ∨ group cs j 2=3 by omega) with t|t|t
    · exact ⟨0,by decide,t⟩
    · exact ⟨1,by decide,t⟩
    · exact ⟨2,by decide,t⟩
  · rcases (show group cs j 0=5 ∧ overlap cs i j a 0=0 ∨ group cs j 1=5 ∧ overlap cs i j a 1=0 ∨
        group cs j 2=5 ∧ overlap cs i j a 2=0 by omega) with t|t|t
    · exact ⟨0,by decide,t⟩
    · exact ⟨1,by decide,t⟩
    · exact ⟨2,by decide,t⟩
theorem singletonSplit (B:Context cs) (U:Sparse cs i a) (ij:i≠j)
    (h:Token cs i a j p ∧ ∀q,Token cs i a j q → q=p) :
    ∃b c, Wheel (digit p j) b c ∧ overlap cs i j a b=2 ∧ overlap cs i j a c=0 := by
  have local2 (b:Nat) (hb:b<3) (ne:digit p j≠b) (cap:group cs j b≤4) :
      2≤overlap cs i j a b := by
    rcases small B U ij hb cap with r|⟨q,t,z⟩
    · exact r
    · rw [h.2 q t] at z;contradiction
  obtain ⟨b,c,w⟩:=wheel (d3 p j)
  have r:=w.sum B j;rw [h.1.weight] at r
  have s:=w.cross cs i j a;rw [U.size,h.1.touch] at s
  by_cases v:group cs j b≤4
  · have z:=local2 b w.second w.ab v
    exact ⟨b,c,w,by omega,by omega⟩
  · have z:=local2 c w.third w.ac (by omega)
    exact ⟨c,b,w.swap,by omega,by omega⟩

theorem allTokens (B:Context cs) (U:Sparse cs i a) (ij:i≠j) :
    ∃p,Token cs i a j p := by
  apply Classical.byContradiction;intro no
  obtain ⟨⟨b,V⟩,d,hd,z,s⟩:=missing B U ij no
  let js:=(cols.erase i).erase j
  have mj:j∈cols.erase i:=Family.outsideMem.mpr ij
  have len:js.length=7:=by unfold js;rw [List.length_erase_of_mem mj,Family.outsideL]
  have ki (k:Col) (m:k∈js): i≠k:=Family.outsideMem.mp (List.mem_of_mem_erase m)
  have kj (k:Col) (m:k∈js): k≠j:=by intro e;subst k;exact (Family.outsideN i).not_mem_erase m
  have wide (k:Col) (m:k∈js) (c:Nat) (hc:c<3):4≤group cs k c:=
    zeroCut B ij (ki k m).symm (kj k m) U.range hd hc s (by rw [U.size,z];decide)
  have ok (k:Col) (m:k∈js):∃ p,Token cs i a k p := by
    apply Classical.byContradiction;intro fail
    obtain ⟨⟨c,w⟩,_⟩:=missing B U (ki k m) fail
    have r:=wide k m c w.range;rw [w.size] at r;omega
  obtain ⟨p,_,h⟩:=littleVote B U ((Family.outsideN i).erase j) (Nat.le_of_eq len.symm) ki ok
  obtain ⟨k,m⟩:=someMem (xs:=js) (by omega)
  obtain ⟨e,c,w,_,t⟩:=singletonSplit B U (ki k m) (h k m)
  have u:=w.sum B k;rw [(h k m).1.weight] at u
  have v:=wide k m e w.second
  have r:=zeroCut B (ki k m) ij.symm (kj k m).symm U.range w.third V.range t (by rw [U.size];omega)
  rw [V.size] at r;omega
theorem outsidePair {s:List Nat} (nd:s.Nodup) (n:s.length=3) (m:p∈s) :
    ∃x∈s,∃y∈s,x≠p ∧ y≠p ∧ x≠y := by
  have l:(s.erase p).length=2:=by rw [List.length_erase_of_mem m,n]
  obtain ⟨x,a1⟩:=someMem (xs:=s.erase p) (by omega)
  obtain ⟨y,a2⟩:=someMem (xs:=(s.erase p).erase x) (by rw [List.length_erase_of_mem a1,l];decide)
  have b1:=List.mem_of_mem_erase a2
  refine ⟨x,List.mem_of_mem_erase a1,y,List.mem_of_mem_erase b1,?_,?_,?_⟩
  · intro e;subst x;exact nd.not_mem_erase a1
  · intro e;subst y;exact nd.not_mem_erase b1
  · intro e;subst y;exact (nd.erase p).not_mem_erase a2
theorem words (hx:x<3^9) (hy:y<3^9) (h:∀ j:Col, digit x j=digit y j) : x=y := by
  have e:decode 9 x=decode 9 y :=by rw [decode9 x hx,decode9 y hy,funext h]
  exact (encode_decode 9 x hx).symm.trans ((congrArg encode e).trans (encode_decode 9 y hy))
theorem noSparse (B:Context cs) (U:Sparse cs i a) : False := by
  obtain ⟨p,m,h⟩:=littleVote B U (Family.outsideN i) (by rw [Family.outsideL];decide)
    (fun _ hj=>Family.outsideMem.mp hj) (fun _ hj=>allTokens B U (Family.outsideMem.mp hj))
  obtain ⟨x,hx,y,hy,xp,yp,xy⟩:=outsidePair (s:=fiber cs i a) (B.unique.sublist List.filter_sublist)
    (by rw [fiber_group,U.size]) m
  obtain ⟨mx,ix⟩:=inF.mp hx;obtain ⟨my,iy⟩:=inF.mp hy
  apply xy;apply words (B.good x mx) (B.good y my)
  intro j
  by_cases ij:i=j
  · subst j;exact ix.trans iy.symm
  have v:=h j (Family.outsideMem.mpr ij)
  obtain ⟨b,c,w,_,u⟩:=singletonSplit B U ij v
  have one (z:Nat) (n:z∈cs) (iz:digit z i=a) (ne:z≠p): digit z j=b:=by
    rcases w.cases (d3 z j) with e|e|e
    · exact False.elim (ne (pointOnly v.1.touch v.1.mem v.1.mark rfl n iz e))
    · exact e
    · exact False.elim (disjoint_imp u z n iz e)
  exact (one x mx ix xp).trans (one y my iy yp).symm
theorem balanced (B:Context cs): MinGroup cs 4 := by
  intro i a ha
  have e:=min3 B i a ha
  by_cases h:group cs i a=3
  · exact False.elim (noSparse B (i:=i) (a:=a) ⟨ha,h⟩)
  · omega
#print axioms balanced
end K3.Tangent
