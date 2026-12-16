import ThirteenFloor
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Tangent
set_option maxHeartbeats 24000000
open K3.OldTwelve K3.Double
variable {cs:List Nat} {p q a b c d e x y z:Nat} {i j k l:Col}

structure Wheel (a b c : Nat) : Prop where
  first : a<3
  second : b<3
  third : c<3
  ab : a≠b
  ac : a≠c
  bc : b≠c
theorem Wheel.swap (s:Wheel a b c) : Wheel a c b := ⟨s.first,s.third,s.second,s.ac,s.ab,s.bc.symm⟩
theorem Wheel.roll (s:Wheel a b c) : Wheel b c a := ⟨s.second,s.third,s.first,s.bc,s.ab.symm,s.ac.symm⟩
theorem Wheel.cases (s:Wheel a b c) (h:d<3) : d=a ∨ d=b ∨ d=c := by
  obtain ⟨_,_,_,_,_,_⟩ := s; omega
theorem wheel (ha:a<3) : ∃ b c, Wheel a b c := by
  rcases (show a=0∨a=1∨a=2 by omega) with rfl|rfl|rfl
  · exact ⟨1,2,by constructor <;> decide⟩
  · exact ⟨2,0,by constructor <;> decide⟩
  · exact ⟨0,1,by constructor <;> decide⟩
theorem Wheel.order (s:Wheel a b c) (f:Nat→Nat) : f a + f b + f c=f 0 + f 1 + f 2 := by
  obtain ⟨_,_,_,_,_,_⟩ := s
  rcases (show a=0∨a=1∨a=2 by omega) with rfl|rfl|rfl <;>
    rcases (show b=0∨b=1∨b=2 by omega) with rfl|rfl|rfl <;>
    rcases (show c=0∨c=1∨c=2 by omega) with rfl|rfl|rfl <;> omega
theorem Wheel.sum (s:Wheel a b c) (B:Context cs) (i:Col) :
    group cs i a + group cs i b + group cs i c =13 :=
  (s.order (group cs i)).trans ((sum_groups cs i).trans B.len)
theorem Wheel.cross (s:Wheel a b c) (cs:List Nat) (i j:Col) (d:Nat) :
    overlap cs i j d a + overlap cs i j d b + overlap cs i j d c = group cs i d :=
  (s.order (overlap cs i j d)).trans (split_overlaps cs i j d)
theorem d3 (x:Nat) (i:Col) : digit x i<3 := Nat.mod_lt _ (by decide)
theorem bound7 (B:Context cs) (i:Col) (ha:a<3) : group cs i a ≤ 7 := by
  obtain ⟨b,c,w⟩ := wheel ha
  have u := min3 B i b w.second
  have v := min3 B i c w.third
  have e := w.sum B i;omega
theorem intersects (m:p∈cs) (u:digit p i=a) (v:digit p j=b) : 1≤overlap cs i j a b := by
  by_cases h:overlap cs i j a b=0
  · exact False.elim (disjoint_imp h p m u v)
  · omega
theorem pointOnly (e:overlap cs i j a b=1)
    (m:p∈cs) (u:digit p i=a) (v:digit p j=b)
    (n:x∈cs) (w:digit x i=a) (z:digit x j=b) : x=p := by
  obtain ⟨_,_,h⟩:=oneCell e
  exact (h x n w z).trans (h p m u v).symm
theorem no3point (e:overlap cs i j a b=1)
    (m:p∈cs) (u:digit p i=a) (v:digit p j=b)
    (ne:digit p k≠c) : NoTriple cs i j k a b c := by
  intro x n
  by_cases w:digit x i=a
  · by_cases z:digit x j=b
    · rw [pointOnly e m u v n w z]
      exact .inr (.inr ne)
    · exact .inr (.inl z)
  · exact .inl w
theorem zeroCut (B:Context cs) (ij:i≠j) (ki:k≠i) (kj:k≠j)
    (ha:a<3) (hb:b<3) (hc:c<3) (e:overlap cs i j a b=0)
    (s:group cs i a+group cs j b≤8) : 4≤group cs k c := by
  have no : NoTriple cs i j k a b c := by
    intro x n
    by_cases w:digit x i=a
    · exact .inr (.inl (disjoint_imp e x n w))
    · exact .inl w
  obtain ⟨u,v,w,z⟩ := triple B ij ki kj ha hb hc no
  have l := disjoint_le e k c
  apply Nat.le_of_not_gt;intro h
  rcases (show twice cs i j k a b c=0 ∨ twice cs i j k a b c=1 ∨ twice cs i j k a b c=2 ∨ twice cs i j k a b c=3 by omega) with f|f|f|f
  · exact u f
  · specialize v f;omega
  · specialize w f;omega
  · specialize z f;omega
theorem plusTwo (B:Context cs) (e:2≤overlap cs i j a b) : Two (fiber cs i a) (fiber cs j b) := by
  let s:=fiber (fiber cs i a) j b
  have n:s.Nodup := (B.unique.sublist List.filter_sublist).sublist List.filter_sublist
  have t:2≤s.length := by unfold s;rw [fiber_group,fiber_pair];exact e
  obtain ⟨x,m⟩:=someMem (xs:=s) (by omega)
  obtain ⟨y,r⟩:=someMem (xs:=s.erase x) (by rw [List.length_erase_of_mem m];omega)
  obtain ⟨mx,h,g⟩:=shared.mp m
  obtain ⟨my,h',g'⟩:=shared.mp (List.mem_of_mem_erase r : y∈s)
  exact ⟨x,y,inF.mpr ⟨mx,h⟩,inF.mpr ⟨mx,g⟩,inF.mpr ⟨my,h'⟩,inF.mpr ⟨my,g'⟩,
    fun eq=>n.not_mem_erase (eq.symm ▸ r : x∈s.erase x)⟩
theorem erases (l:List Col) (a:Col) : l.length≤(l.erase a).length+1 := by
  by_cases n:a∈l
  · rw [List.length_erase_of_mem n];omega
  · rw [List.erase_of_not_mem n];omega
theorem fourth (i j k:Col) : ∃ l:Col, l≠i ∧ l≠j ∧ l≠k := by
  have t:0<(((cols.erase i).erase j).erase k).length := by
    have a:=erases (l:=cols) (a:=i)
    have b:=erases (l:=cols.erase i) (a:=j)
    have c:=erases (l:=(cols.erase i).erase j) (a:=k)
    have e:=cSize
    omega
  obtain ⟨l,m⟩:=someMem t
  refine ⟨l,?_,?_,?_⟩
  · intro e;subst l;exact colsUnique.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase m))
  · intro e;subst l;exact (colsUnique.erase i).not_mem_erase (List.mem_of_mem_erase m)
  · intro e;subst l;exact ((colsUnique.erase i).erase j).not_mem_erase m
end K3.Tangent
