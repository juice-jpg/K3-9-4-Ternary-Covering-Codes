import TwelveMixed
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K3.OldTwelve
open K3.Double

def Two (s t : List Nat) : Prop :=
  ∃ x y, x∈s ∧ x∈t ∧ y∈s ∧ y∈t ∧ x≠y

theorem Two.flip {s t : List Nat} (h : Two s t) : Two t s := by
  obtain ⟨x,y,u,v,w,z,e⟩ := h;exact ⟨x,y,v,u,z,w,e⟩

def Tri (s t r : List Nat) : Prop :=
  (∃x, x∈s ∧ x∈t ∧ x∈r) ∨ Two s t ∨ Two s r ∨ Two t r

structure Family where
  g : Col → List Nat
  t : Col → List Nat
  len : ∀ i, (g i).length=3
  nd : ∀ i, (g i).Nodup
  cap : ∀ i, (t i).length≤4
  tnd : ∀ i, (t i).Nodup
  dis : ∀ i x, x∈g i → x∉t i
  meets : ∀ i j, i≠j → ∃x, x∈g i ∧ x∈g j
  into : ∀ i j, i≠j → ∃x, x∈g i ∧ x∈t j
  tri : ∀ i j k, i≠j → k≠i → k≠j → Tri (g i) (g j) (g k)
  sid : ∀ i j k, i≠j → k≠i → k≠j → Tri (g i) (g j) (t k)

variable {cs : List Nat} {i j k : Col} {a b c : Nat}
theorem posCell (pos : 0<overlap cs i j a b) :
    ∃ x, x∈fiber cs i a ∧ x∈fiber cs j b := by
  obtain ⟨x,m⟩ := someMem (xs:=fiber (fiber cs i a) j b) (by rw [fiber_group,fiber_pair];exact pos)
  obtain ⟨e,h,g⟩ := shared.mp m
  exact ⟨x,inF.mpr ⟨e,h⟩,inF.mpr ⟨e,g⟩⟩

theorem tinyCell (B : Context cs) (small : ¬Two (fiber cs i a) (fiber cs j b)) :
    overlap cs i j a b≤1 := by
  apply onlyOne B.unique
  · intro r _; simp only [on];split <;> split <;> decide
  intro x mx y my ux uy
  have q (p : Nat) (mp : p∈cs) (p1 : 0<on p i a*on p j b) :
      p∈fiber cs i a ∧ p∈fiber cs j b := by
    unfold on at p1
    split at p1
    · rename_i f
      split at p1
      · rename_i g;exact ⟨inF.mpr ⟨mp,f⟩,inF.mpr ⟨mp,g⟩⟩
      · simp at p1
    · simp at p1
  obtain ⟨u,v⟩ := q x mx ux
  obtain ⟨w,z⟩ := q y my uy
  exact Classical.byContradiction (fun ne => small ⟨x,y,u,v,w,z,ne⟩)

theorem incidenceTri (B : Context cs) (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (u : Sparse cs i a) (v : Sparse cs j b) (w : c<3) (g : group cs k c≤4) :
    Tri (fiber cs i a) (fiber cs j b) (fiber cs k c) := by
  by_cases h : Two (fiber cs i a) (fiber cs j b)
  · exact .inr (.inl h)
  by_cases l : Two (fiber cs i a) (fiber cs k c)
  · exact .inr (.inr (.inl l))
  by_cases r : Two (fiber cs j b) (fiber cs k c)
  · exact .inr (.inr (.inr r))
  apply Or.inl;apply Classical.byContradiction
  intro no
  have none : NoTriple cs i j k a b c := by
    intro x m
    by_cases e : digit x i=a
    · by_cases f : digit x j=b
      · exact .inr (.inr (fun t => no ⟨x,inF.mpr ⟨m,e⟩,inF.mpr ⟨m,f⟩,inF.mpr ⟨m,t⟩⟩))
      · exact .inr (.inl f)
    · exact .inl e
  have small : twice cs i j k a b c≤3 := by
    have a1:=tinyCell B h;have a2:=tinyCell B l;have a3:=tinyCell B r
    unfold twice;omega
  have n := triple B ij ki kj u.range v.range w none small
  rw [u.size,v.size] at n
  unfold demand at n
  split at n
  · omega
  · split at n <;> omega

theorem side (B : Context cs) (h : Sparse cs i a) :
    ∃ b,b<3 ∧ b≠a ∧ group cs i b≤4 := by
  have h1 := sum_groups cs i
  rw [B.len] at h1
  have ha := h.range
  have gl := h.size
  have aux : ∀ a<3, group cs i a=3 →
    (0≠a ∧ group cs i 0≤4) ∨ (1≠a ∧ group cs i 1≤4) ∨ (2≠a ∧ group cs i 2≤4) := by
    intro b hb gb
    rcases (show b=0∨b=1∨b=2 by omega) with rfl|rfl|rfl <;> omega
  rcases aux a ha gl with r|r|r
  · exact ⟨0,by decide,r⟩
  · exact ⟨1,by decide,r⟩
  · exact ⟨2,by decide,r⟩

theorem getFamily (B : Context cs) : Nonempty Family := by
  obtain ⟨f,H⟩ := shortChoice B
  have s (i : Col) := H i (inS.mpr (fun reg => notMixed ⟨B,i,reg⟩))
  obtain ⟨v,W⟩ := functions (fun i b => b<3 ∧ b≠f i ∧ group cs i b≤4) (fun i => side B (s i))
  refine ⟨{ g := fun i => fiber cs i (f i), t := fun i => fiber cs i (v i),
            len := ?_, nd := ?_, cap := ?_, tnd := ?_, dis := ?_, meets := ?_, into := ?_,
            tri := ?_, sid := ?_ }⟩
  · intro i;rw [fiber_group];exact (s i).size
  · intro i;exact B.unique.sublist List.filter_sublist
  · intro i;rw [fiber_group];exact (W i).2.2
  · intro i;exact B.unique.sublist List.filter_sublist
  · intro i x m n;exact (W i).2.1 ((inF.mp n).2.symm.trans (inF.mp m).2)
  · intro i j ij;apply posCell
    have m:=meet B (s i) (s j) ij;omega
  · intro i j ij;apply posCell
    have e := eight B i j (f i) (v j) ij (s i).range (W j).1
    have q := (W j).2.2;rw [(s i).size] at e;omega
  · intro i j k ij ki kj
    exact incidenceTri B ij ki kj (s i) (s j) (s k).range (by rw [(s k).size];decide)
  · intro i j k ij ki kj
    exact incidenceTri B ij ki kj (s i) (s j) (W k).1 (W k).2.2
#print axioms getFamily
end K3.OldTwelve

namespace K3.OldTwelve
variable {s t u : List Nat} {x y z w : Nat}

theorem onlyTwo (len : s.length≤2) (a : x∈s) (b : y∈s) (ne : x≠y)
    (m : z∈s) : z=x ∨ z=y := by
  by_cases e : z=x
  · exact .inl e
  by_cases g : z=y
  · exact .inr g
  exact False.elim (noThree len a b m ne (Ne.symm e) (Ne.symm g))

theorem twoFill (h : Two s t) (n : s.length≤2) : s ⊆ t := by
  obtain ⟨a,b,ma,ta,mb,tb,ne⟩ := h
  intro z mz
  rcases onlyTwo n ma mb ne mz with rfl|rfl <;> assumption

theorem uniqueGap (len : s.length≤3) (twin : Two s t) (mx : x∈s) (nx : x∉t)
    (my : y∈s) (ny : y∉t) : x=y := by
  by_cases h : x=y
  · exact h
  obtain ⟨a,b,ma,ta,mb,tb,ne⟩ := twin
  have ax : a≠x := by intro eq;subst a;contradiction
  have bx : b≠x := by intro eq;subst b;contradiction
  have cap : (s.erase x).length≤2 := by rw [List.length_erase_of_mem mx];omega
  rcases onlyTwo cap ((List.mem_erase_of_ne ax).mpr ma)
    ((List.mem_erase_of_ne bx).mpr mb) ne ((List.mem_erase_of_ne (Ne.symm h)).mpr my)
      with rfl|rfl <;> contradiction

theorem noTwoGaps (len : s.length≤3) (h : Two t u) (a : x∈s) (b : y∈s)
    (ne : x≠y) (nx : x∉t) (ny : y∉u) (sub : ∀ z∈t, z∈u → z∈s) : False := by
  obtain ⟨v,w,vt,vu,wt,wu,d⟩ := h
  have vx : v≠x := by intro eq;subst v;contradiction
  have wx : w≠x := by intro eq;subst w;contradiction
  have cap : (s.erase x).length≤2 := by rw [List.length_erase_of_mem a];omega
  rcases onlyTwo cap ((List.mem_erase_of_ne vx).mpr (sub v vt vu))
    ((List.mem_erase_of_ne wx).mpr (sub w wt wu)) d ((List.mem_erase_of_ne ne.symm).mpr b)
      with rfl|rfl <;> contradiction

theorem uniqueHit (sm : ¬Two s t) (a : x∈s) (b : x∈t) (c : y∈s) (d : y∈t) :
    x=y := Classical.byContradiction fun ne => sm ⟨x,y,a,b,c,d,ne⟩

theorem twoErase (h : Two s t) (no : x∉t) : Two (s.erase x) t := by
  obtain ⟨a,b,ma,ta,mb,tb,ne⟩ := h
  have ax : a≠x := by intro eq;subst a;contradiction
  have bx : b≠x := by intro eq;subst b;contradiction
  exact ⟨a,b,(List.mem_erase_of_ne ax).mpr ma,ta,(List.mem_erase_of_ne bx).mpr mb,tb,ne⟩

theorem axes {α β γ : Type} {js : List α} (f : α → β) (g : α → γ)
    (localEq : ∀ j∈js, ∀ k∈js, f j=f k ∨ g j=g k) :
    (∀ j∈js, ∀ k∈js, f j=f k) ∨ (∀ j∈js, ∀ k∈js, g j=g k) := by
  by_cases same : ∀ j∈js, ∀ k∈js, f j=f k
  · exact .inl same
  have bad : ∃ j∈js, ∃ k∈js, f j≠f k := by
    apply Classical.byContradiction;intro d
    exact same (fun j mj k mk => Classical.byContradiction (fun n => d ⟨j,mj,k,mk,n⟩))
  obtain ⟨j,mj,k,mk,ne⟩ := bad
  have eq := (localEq j mj k mk).resolve_left ne
  have per (i : α) (mi : i∈js) : g i=g j := by
    rcases localEq i mi j mj with e|e
    · exact ((localEq i mi k mk).resolve_left (fun d => ne (e.symm.trans d))).trans eq.symm
    exact e
  exact .inr (fun i mi z mz => (per i mi).trans (per z mz).symm)

theorem choices (js : List Col) (p : Col → Nat → Prop)
    (existsSome : ∀ j∈js, ∃ x, p j x) : ∃ f : Col → Nat, ∀ j∈js, p j (f j) := by
  apply functions (fun j x => j∈js → p j x)
  intro j
  by_cases m : j∈js
  · obtain ⟨x,h⟩ := existsSome j m;exact ⟨x,fun _ => h⟩
  · exact ⟨0,fun t => False.elim (m t)⟩
end K3.OldTwelve

namespace K3.OldTwelve.Family
variable (A : Family) {i j k : Col}
theorem apart (ij : i≠j) : ∃ x∈A.g i, x∉A.g j := by
  obtain ⟨x,m,n⟩ := A.into i j ij
  exact ⟨x,m,fun e => A.dis j x e n⟩
theorem unique (sub : A.g i⊆A.g j) : i=j := by
  apply Classical.byContradiction;intro ij
  obtain ⟨x,m,n⟩ := A.apart ij;exact n (sub m)
theorem outsideN (i : Col) : (cols.erase i).Nodup := colsUnique.erase _
theorem outsideL (i : Col) : (cols.erase i).length=8 := by
  rw [List.length_erase_of_mem (allCols i),cSize]
theorem outsideMem : j∈cols.erase i ↔ i≠j := by
  constructor
  · intro m e;subst j;exact colsUnique.not_mem_erase m
  · intro e;exact (List.mem_erase_of_ne e.symm).mpr (allCols j)

noncomputable def hi (i : Col) := by
  classical
  exact (cols.erase i).filter fun j => decide (Two (A.g i) (A.g j))
noncomputable def lo (i : Col) := by
  classical
  exact (cols.erase i).filter fun j => !(decide (Two (A.g i) (A.g j)))
theorem big : j∈A.hi i ↔ i≠j ∧ Two (A.g i) (A.g j) := by
  classical
  simp [hi,outsideMem]
theorem small : j∈A.lo i ↔ i≠j ∧ ¬Two (A.g i) (A.g j) := by
  classical
  simp [lo,outsideMem]
theorem hiN (i : Col) : (A.hi i).Nodup := (outsideN i).sublist List.filter_sublist
theorem loN (i : Col) : (A.lo i).Nodup := (outsideN i).sublist List.filter_sublist
theorem degree (i : Col) : (A.hi i).length+(A.lo i).length=8 := by
  classical
  exact (split (fun j => decide (Two (A.g i) (A.g j))) (cols.erase i)).trans (outsideL i)
theorem dual (m : i∈A.lo j) : j∈A.lo i := by
  obtain ⟨ne,h⟩ := A.small.mp m
  exact A.small.mpr ⟨ne.symm,fun z => h z.flip⟩
end K3.OldTwelve.Family
