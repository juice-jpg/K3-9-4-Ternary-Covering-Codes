import OysterMasks
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
structure Polar (s:Col→Nat)(A:List Col)(cs:List Nat):Prop where
  shape:Shape14 cs
  cover:Covers 9 4 cs
  minimum:MinGroup cs 4
  four:Four cs s
  linked:Linked cs s
  order:A.Perm cols
  sorted:Top s A cs
theorem Polar.plot (g:Polar s A cs):Plot (cs.map (mask s A)):=
  Oyster.plot g.shape g.four g.linked g.order g.sorted
def Witness (vs:List Nat):Prop:=
   ∃(s:Col→Nat)(A:List Col)(cs:List Nat),Polar s A cs ∧ vs=cs.map (mask s A)
def Done:Prop:=∀{vs:List Nat},Plot vs→Witness vs→False
theorem orient (r:ds.Perm cs)(shape:Shape14 cs)(cover:Covers 9 4 cs)
   (lower:MinGroup cs 4)(four:Four cs s)(linked:Linked cs s)
   (a:A.Perm cols)(t:Top s A ds):Polar s A ds:=by
  refine ⟨⟨fun _ m=>shape.1 _ (r.mem_iff.mp m),r.nodup_iff.mpr shape.2.1,
    r.length_eq.trans shape.2.2⟩,?_,?_,?_,?_,a,t⟩
  · intro z hz
    obtain ⟨x,m,d⟩:=cover z hz
    exact ⟨x,r.mem_iff.mpr m,d⟩
  · intro i a h;unfold group;rw [total_perm r];exact lower i a h
  · intro i;refine ⟨(four i).1,?_⟩;unfold group;rw [total_perm r];exact (four i).2
  intro i j d;unfold overlap;rw [total_perm r];exact linked i j d
theorem excludeLinked (d:Done)(shape:Shape14 cs)(cover:Covers 9 4 cs)
    (lower:MinGroup cs 4)(four:Four cs s)(linked:Linked cs s):False:=by
  obtain ⟨A,ds,a,m,t⟩:=arrange s cs
  have g:=orient m shape cover lower four linked a t
  exact d g.plot ⟨s,A,ds,g,rfl⟩
#print axioms excludeLinked
end K3.Oyster
