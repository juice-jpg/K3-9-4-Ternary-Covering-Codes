import LagoonTrial
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Lagoon
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 1500000
open K3.OldPacket K3.OldSheet K3.OldTide
open K3.OldCut (flag)
variable {n m a b c d x y z w i j t s l r k p q u h e g f₁ f₂ : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v:Quad}
def colors := palette.filter (fun p=>decide (hits (small p) 0 (byPlace p.a 0) ≤ 1))
theorem strip (n a x i:Nat) (h:x<3^n) (t:i<n):
    byPlace (dig n a x) i=byPlace x i:=by
  rw [←One.lowPlace _ t,(dig_parts a h).2]
theorem front (n a x:Nat)(h:x<3^n):
    byPlace (dig n a x) n=byPlace a 0:=by
  rw [byPlace,(dig_parts a h).1];simp [byPlace]
theorem allColors {xs:List Quad} (ok:xs⊆palette)
    (pin:pinned xs.length (form xs).a (small (form xs))) : xs⊆colors:=by
  induction xs with
  | nil=>exact List.nil_subset _
  | cons p xs ih=>
    obtain ⟨m,e⟩:=List.cons_subset.mp ok
    obtain ⟨a,b,c,d⟩:=Qsmall (paletteOK e)
    refine List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩,ih e ?_⟩
    · have g:=pin xs.length (by simp)
      simp only [hits,small,form,place,total_cons,total_nil,qty,front _ p.a _ a,front _ p.b _ b,
       front _ p.c _ c,front _ p.d _ d] at g
      exact g
    intro i hi
    have g:=pin i (by simp;omega)
    simp only [hits,small,form,place,total_cons,total_nil,qty,strip _ p.a _ _ a hi,strip _ p.b _ _ b hi,
       strip _ p.c _ _ c hi,strip _ p.d _ _ d hi] at g
    exact g
def same (u v:Quad):= u.a==v.a && u.b==v.b && u.c==v.c && u.d==v.d
theorem same_eq {u v:Quad} (h:same u v=true):u=v:=by
  cases u;cases v
  simp [same,Bool.and_eq_true,beq_iff_eq] at h; simp [h]
def Layer (qs:List Quad):Prop :=∀v:Quad, Possible v→qualify v→∃u∈qs,Possible u ∧ stamp u=stamp v
def probe (t:Catalogue) (qs:List Quad) (v:Quad) :=
 if qualify v ∧ aligned v then shows v t || qs.any (same v) else true
theorem beginLayer {t:Catalogue}{qs:List Quad} (equiv:Verified t)
    (verified:OldSixBill.visit (probe t qs) 7 colors []=true) : Layer qs:=by
  intro v h e
  obtain ⟨u,A,w⟩:=Trial.arrange (v:=v) ⟨h,e,rfl⟩
  obtain ⟨xs,len,ok,q⟩:=pack (n:=7) A.poss.good
  obtain ⟨a,_,I,j⟩:=convert ok
  rw [len] at I
  rw [q] at j
  have b:=A.image I;have align:=A.ordered I w
  rw [j] at b align
  have l:(xs.map paint).length=7:=by rwa [List.length_map]
  have smalls:=allColors a (by rw [l];exact b.poss.pin)
  obtain ⟨ys,g,r⟩:=OldSixBill.walk verified smalls l
  rw [List.append_nil] at g
  obtain ⟨f,J,k⟩:=permute g (paletteOK a)
  rw [l] at J
  have live:=b.image J;have sorted:=b.ordered J align
  rw [k] at live sorted
  rw [probe,if_pos ⟨live.choice,sorted⟩,Bool.or_eq_true] at r
  rcases r with r|r
  · obtain ⟨M,L,B⟩:=live.poss;exact False.elim (equiv _ r B)
  obtain ⟨q',m,n⟩:=List.any_eq_true.mp r
  exact ⟨_,(same_eq n).symm ▸ m,live.poss,live.form⟩
#print axioms beginLayer
def kept0 : List Quad := [⟨0,1093,2145,1537⟩,⟨0,1093,2065,1935⟩,⟨0,1093,2173,1827⟩,⟨0,1093,2065,1941⟩,⟨0,1093,2146,1779⟩,⟨0,1093,2173,1806⟩,⟨0,1093,2173,1833⟩,⟨0,1093,2065,1939⟩,⟨0,1093,2065,241⟩,⟨0,1093,2065,1942⟩,⟨0,1093,2146,1861⟩,⟨0,1093,2173,2077⟩,⟨0,1093,2146,1781⟩,⟨0,1093,2173,1727⟩,⟨0,1093,2173,1808⟩,⟨0,1093,2173,2078⟩,⟨0,1093,2182,1790⟩,⟨0,1093,2182,1817⟩,⟨0,1093,2065,189⟩,⟨0,1093,2146,1701⟩,⟨0,1093,2173,1701⟩,⟨0,1093,2173,2052⟩,⟨0,1093,2173,21⟩,⟨0,1093,2182,737⟩]
def kept1 : List Quad := [⟨0,1093,2065,1935⟩,⟨0,1093,2065,1939⟩,⟨0,1093,2065,241⟩,⟨0,1093,2146,1861⟩,⟨0,1093,2173,2077⟩,⟨0,1093,2173,1727⟩,⟨0,1093,2173,2078⟩]
def kept2 : List Quad := [⟨0,1093,2173,2077⟩,⟨0,1093,2173,2078⟩]
def kept3 : List Quad := [⟨0,1093,2173,2077⟩]
end K3.Fair.Lagoon
