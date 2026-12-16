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
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open K3.Fair.Fan K3.Fair.Pivot
variable {I J K:Col}
def roll (I J:Col)(x:Nat):=rename (exch 7 (second I J)) (rename (exch 8 I) x)
def rest (I J:Col)(x:Nat):=roll I J x % 3^7
theorem restSmall (I J:Col)(x:Nat):rest I J x<3^7:=Nat.mod_lt _ (by decide)
def node (I J:Col)(a b x:Nat):=on x I a+on x J b
def toCol (I J:Col)(l:Col) := exch 8 I (exch 7 (second I J) l)
theorem location (ij:I≠J)(hi:i<7) :
   ∃K,K≠I ∧ K≠J ∧ ∀w,byPlace (rest I J w) i=digit w K:=by
  let v:Col:=⟨i,by omega⟩
  have inj {u t:Col} (h:toCol I J u=toCol I J t):u=t:=exch_inj _ _ (exch_inj _ _ h)
  have p:toCol I J 8=I:=by rw [toCol,fixed (by decide: (8:Col)≠7) (moved_second ij).symm,exch_first]
  have q:toCol I J 7=J:=by rw [toCol,exch_first,second,exchTwice]
  have d:v≠8 ∧ v≠7:=by simp [v,Fin.ext_iff];omega
  refine ⟨toCol I J v,fun h=>d.1 (inj (h.trans p.symm)),fun h=>d.2 (inj (h.trans q.symm)),?_⟩
  intro w
  rw [rest,One.lowPlace _ hi]
  change digit (roll I J w) v=_
  simp only [roll,digit_rename,toCol]
theorem mixed (g:Good 9 cs)(cov:Covers 9 4 cs)(ij:I≠J)(ha:a<3)(hb:b<3) :
   mixedCover 7 (cs.map (fun x=>(rest I J x,3+node I J a b x))):=by
  have after (f:Col→Col) : Good 9 (cs.map (rename f)):=by
    intro w m;obtain ⟨_,_,rfl⟩:=List.mem_map.mp m;exact renamed_bound _ _
  have u:=cover_swap g cov 8 I
  have v:=cover_swap (after _) u 7 (second I J)
  have z:Covers 9 4 (cs.map (roll I J)):=by simpa only [List.map_map,Function.comp_def,roll] using v
  have p:=cover_trim (cover_trim (cover_uniform z) a ha) b hb
  have e:trim 7 b (trim 8 a (uniform 5 (cs.map (roll I J))))=
      cs.map (fun x=>(rest I J x,3+node I J a b x)):=by
    unfold trim uniform
    simp only [List.map_map,Function.comp_def]
    apply List.map_inj_left.mpr
    intro x _
    have t:roll I J x/3^8=digit (roll I J x) 8:=(Nat.mod_eq_of_lt
       (show roll I J x/3^8<3 from Nat.div_lt_of_lt_mul (renamed_bound _ _))).symm
    have m:roll I J x %3^8 /3^7=digit (roll I J x) 7:=Nat.mod_mul_right_div_self _ (3^7) 3
    have i:digit (roll I J x) 8=digit x I:=by
      rw [roll,digit_rename,digit_rename,fixed (by decide:(8:Col)≠7) (moved_second ij).symm,exch_first]
    have j:digit (roll I J x) 7=digit x J:=by
      rw [roll,digit_rename,digit_rename,exch_first,second,exchTwice]
    rw [Nat.mod_mod_of_dvd _ (show 3^7∣3^8 by decide),t,m,i,j]
    unfold node on
    split<;>split<;>rfl
  rwa [e] at p
end K3.Fair.Lagoon
