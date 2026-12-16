import ArcFinish
import CoveRule
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
namespace Bay
open K3.OldSheet
variable {n i j:Nat}
def quiet (cs:List Nat) (I:Col) (a:Nat) := ∀J,J≠I→∀b<3,group cs J b=4→overlap cs I J a b≠1
def cast8 (I:Col) (x:Nat) := rename (exch 8 I) x % 3^8
def chooseIn (I:Col) (a:Nat) (x:Nat) := digit x I==a
def liftH (cs:List Nat) (I:Col) (a:Nat):=(cs.filter (chooseIn I a)).map (cast8 I)
def liftM (cs:List Nat) (I:Col) (a:Nat):=(cs.filter (fun x=> !chooseIn I a x)).map (cast8 I)
theorem castGood (I:Col) (x:Nat):cast8 I x<3^8:=Nat.mod_lt _ (by decide)
theorem highSize (cs:List Nat) (I:Col)(a:Nat) : (liftH cs I a).length=group cs I a:=by
  rw [liftH,List.length_map]
  induction cs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [group,total_cons,List.filter_cons,chooseIn,beq_iff_eq,on] at *
    by_cases e:digit x I=a <;> simp [e,ih,Nat.add_comm]
theorem liftPerm (cs:List Nat) (I:Col)(a:Nat) : (liftH cs I a++liftM cs I a).Perm (cs.map (cast8 I)):=by
  rw [liftH,liftM,←List.map_append];exact (List.filter_append_perm _ _).map _
theorem castEq (I:Col) (x:Nat) : dig 8 (digit x I) (cast8 I x)=rename (exch 8 I) x:=by
  have h:=renamed_bound (exch 8 I) x
  have t:digit x I = rename (exch 8 I) x /3^8 :=by
    have g := digit_rename (exch 8 I) x 8
    rw [Ordered.exch_first] at g
    rw [←g,digit]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact h))
  rw [dig,t,Nat.mul_comm,cast8,Nat.div_add_mod]
theorem castHit (I:Col) (hi:i<8) (x:Nat) :
    byPlace (cast8 I x) i = digit x (exch 8 I ⟨i,by omega⟩):=by
  rw [cast8,One.lowPlace _ hi,←digit_rename (exch 8 I)]
  rfl
theorem imageAll (I:Col) (J:Col) (k:∀x,byPlace (cast8 I x) i=digit x J) (b:Nat):
    Fair.hits (liftH cs I a) i b+Fair.hits (liftM cs I a) i b=group cs J b:=by
  rw [Fair.hits,Fair.hits,←total_append,total_perm (liftPerm _ _ _)]
  simp only [total,List.map_map,Function.comp_def,qty,k,group,on]
theorem imageSome (I:Col) (J:Col) (k:∀x,byPlace (cast8 I x) i=digit x J) (b:Nat):
    Fair.hits (liftH cs I a) i b=overlap cs I J a b:=by
  induction cs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [Fair.hits,liftH,overlap,List.filter_cons,chooseIn,beq_iff_eq,total_cons] at *
    by_cases e:digit x I=a <;> simp [e,ih,List.map_cons,qty,k,on]
theorem axis (I:Col) (hi:i<8) : ∃J,J≠I ∧ ∀x,byPlace (cast8 I x) i=digit x J:=by
  refine ⟨_,?_,castHit I hi⟩
  intro e
  have g:=Ordered.exch_inj 8 I (e.trans (Ordered.exch_first _ _).symm)
  have h:=congrArg Fin.val g;change i=8 at h;omega

theorem source (I J:Col)(j:J≠I):∃i<8,∀x,byPlace (cast8 I x) i=digit x J:=by
  let K:=exch 8 I J
  have e:K≠8:=by
    intro h;exact j (Ordered.exch_inj 8 I (h.trans (Ordered.exch_second 8 I).symm))
  have t:K.val<8:=by
    have v:K.val<9:=K.isLt
    have d:K.val≠8:=fun h=>e (Fin.ext h)
    omega
  refine ⟨K.val,t,?_⟩;intro x
  have u:=castHit I t x
  change byPlace _ _=digit x (exch 8 I (exch 8 I J)) at u
  rwa [exchTwice] at u

theorem lift (F:Facts cs)(g:group cs I a=3)(dr:quiet cs I a) :
    Cove.Live (liftH cs I a) (liftM cs I a):=by
  obtain ⟨x,y,z,B⟩:=unpack F g
  have h:=B.good
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v m;obtain ⟨w,_,rfl⟩:=List.mem_map.mp m;exact castGood _ _
  · intro v m;obtain ⟨w,_,rfl⟩:=List.mem_map.mp m;exact castGood _ _
  · have l:=(liftPerm cs I a).length_eq
    rw [List.length_append,List.length_map,F.shape.2.2,highSize,g] at l;omega
  · intro i hi b hb
    obtain ⟨J,j,k⟩:=axis I hi
    have lo:=Arc.uniqueColumn F.shape F.cover g J j b hb
    have n:=dr J j b hb
    have off:= (K3.Bridge.fullCross cs F.shape F.cover).2.1 I J a b (Ne.symm j) h hb
    have t:=imageAll (cs:=cs) (a:=a) I J k b
    rw [imageSome I J k b] at t
    rw [Cove.req,imageSome I J k b,Cove.need]
    split<;>omega
  intro t ht
  obtain ⟨v,m,e⟩:=cover_swap F.shape.1 F.cover 8 I (dig 8 a t) (dbnd h ht)
  obtain ⟨w,mw,rfl⟩:=List.mem_map.mp m
  rw [←castEq I w,dstep _ _ (castGood _ _) ht] at e
  by_cases u:digit w I=a
  · refine .inl ⟨cast8 I w,List.mem_map_of_mem (List.mem_filter.mpr ⟨mw,?_⟩),by omega⟩
    simp [chooseIn,u]
  rw [if_neg u] at e
  refine .inr ⟨cast8 I w,List.mem_map_of_mem (List.mem_filter.mpr ⟨mw,?_⟩),by omega⟩
  simp [chooseIn,u]
theorem upper (B:Trio cs I a x y z)(A:Arrow cs I a J b x)(k:K≠I)(kj:K≠J):
    group cs K (digit x K)+overlap cs I K a (digit x K)≤6:=by
  obtain ⟨v,w,t⟩:=Tangent.wheel (val x K)
  have u:=Arc.uniqueColumn B.F.shape B.F.cover B.size K k
  have d:=seen A B k kj t.second t.ab (u _ t.second)
  have e:=seen A B k kj t.third t.ac (u _ t.third)
  have h:=Spread.sumProd (K:=K) A t
  have m:=firstSum (cs:=cs) t K
  have q:=overlapSum B K t
  rw [B.F.shape.2.2] at m;omega
theorem arrowOf (B:Trio cs I a x y z)(j:J≠I)(h:group cs J b=4)(t:overlap cs I J a b=1):
    ∃v w r,Trio cs I a v w r ∧ Arrow cs I a J b v:=by
  obtain ⟨v,m,i,k⟩:=witness t
  have u:Arrow cs I a J b v:=⟨Ne.symm j,h,t,m,i,k⟩
  rcases B.only m i with rfl|rfl|rfl
  · exact ⟨_,_,_,B,u⟩
  · exact ⟨_,_,_,B.swap,u⟩
  · exact ⟨_,_,_,B.flip.swap,u⟩
theorem quietOf (F:Facts cs) (g:group cs I a=3)(k:K≠I) (t:overlap cs I K a c=3):
    quiet cs I a:=by
  obtain ⟨x,y,z,B⟩:=unpack F g
  intro J j b _ s h
  obtain ⟨v,w,r,U,A⟩:=arrowOf B j s h
  have d:=t
  rw [U.piece] at d
  have ev:digit v K=c:=by
    by_cases e:digit v K=c
    · exact e
    rw [on,if_neg e,on,on] at d;split at d<;>split at d<;>omega
  have kj:K≠J:=by
    intro e;subst J
    rw [A.bx] at ev
    rw [ev] at h;omega
  have u:=upper U A k kj
  have f:=Arc.uniqueColumn F.shape F.cover g K k _ (val v K)
  rw [ev] at f u;omega
end Bay
end K3.Fair.Ridge
