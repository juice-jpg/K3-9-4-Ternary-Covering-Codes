import Reduction
import Swap
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
def mask (s:Col→Nat):List Col→Nat→Nat
 | [],_=>0
 | i::A,x=>on x i (s i)+2*mask s A x
def rank (s:Col→Nat)(A:List Col)(x:Nat):=512*degree s x+mask s A x
def page (s:Col→Nat)(A:List Col):List Nat→Nat
 | []=>0
 | x::xs=>rank s A x*5120^xs.length+page s A xs
theorem single (s:Col→Nat)(x:Nat)(i:Col):on x i (s i)≤1:=by
  unfold on;split <;> decide
theorem fits (s:Col→Nat)(A:List Col)(x:Nat):mask s A x<2^A.length:=by
  induction A with
  | nil=>exact (by decide:0<1)
  | cons i A ih=>
    rw [List.length_cons,Nat.pow_succ,mask]
    have e:=single s x i
    omega
theorem exact9 (a:A.Perm cols):A.length=9:=a.length_eq.trans rfl
theorem ranked (s:Col→Nat)(a:A.Perm cols)(x:Nat):rank s A x<5120:=by
  have u:=fits s A x;rw [exact9 a] at u
  have b:degree s x≤9:=by
    have e:=total_le cols (fun i=>on x i (s i)) (fun _=>1) (fun i _=>single s x i)
    rw [total_const] at e
    exact e
  unfold rank;omega
theorem bounded (s:Col→Nat)(a:A.Perm cols)(cs:List Nat):page s A cs<5120^cs.length:=by
  induction cs with
  | nil=>exact (by decide:0<1)
  | cons x cs ih=>
    rw [page,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 5120]
    have r:=ranked s a x
    have b:=Nat.mul_le_mul_right (5120^cs.length) (show rank s A x+1≤5120 from r)
    rw [Nat.add_mul,Nat.one_mul] at b;omega
theorem firstGe (a:B.Perm cols)(l:xs.length=ys.length)
     (e:page s A (x::xs)≤page s B (y::ys)):rank s A x≤rank s B y:=by
  have ht:=bounded s a ys
  rw [page,page,l] at e
  apply Classical.byContradiction
  intro k
  have h:=Nat.mul_le_mul_right (5120^ys.length) (show rank s B y+1≤rank s A x by omega)
  rw [Nat.add_mul,Nat.one_mul] at h;omega
def Top (s:Col→Nat)(A:List Col)(cs:List Nat):Prop:=
 ∀B ds,B.Perm A→ds.Perm cs→page s B ds≤page s A cs
theorem best {α:Type}(P:α→Prop)(f:α→Nat)(n:Nat)
   (seed:∃x,P x)(b:∀x,P x→f x≤n):∃x,P x ∧ ∀y,P y→f y≤f x:=by
  induction n with
  | zero=>
    obtain ⟨x,h⟩:=seed
    exact ⟨x,h,fun y g=>Nat.le_trans (b y g) (Nat.zero_le _)⟩
  | succ n ih=>
    by_cases t:∃x,P x ∧ f x=n+1
    · obtain ⟨x,h,k⟩:=t
      exact ⟨x,h,fun y g=>by rw [k];exact b y g⟩
    apply ih
    intro x h
    have r:=b x h
    have l:f x≠n+1:=fun a=>t ⟨x,h,a⟩
    omega
theorem arrange (s:Col→Nat)(cs:List Nat):
    ∃A ds,A.Perm cols ∧ ds.Perm cs ∧ Top s A ds:=by
  let P:List Col×List Nat→Prop:=fun q=>q.1.Perm cols ∧ q.2.Perm cs
  have b:∀v:List Col×List Nat,P v→page s v.1 v.2≤5120^cs.length:=by
    intro v h
    have a:=bounded s h.1 v.2
    rw [h.2.length_eq] at a;exact Nat.le_of_lt a
  obtain ⟨⟨A,ds⟩,⟨a,m⟩,e⟩:=best P (fun v=>page s v.1 v.2) _
      ⟨(cols,cs),.refl _,.refl _⟩ b
  exact ⟨A,ds,a,m,fun B ds' h k=>e (B,ds') ⟨h.trans a,k.trans m⟩⟩
theorem moveFront {α:Type}{x:α}{xs:List α}(m:x∈xs):
    ∃ys,(x::ys).Perm xs:=by
  induction xs with
  | nil=>simp at m
  | cons a xs ih=>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨xs,.refl _⟩
    obtain ⟨ys,g⟩:=ih h
    exact ⟨a::ys,(List.Perm.swap _ _ _).trans (g.cons _)⟩
theorem sorted (a:A.Perm cols)(top:∀ds,ds.Perm cs→page s A ds≤page s A cs):
 cs.Pairwise (fun x y=>rank s A y≤rank s A x):=by
  induction cs with
  | nil=>exact .nil
  | cons x xs ih=>
    rw [List.pairwise_cons]
    constructor
    · intro y m
      obtain ⟨ys,p⟩:=moveFront (List.mem_cons_of_mem x m)
      have g:=p.length_eq;rw [List.length_cons,List.length_cons] at g
      exact firstGe a (by omega) (top _ p)
    apply ih
    intro ys p
    have h:=top (x::ys) (p.cons _)
    rw [page,page,p.length_eq] at h;omega
theorem flipEq (P R:List Col)(h:on x I (s I)=on x J (s J)):
   mask s (P++I::J::R) x=mask s (P++J::I::R) x:=by
  induction P with
  | nil=>simp only [List.nil_append,mask,h]
  | cons i P ih=>simp only [List.cons_append,mask,ih]
theorem flipLt (P R:List Col)(h:on x J (s J)<on x I (s I)):
   mask s (P++I::J::R) x<mask s (P++J::I::R) x:=by
  induction P with
  | nil=>simp only [List.nil_append,mask];omega
  | cons i P ih=>rw [List.cons_append,List.cons_append,mask,mask];omega
def Asc (s:Col→Nat)(i j:Col):List Nat→Prop
 | []=>True
 | x::xs=>on x i (s i)≤on x j (s j) ∧
   (on x i (s i)=on x j (s j)→Asc s i j xs)
theorem alignment (a:(P++I::J::R).Perm cols)
 (g:page s (P++J::I::R) cs≤page s (P++I::J::R) cs):Asc s I J cs:=by
  induction cs with
  | nil=>trivial
  | cons x xs ih=>
    rw [Asc]
    constructor
    · have e:=firstGe a rfl g
      unfold rank at e
      apply Classical.byContradiction;intro k
      have u:=flipLt P R (Nat.lt_of_not_le k)
      omega
    intro e;apply ih
    rw [page,page] at g
    unfold rank at g
    rw [flipEq P R e] at g;omega
theorem Top.columns (h:Top s A cs)(a:A.Perm cols)(d:A=P++I::J::R):Asc s I J cs:=by
  subst A
  apply alignment a
  exact h _ _ ((List.Perm.swap _ _ _).append_left P) (.refl _)
#print axioms arrange
#print axioms sorted
#print axioms Top.columns
end K3.Oyster
