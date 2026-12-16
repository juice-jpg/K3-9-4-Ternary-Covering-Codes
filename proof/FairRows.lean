import FairSix
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q : Nat} {cs ds H M U Z : List Nat} {f:Nat→Nat}
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open K3.Tangent (Context)
namespace Triple
variable {T:Triple cs}
def toCol (T:Triple cs) (l:Col) := exch 8 T.i (exch 7 (second T.i T.j) (exch 6 (more T.i T.j T.k) l))
def rest (T:Triple cs) := tail6 T.i T.j T.k
def A6 (T:Triple cs):= T.doubles.map T.rest
def B6 (T:Triple cs):= T.alone.map T.rest
def C6 (T:Triple cs):= T.miss.map T.rest
theorem coordinate (T:Triple cs) (hi:i<6) :
    ∃l,T.out l ∧ ∀x,byPlace (T.rest x) i=digit x l:=by
  let v:Col:=⟨i,by omega⟩
  have s:=moved_second T.ij
  have m:=moved_more _ T.ki T.kj T.ij
  have inj {u t:Col} (h:T.toCol u=T.toCol t) : u=t :=
    exch_inj _ _ (exch_inj _ _ (exch_inj _ _ h))
  have Q:T.toCol 8=T.i:=by
    rw [toCol,fixed (by decide: (8:Col)≠6) m.1.symm,fixed (by decide: (8:Col)≠7) s.symm,exch_first]
  have R:T.toCol 7=T.j:=by
    rw [toCol,fixed (by decide: (7:Col)≠6) m.2.symm,exch_first,second,exchTwice]
  have S:T.toCol 6=T.k:=by
    rw [toCol,exch_first,more,exchTwice,exchTwice]
  have g: v≠8 ∧ v≠7 ∧ v≠6:=by simp [v,Fin.ext_iff];omega
  refine ⟨T.toCol v,⟨fun h=>g.1 (inj (h.trans Q.symm)),fun h=>g.2.1 (inj (h.trans R.symm)),fun h=>g.2.2 (inj (h.trans S.symm))⟩,?_⟩
  intro x
  rw [rest,tail6,One.lowPlace _ hi]
  change digit (turn T.i T.j T.k x) v=_
  simp only [turn,digit_rename,toCol]
theorem proj (B:Tangent.Context cs) (T:Triple cs) : OldCut.Can T.A6 T.B6 T.C6 :=by
  let xs:=take3 cs T.i T.j T.k T.a T.b T.c
  have caps : Caps 2 4 xs := by
    intro t h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    have e:=CrossBridge.no3 T.cap x m
    dsimp only;omega
  have t:=Tangent.fromMixed proper3 caps (project3 B.good B.cover T.ij T.ki T.kj T.A.1 T.B.1 T.C.1)
  have e (j:Nat) : lane (2+j) xs = (cs.filter (fun x=>T.digits x==j)).map T.rest:=by
    simp only [lane,xs,take3,List.filter_map,List.map_map,Function.comp_def,digits,rest]
    congr 1
    apply List.filter_congr;intro x _;apply Bool.eq_iff_iff.mpr;simp
  rw [show lane 4 xs=T.A6 from e 2,show lane 3 xs=T.B6 from e 1,show lane 2 xs=T.C6 from e 0] at t
  exact t
theorem partition (T:Triple cs) : (T.doubles++T.alone++T.miss).Perm cs :=by
  have v:=List.filter_append_perm (fun x=>T.digits x==2) cs
  have u:=List.filter_append_perm (fun x=>T.digits x==1) (cs.filter (fun x=>!(T.digits x==2)))
  have e:(cs.filter (fun x=>!(T.digits x==2))).filter (fun x=>T.digits x==1)=T.alone:=by
    rw [List.filter_filter,alone]
    apply List.filter_congr;intro x _;by_cases p:T.digits x=1<;>simp [p]
  have l:(cs.filter (fun x=>!(T.digits x==2))).filter (fun x=>!(T.digits x==1))=T.miss:=by
    rw [List.filter_filter,miss]
    apply List.filter_congr;intro x m
    have g:T.digits x≤2:=CrossBridge.no3 T.cap _ m
    rcases (show T.digits x=0 ∨ T.digits x=1 ∨ T.digits x=2 by omega) with h|h|h<;>simp [h]
  rw [e,l] at u
  rw [List.append_assoc]
  exact (u.append_left T.doubles).trans v
end Triple
namespace Triple
variable {T:Triple cs}
theorem amount (T:Triple cs) {l:Col} (e:∀x,byPlace (T.rest x) i=digit x l) (d:Nat) :
    total (T.A6++T.B6++T.C6) (qty i d)=group cs l d:=by
  rw [A6,B6,C6,←List.map_append,←List.map_append,total_perm (T.partition.map _)]
  simp only [group,total,List.map_map,Function.comp_def,qty,on,e]
theorem deposit (T:Triple cs) {l:Col} (e:∀x,byPlace (T.rest x) i=digit x l) (d:Nat)
    (p:∀x∈T.doubles,digit x l≠d):
    total T.B6 (qty i d)=T.hit l d :=by
  have w:total T.B6 (qty i d)=total T.alone (fun x=>T.digits x*on x l d):=by
    simp only [B6,total,List.map_map,Function.comp_def,qty,on,e]
    apply congrArg List.sum;apply List.map_congr_left
    intro x m
    have q:=beq_iff_eq.mp (List.mem_filter.mp m).2
    rw [q,Nat.one_mul]
  have h:total T.doubles (fun x=>T.digits x*on x l d)=0:=by
    rw [total_eq _ _ (fun _=>0) (fun x m=>by simp [on,p x m]),total_const,Nat.mul_zero]
  have u:total T.miss (fun x=>T.digits x*on x l d)=0:=by
    have g (x:Nat) (m:x∈T.miss):T.digits x=0:=beq_iff_eq.mp (List.mem_filter.mp m).2
    rw [total_eq _ _ (fun _=>0) (fun x m=>by simp [g x m]),total_const,Nat.mul_zero]
  rw [hit,←total_perm T.partition,total_append,total_append,h,u,w,Nat.zero_add,Nat.add_zero]
theorem pair (T:Triple cs) (t:T.level=2):∃x y,T.doubles=[x,y]:=by
  have n:=T.counts.1.trans t
  obtain ⟨x,xs,e⟩:=OldTwelve.pickHead (xs:=T.doubles) (by omega)
  rw [e,List.length_cons] at n
  obtain ⟨y,rfl⟩:=List.length_eq_one_iff.mp (show xs.length=1 by omega)
  exact ⟨x,y,e⟩
theorem mapZone (B:Tangent.Context cs) (t:T.level=2) (e:T.doubles=[x,y]) :
    Zone 6 (T.rest x) (T.rest y) T.B6 T.C6:=by
  have q:T.A6=[T.rest x,T.rest y]:=by rw [A6,e];rfl
  constructor
  · intro i hi d hd
    obtain ⟨l,_,p⟩:=T.coordinate hi
    rw [←q,T.amount p]; exact Tangent.balanced B _ _ hd
  · intro i hi
    obtain ⟨l,o,p⟩:=T.coordinate hi
    rw [p,p];exact (T.opposite B o t e).2.2
  intro i hi d hd a b
  obtain ⟨l,o,p⟩:=T.coordinate hi
  have n:∀x∈T.doubles,digit x l≠d:=by
    intro z m;rw [e] at m
    rw [p] at a b;simp at m;rcases m with rfl|rfl<;>assumption
  obtain ⟨h,g⟩:=T.quota B o t hd n
  have c:=T.amount p d
  rw [q,List.append_assoc,total_append,total_cons,total_cons,total_nil,h,qty,qty,if_neg a,if_neg b] at c
  rw [T.deposit p d n]
  omega
theorem lengths (B:Tangent.Context cs) (t:T.level=2) : T.B6.length=8 ∧ T.C6.length=3:=by
  have h:=T.counts
  have k:=T.partition.length_eq
  rw [List.length_append,List.length_append,B.len] at k
  rw [B6,C6,List.length_map,List.length_map];omega
end Triple
end K3.Fair
