import DemandCases
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Tariff
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump redact preserves)
open K3.OldCut (Can)
theorem promote (B:Can H M U) (w:Quota H M) (hm:M.length≤m) (eq:M.length+U.length=m+u) :
    ∃ M' U', M'.length=m ∧ U'.length=u ∧ Quota H M' ∧ Can H M' U' := by
  let j:=m-M.length
  have le:j≤U.length:=by unfold j;omega
  refine ⟨M++U.take j,U.drop j,?_,?_,?_,B.high,?_,?_,?_⟩
  · rw [List.length_append,List.length_take,Nat.min_eq_left le];dsimp [j];omega
  · rw [List.length_drop];dsimp [j];omega
  · intro i e a d
    have h:=w i e a d
    simp only [total_append] at h ⊢
    omega
  · exact One.append B.mid (fun _ h=>B.low _ (List.mem_of_mem_take h))
  · exact fun _ h=>B.low _ (List.mem_of_mem_drop h)
  intro t ht
  rcases B.cover t ht with e|⟨y,r,d⟩|⟨y,r,d⟩
  · exact .inl e
  · exact .inr (.inl ⟨y,List.mem_append.mpr (.inl r),d⟩)
  rw [←List.take_append_drop j U] at r
  rcases List.mem_append.mp r with z|z
  · exact .inr (.inl ⟨y,List.mem_append.mpr (.inr z),by omega⟩)
  · exact .inr (.inr ⟨y,z,d⟩)
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
structure Slice (cs:List Nat) where
  i:Col
  j:Col
  k:Col
  a:Nat
  b:Nat
  c:Nat
  ij:i≠j
  ki:k≠i
  kj:k≠j
  A:a<3
  B:b<3
  C:c<3
  cap:NoTriple cs i j k a b c
namespace Slice
variable {T:Slice cs} {i:Nat}
def digits (T:Slice cs):=CrossBridge.tally T.i T.j T.k T.a T.b T.c
def level (T:Slice cs):=twice cs T.i T.j T.k T.a T.b T.c
def out (T:Slice cs) (l:Col):= l≠T.i ∧ l≠T.j ∧ l≠T.k
def hit (T:Slice cs) (l:Col) (d:Nat) :=
  total cs (fun x=>T.digits x * on x l d)
def doubles (T:Slice cs) := cs.filter (fun x=>T.digits x==2)
def alone (T:Slice cs) := cs.filter (fun x=>T.digits x==1)
def miss (T:Slice cs) := cs.filter (fun x=>T.digits x==0)
theorem count (T:Slice cs) (k:Nat) :
    (cs.filter (fun x=>T.digits x==k)).length=CrossBridge.number cs T.digits k := by
  generalize T.digits=f
  clear T
  induction cs with
  | nil=>rfl
  | cons x xs ih=>by_cases u:f x=k <;> simp [List.filter_cons,CrossBridge.number,total_cons,u,ih,Nat.add_comm] at *
def toCol (T:Slice cs) (l:Col) := exch 8 T.i (exch 7 (second T.i T.j) (exch 6 (more T.i T.j T.k) l))
def rest (T:Slice cs) := tail6 T.i T.j T.k
def A6 (T:Slice cs):= T.doubles.map T.rest
def B6 (T:Slice cs):= T.alone.map T.rest
def C6 (T:Slice cs):= T.miss.map T.rest
theorem coordinate (T:Slice cs) (hi:i<6) :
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
theorem proj (g:Good 9 cs) (cov:Covers 9 4 cs) (T:Slice cs) : OldCut.Can T.A6 T.B6 T.C6 :=by
  let xs:=take3 cs T.i T.j T.k T.a T.b T.c
  have caps : Caps 2 4 xs := by
    intro t h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    have e:=CrossBridge.no3 T.cap x m
    dsimp only;omega
  have t:=Tangent.fromMixed proper3 caps (project3 g cov T.ij T.ki T.kj T.A T.B T.C)
  have e (j:Nat) : lane (2+j) xs = (cs.filter (fun x=>T.digits x==j)).map T.rest:=by
    simp only [lane,xs,take3,List.filter_map,List.map_map,Function.comp_def,digits,rest]
    congr 1
    apply List.filter_congr;intro x _;apply Bool.eq_iff_iff.mpr;simp
  rw [show lane 4 xs=T.A6 from e 2,show lane 3 xs=T.B6 from e 1,show lane 2 xs=T.C6 from e 0] at t
  exact t
theorem partition (T:Slice cs) : (T.doubles++T.alone++T.miss).Perm cs :=by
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

theorem piece (g r:Nat→Nat) (v a:Nat) (l:Col) (h:∀x,byPlace (r x) v=digit x l) (k:Nat) :
      total ((cs.filter (fun x=>g x==k)).map r) (qty v a) =
      subgroup cs g k l a := by
    induction cs with
    | nil=>rfl
    | cons x xs ih=>
      by_cases b:g x=k <;> simp [List.filter_cons,subgroup,total_cons,b,ih,qty,on,h] at *
theorem quota (T:Slice cs) (D:Demand cs T.digits T.i T.j T.k):Quota T.A6 T.B6:=by
  intro v hv a ha
  obtain ⟨l,⟨li,lj,lk⟩,h⟩:=T.coordinate hv
  have e:=D l a li lj lk ha
  simp only [A6,B6,alone,doubles,List.length_map,count, total_append,piece T.digits T.rest v a l h]
  dsimp only at e
  omega
end Slice
theorem six : CrossBridge.SixCheck:=by
  intro cs sh cov i j k a b c ij ki kj ha hb hc cap
  let T : Slice cs := ⟨i,j,k,a,b,c,ij,ki,kj,ha,hb,hc,cap⟩
  change Demand cs T.digits T.i T.j T.k →
    (CrossBridge.number cs T.digits 2=2 → 9≤CrossBridge.number cs T.digits 1) ∧
    (CrossBridge.number cs T.digits 2=3 → 5≤CrossBridge.number cs T.digits 1)
  intro d
  have q:=T.quota d
  have fit:=T.proj sh.1 cov
  have v : T.A6.length=CrossBridge.number cs T.digits 2:=by
    rw [Slice.A6,List.length_map,Slice.doubles,T.count]
  have w : T.B6.length=CrossBridge.number cs T.digits 1:=by
    rw [Slice.B6,List.length_map,Slice.alone,T.count]
  have total:T.A6.length+T.B6.length+T.C6.length=14:=by
    rw [Slice.A6,Slice.B6,Slice.C6,List.length_map,List.length_map,List.length_map,
      ←List.length_append,←List.length_append,T.partition.length_eq,sh.2.2]
  constructor
  · intro r
    by_cases t:T.B6.length≤8
    · obtain ⟨M,U,m,u,z,g⟩:=promote (u:=4) fit q t (by omega)
      exact False.elim (noTwo g z (by omega) m u)
    omega
  intro r
  by_cases t:T.B6.length≤4
  · obtain ⟨M,U,m,u,z,g⟩:=promote (u:=7) fit q t (by omega)
    exact False.elim (noThree g z (by omega) m u)
  omega
theorem core13 (four:CrossBridge.FourCheck) : K3.R13:=CrossBridge.r13 four six
#print axioms six
#print axioms core13
#check six
#check core13
end K3.Fair.Tariff
