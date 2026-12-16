import PivotStart
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Pivot
set_option maxHeartbeats 26000000
open K3.Double
variable {a b c d p q r t x y z:Nat} {cs :List Nat} {S:Nat→Nat} {i j k l:Col}
structure Facts (cs:List Nat):Prop where
  shape:Shape14 cs
  cover:Covers 9 4 cs
theorem Facts.low (F:Facts cs) (i:Col)(a:Nat)(ha:a<3):3≤group cs i a:=
  (K3.Bridge.fullCross cs F.shape F.cover).1 i a ha
theorem Facts.meet (F:Facts cs) (ij:i≠j) (ha:a<3) (hb:b<3)
    (ga:group cs i a=3) (gb:group cs j b=3) : 1≤overlap cs i j a b:=by
  by_cases e:overlap cs i j a b=0
  · have y:=(K3.Bridge.fullCross cs F.shape F.cover).2.1 i j a b ij ha hb e
    omega
  omega
namespace Duo
variable (P:Duo cs S x)
include P
theorem debt (F:Facts cs) (u:P.Away k) (hd:d<3) (off:digit x k≠d):
    3≤occ cs S k d ∨ 8≤group cs k d+occ cs S k d:=by
  have cap:NoTriple cs P.i P.j k (digit x P.i) (digit x P.j) d:=by
    intro z m
    by_cases a:digit z P.i=digit x P.i
    · by_cases b:digit z P.j=digit x P.j
      · have e:=P.unique m a b
        rw [e];exact .inr (.inr off)
      · exact .inr (.inl b)
    · exact .inl a
  have t:=(K3.Bridge.fullCross cs F.shape F.cover).2.2 P.i P.j k _ _ d P.ij u.1 u.2 (val _ _) (val _ _) hd cap
  have b:=Rim.stronger cs F.shape F.cover P.i P.j k _ _ d P.ij u.1 u.2 (val _ _) (val _ _) hd cap
  have h:=P.addOverlap k d off
  have g:=P.dot
  have q:=P.A
  have r:=P.B
  dsimp only [twice] at t b
  omega
theorem near (F:Facts cs) (u:P.Away k) :
    group cs k (digit x k)≤4 ∧ occ cs S k (digit x k)≤2 ∧
    ∃ d<3,digit x k≠d ∧ occ cs S k d=3 ∧ group cs k d≤4 ∧
      (group cs k d=3 ∨ (group cs k (digit x k)=3 ∧ occ cs S k (digit x k)=1)):=by
  obtain ⟨v,w,p⟩:=Tangent.wheel (val x k)
  have a:=P.debt F u p.second p.ab
  have b:=P.debt F u p.third p.ac
  have l:=F.low k _ p.first
  have m:=F.low k _ p.second
  have h:=F.low k _ p.third
  have e:=P.occurs_le v k
  have f:=P.occurs_le w k
  have g:=P.occurs_pivot k
  have z:=firstSum (cs:=cs) p k
  have q:=secondSum (cs:=cs) (S:=S) p k
  rw [F.shape.2.2] at z
  rw [P.size] at q
  refine ⟨by omega,by omega,?_⟩
  by_cases d:3≤occ cs S k v
  · exact ⟨v,p.second,p.ab,by omega⟩
  exact ⟨w,p.third,p.ac,by omega⟩
end Duo
namespace Duo
variable (P:Duo cs S x)
include P
theorem common (F:Facts cs) (Q:Duo cs S y) (u:P.Away k) (v:Q.Away k):digit x k=digit y k:=by
  by_cases e:digit x k=digit y k
  · exact e
  have p:=Q.near F v
  have r:=P.debt F u (val y k) e
  omega
theorem oneMore (Q:Duo cs S y) (m:x≠y) (e:digit x k=digit y k):
    2≤occ cs S k (digit x k):=by
  have g:=total_le cs (fun z=>mark x z+mark y z) (fun z=>S z*on z k (digit x k)) (by
    intro z _
    by_cases a:z=x
    · subst z;simp [mark,m,peak (P:=P),on]
    by_cases b:z=y
    · subst z;simp [mark,a,on,peak (P:=Q),e]
    simp [mark,a,b])
  rw [total_add,P.one,Q.one] at g
  exact g
theorem support (t:group cs k d=3) (h:occ cs S k d=3) (m:y∈cs) (v:digit y k=d): S y=1:=by
  have le:∀z∈cs,S z*on z k d≤on z k d:=by
    intro z l;have p:=P.cap z l
    unfold on;split<;>omega
  have r:=flat (f:=fun z=>S z*on z k d) (g:=fun z=>on z k d) le (h.trans t.symm) y m
  simpa [on,v] using r
theorem glue {T:Nat→Nat} (Q:Duo cs T y) (h:∀z∈cs,T z≤S z):Nonempty (Duo cs S y):=by
  have e:=flat h (Q.size.trans P.size.symm)
  exact ⟨⟨Q.i,Q.j,Q.ij,Q.mx,Q.A,Q.B,Q.one,P.cap,by intro z m;rw [Q.line z m,e z m]⟩⟩
end Duo
namespace Duo
variable (P:Duo cs S x)
include P
theorem join (ik:i≠k) (a0:group cs i a=3) (b0:group cs k d=3)
    (left:∀z∈cs,digit z i=a→S z=1) (right:∀z∈cs,digit z k=d→S z=1) (meet:overlap cs i k a d=1):
    ∃ y,digit y k=d ∧ Nonempty (Duo cs S y):=by
  obtain ⟨y,m,r,v⟩:=witness meet
  have g:group cs i (digit y i)=3:=by rw [r];exact a0
  have h:group cs k (digit y k)=3:=by rw [v];exact b0
  have e:overlap cs i k (digit y i) (digit y k)=1:=by rw [r,v];exact meet
  let Q:=pair ik m g h e
  refine ⟨y,v,P.glue Q ?_⟩
  intro z mz
  unfold merge on
  rw [r,v]
  by_cases t:digit z i=a
  · have w:=left z mz t;omega
  by_cases u:digit z k=d
  · have w:=right z mz u;omega
  simp [t,u]
theorem fork (F:Facts cs) (u:P.Away k) (hd:d<3) (e:digit x k≠d)
    (h:occ cs S k d=3) (t:group cs k d=3):
    ∃ y,digit y k=d ∧ Nonempty (Duo cs S y):=by
  have a:=F.meet u.1.symm (val x P.i) hd P.A t
  have b:=F.meet u.2.symm (val x P.j) hd P.B t
  have g:=P.addOverlap k d e
  by_cases q:overlap cs P.i k (digit x P.i) d=1
  · exact P.join u.1.symm P.A t (fun _ m r=>P.belongs m (.inl r)) (fun _=>P.support t h) q
  exact P.join u.2.symm P.B t (fun _ m r=>P.belongs m (.inr r)) (fun _=>P.support t h) (by omega)
theorem impossible3 (F:Facts cs) (Q:Duo cs S y) (R:Duo cs S z)
    (a:x≠y)(b:x≠z)(c:y≠z):False:=by
  obtain ⟨j,m⟩:=outside [P.i,P.j,Q.i,Q.j,R.i,R.j] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  have u:P.Away j:=⟨m.1,m.2.1⟩
  have v:Q.Away j:=⟨m.2.2.1,m.2.2.2.1⟩
  have w:R.Away j:=m.2.2.2.2
  have d:=P.common F Q u v
  have e:=P.common F R u w
  have top:occ cs S j (digit x j)≤2:=(P.near F u).2.1
  have g:=total_le cs (fun r=>mark x r+mark y r+mark z r) (fun r=>S r*on r j (digit x j)) (by
    intro r _
    by_cases q:r=x
    · subst r;simp [mark,a,b,peak (P:=P),on]
    by_cases p:r=y
    · subst r;simp [mark,q,c,peak (P:=Q),on,d]
    by_cases t:r=z
    · subst r;simp [mark,q,p,peak (P:=R),on,e]
    simp [mark,q,p,t])
  rw [total_add,total_add,P.one,Q.one,R.one] at g
  exact (by decide:¬3≤2) (Nat.le_trans g top)
theorem uniquePivot (F:Facts cs) (Q:Duo cs S y) : x=y:=by
  by_cases a:x=y
  · exact a
  obtain ⟨k,m⟩:=outside [P.i,P.j,Q.i,Q.j] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  have u:P.Away k:=⟨m.1,m.2.1⟩
  have v:Q.Away k:=m.2.2
  have d:=P.common F Q u v
  have b:=P.oneMore Q a d
  obtain ⟨_,_,t,ht,w,r,_,g⟩:=P.near F u
  obtain ⟨z,bz,⟨R⟩⟩:=P.fork F u ht w r (by omega)
  exact False.elim (P.impossible3 F Q R a (fun s=>w ((congrArg (fun i=>digit i k) s).trans bz))
    (fun s=>w (d.trans ((congrArg (fun i=>digit i k) s).trans bz))))
end Duo
namespace Duo
variable (P:Duo cs S x)
include P
theorem exactSide (F:Facts cs) (u:P.Away k):
    group cs k (digit x k)=3 ∧ occ cs S k (digit x k)=1:=by
  obtain ⟨_,_,d,hd,w,r,_,v⟩:=P.near F u
  rcases v with g|g
  · obtain ⟨y,e,⟨Q⟩⟩:=P.fork F u hd w r g
    have xy:=P.uniquePivot F Q
    exact False.elim (w ((congrArg (fun i=>digit i k) xy).trans e))
  exact g
theorem narrow (F:Facts cs) (u:P.Away k) (m:y∈cs) (v:S y=1)
    (h:digit y k=digit x k):y=x:=by
  have le:∀z∈cs,mark x z≤S z*on z k (digit x k):=by
    intro z _
    by_cases g:z=x
    · subst z;simp [mark,on,peak (P:=P)]
    · simp [mark,g]
  have e:=flat (f:=mark x) (g:=fun z=>S z*on z k (digit x k)) le
      (P.one.trans (P.exactSide F u).2.symm) y m
  by_cases r:y=x
  · exact r
  simp [mark,on,r,v,h] at e
theorem column (F:Facts cs) (k:Col) :group cs k (digit x k)=3:=by
  by_cases i:k=P.i
  · rw [i];exact P.A
  by_cases j:k=P.j
  · rw [j];exact P.B
  exact (P.exactSide F ⟨i,j⟩).1
theorem star (F:Facts cs) (ki:k≠P.i) :overlap cs P.i k (digit x P.i) (digit x k)=1:=by
  by_cases e:k=P.j
  · rw [e];exact P.dot
  have z:=P.exactSide F ⟨ki,e⟩
  have b:=F.meet ki.symm (val _ _) (val _ _) P.A z.1
  have h:overlap cs P.i k (digit x P.i) (digit x k)≤occ cs S k (digit x k):=by
    unfold overlap occ
    apply total_le;intro y m
    by_cases t:digit y P.i=digit x P.i
    · simp [on,t,P.belongs m (.inl t)]
    · simp [on,t]
  omega
theorem isolated (F:Facts cs) (ij:i≠j) (m:y∈cs)
    (u:digit y i=digit x i)(v:digit y j=digit x j):y=x:=by
  by_cases p:i=P.i
  · subst i;exact ((pinpoint (P.star F ij.symm) P.mx).2 y m |> fun e=>by
      by_cases z:y=x
      · exact z
      simp [on,u,v,mark,z] at e)
  by_cases q:j=P.i
  · subst j;have e:=(pinpoint (P.star F p) P.mx).2 y m
    by_cases z:y=x
    · exact z
    simp [on,u,v,mark,z] at e
  let Q:=pair (Ne.symm p) P.mx P.A (P.column F i) (P.star F p)
  have away:Q.Away j:=⟨q,ij.symm⟩
  exact Q.narrow F away m (Q.belongs m (.inr u)) v
theorem lines (F:Facts cs) (m:y∈cs):
    total cols (fun i=>on y i (digit x i))≤1+8*mark x y:=by
  by_cases e:y=x
  · subst y;simp only [on,if_pos rfl,total_const,mark];decide
  rw [mark,if_neg e,Nat.mul_zero,Nat.add_zero]
  by_cases h:∃i:Col,digit y i=digit x i
  · obtain ⟨i,v⟩:=h
    apply Nat.le_trans _ (Nat.le_of_eq (present i).2)
    apply total_le;intro j _
    by_cases k:i=j
    · subst j;simp [on,v]
    have z:digit y j≠digit x j:=fun r=>e (P.isolated F k m v r)
    simp [on,z]
  have r:∀i:Col,digit y i≠digit x i:=fun i v=>h ⟨i,v⟩
  simp [on,r,total_const]
theorem cannot (F:Facts cs):False:=by
  have b:=total_le cs (fun y=>total cols (fun i=>on y i (digit x i))) (fun y=>1+8*mark x y)
    (fun _ m=>P.lines F m)
  rw [total_add,total_const,total_lmul,P.one,F.shape.2.2,
      total_swap cs cols (fun y i=>on y i (digit x i)),
      total_eq cols (fun i=>total cs (fun z=>on z i (digit x i))) (fun _=>3) (fun i _=>P.column F i),total_const] at b
  exact (by decide:¬cols.length*3≤14*1+8*1) b
end Duo
theorem noSingle (sh:Shape14 cs) (cov:Covers 9 4 cs) (ij:i≠j)
    (ga:group cs i a=3) (gb:group cs j b=3) : overlap cs i j a b≠1:=by
  intro o
  obtain ⟨x,m,rfl,rfl⟩:=witness o
  exact (pair ij m ga gb o).cannot ⟨sh,cov⟩
#print axioms noSingle
#check noSingle
end K3.Fair.Pivot
