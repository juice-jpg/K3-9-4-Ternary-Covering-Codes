import RidgeStar
import RiverPrices
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Ridge
set_option maxHeartbeats 22000000
open K3.Double K3.Fair.Pivot K3.Fair.Fan K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten
variable {T:Slice cs}
theorem hits (hx:x<3^p)(hy:y<3^p):
    dist p x y+total (List.range p) (fun i=>Fan.tag (byPlace x i=byPlace y i))=p:=by
  induction p generalizing x y with
  |zero=>rfl
  |succ p ih=>
    have u:=ih (Nat.mod_lt x (Nat.pow_pos (by decide:0<3))) (Nat.mod_lt y (Nat.pow_pos (by decide:0<3)))
    rw [total_eq _ _ (fun i=>Fan.tag (byPlace x i=byPlace y i)) (by
       intro i b;have d:=List.mem_range.mp b
       dsimp only;rw [One.lowPlace _ d,One.lowPlace _ d])] at u
    have tx:byPlace x p=x/3^p:=Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide:0<3))).mpr (by rw [Nat.pow_succ,Nat.mul_comm] at hx;exact hx))
    have ty:byPlace y p=y/3^p:=Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide:0<3))).mpr (by rw [Nat.pow_succ,Nat.mul_comm] at hy;exact hy))
    rw [dist,List.range_succ,total_append,total_cons,tx,ty]
    by_cases q:x/3^p=y/3^p
    · rw [if_pos q,goodTag q,total_nil];omega
    rw [if_neg q,badTag q,total_nil];omega
def slot (T:Slice cs)(i:Nat):=T.toCol ⟨i%9,Nat.mod_lt _ (by decide)⟩
theorem slotInfo (T:Slice cs)(h:p<6):T.out (slot T p) ∧ ∀x,byPlace (T.rest x) p=digit x (slot T p):=by
  let v:Col:=⟨p,by omega⟩
  have e:slot T p=T.toCol v:=by unfold slot;congr;omega
  rw [e]
  have s:=moved_second T.ij
  have m:=moved_more _ T.ki T.kj T.ij
  have inj {u t:Col} (h:T.toCol u=T.toCol t) : u=t :=
    exch_inj _ _ (exch_inj _ _ (exch_inj _ _ h))
  have Q:T.toCol 8=T.i:=by
    rw [Slice.toCol,fixed (by decide: (8:Col)≠6) m.1.symm,fixed (by decide: (8:Col)≠7) s.symm,exch_first]
  have R:T.toCol 7=T.j:=by
    rw [Slice.toCol,fixed (by decide: (7:Col)≠6) m.2.symm,exch_first,second,exchTwice]
  have S:T.toCol 6=T.k:=by
    rw [Slice.toCol,exch_first,more,exchTwice,exchTwice]
  have g:v≠8 ∧ v≠7 ∧ v≠6:=by simp [v,Fin.ext_iff];omega
  refine ⟨⟨fun h=>g.1 (inj (h.trans Q.symm)),fun h=>g.2.1 (inj (h.trans R.symm)),fun h=>g.2.2 (inj (h.trans S.symm))⟩,?_⟩
  intro x
  rw [Slice.rest,tail6,One.lowPlace _ h]
  change digit (turn T.i T.j T.k x) v=_
  simp only [turn,digit_rename,Slice.toCol]
theorem slotNodup (T:Slice cs): ((List.range 6).map (slot T)).Nodup:=by
  unfold List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j a b neq t
  have g:=List.mem_range.mp a;have h:=List.mem_range.mp b
  have inj {u t:Col} (h:T.toCol u=T.toCol t) : u=t :=
    exch_inj _ _ (exch_inj _ _ (exch_inj _ _ h))
  have k:=congrArg Fin.val (inj t)
  dsimp at k;omega

theorem tallyBy (T:Slice cs)(f:Col→Nat):
    total (List.range 6) (fun i=>f (slot T i))≤total cols f:=by
  have aux (l:List Nat) (r:List Col) (n:(l.map (slot T)).Nodup) (s:l.map (slot T)⊆r):
      total l (fun i=>f (slot T i))≤total r f:=by
    induction l generalizing r with
    |nil=>rw [total_nil];omega
    |cons x l ih=>
      rw [List.map_cons] at n s
      obtain ⟨d,e⟩:=List.nodup_cons.mp n
      obtain ⟨g,h⟩:=List.cons_subset.mp s
      have p:=ih (r.erase (slot T x)) e (by
        intro i m
        exact (List.mem_erase_of_ne (by intro t;subst i;exact d m)).mpr (h m))
      rw [total_cons,total_perm (List.perm_cons_erase g) f,total_cons]
      exact Nat.add_le_add_left p _
  exact aux _ _ (slotNodup T) (fun i _=>(present i).1)
noncomputable def cnt (T:Slice cs)(x y:Nat):=
 total (List.range 6) (fun i=>Fan.tag (digit x (slot T i)=digit y (slot T i)))
theorem allHits (T:Slice cs)(x y:Nat):dist 6 (T.rest x) (T.rest y)+cnt T x y=6:=by
  have h:=hits (restGood T x) (restGood T y)
  rw [cnt,total_eq _ _ (fun i=>Fan.tag (byPlace (T.rest x) i=byPlace (T.rest y) i)) (by
    intro i m;have t:=(slotInfo T (List.mem_range.mp m)).2
    dsimp only;rw [t,t])]
  exact h
theorem rawCap (T:Slice cs)(P:Col→Prop)
    (u:∀L,T.out L→digit x L=digit y L→P L):cnt T x y≤many P:=by
  apply Nat.le_trans _ (tallyBy T (fun l=>Fan.tag (P l)))
  apply total_le;intro i h
  have t:=(slotInfo T (List.mem_range.mp h)).1
  by_cases q:digit x (slot T i)=digit y (slot T i)
  · rw [goodTag q,goodTag (u _ t q)];decide
  rw [badTag q];omega
theorem balance (T:Slice cs)
    (p:∀L,T.out L→digit x L≠digit y L)
    (q:∀L,T.out L→digit x L≠digit z L)
    (r:∀L,T.out L→digit x L=digit w L→digit y L≠digit z L):
    6+dist 6 (T.rest y) (T.rest w)≤
    dist 6 (T.rest x) (T.rest w)+dist 6 (T.rest z) (T.rest w)+dist 6 (T.rest y) (T.rest z):=by
  have u:cnt T x w+cnt T z w+cnt T y z≤6+cnt T y w:=by
    have len:total (List.range 6) (fun _=>1)=6:=by rw [total_const,List.length_range]
    unfold cnt
    conv => rhs;lhs;rw [←len]
    rw [←total_add,←total_add,←total_add]
    apply total_le;intro i h
    have v:=(slotInfo T (List.mem_range.mp h)).1
    have l:=p _ v;have m:=q _ v;have n:=r _ v
    unfold Fan.tag
    split <;> split <;> split <;>split <;> omega
  have t1:=allHits T x w;have t2:=allHits T z w;have t3:=allHits T y z;have t4:=allHits T y w
  omega
open K3.OldSheet K3.OldPacket
theorem debit (D:Layer cs I a x y z)(j:J≠I)(d:Nat)(h:d<3):
    6≤on x J d+(on x J d+(on y J d+(on z J d+group cs J d))):=by
  have e:=D.B.piece J d
  by_cases r:digit x J=d
  · have q:=D.A _ j;have u:=q.size;have c:=q.count
    rw [r] at u c
    have v:on x J d=1:=by simp [on,r]
    omega
  have p:=D.score _ j _ h r;omega
theorem addTax (T:Slice cs)(D:Layer cs T.i a x y z):
    Tariff.Minimum 6 6 (T.rest x::T.rest x::T.rest y::T.rest z::(T.A6++T.B6++T.C6)):=by
  intro p hp d hd
  obtain ⟨l,r,j⟩:=T.coordinate hp
  have g:=debit D r.1 d hd
  have b:=Seven.includeAll T l d
  simp only [Slice.A6,Slice.B6,Slice.C6,Slice.alone,Slice.doubles,Slice.miss,total_cons,
    total_append,Slice.piece T.digits T.rest p d l j,j]
  simp only [qty,j]
  rw [b] at g
  exact g
theorem riverLift (T:Slice cs) {v:Quad} (D:Layer cs T.i a v.a v.b v.c)
    (m:River.valid (v.app T.rest)=true)
    (L:T.doubles.length=(H true v).length) (A:T.alone.length=(tail true v).length+5)
    (U:T.miss.length=5) (p:(H true v).Nodup) (r:H true v⊆T.doubles)
    (q:(tail true v).Nodup) (s:tail true v⊆T.alone) :False:=by
  obtain ⟨X,g⟩:=prepend p r
  have l:=g.length_eq
  rw [L,List.length_append] at l
  have eq:X=[]:=List.length_eq_zero_iff.mp (by omega)
  rw [eq,List.append_nil] at g
  obtain ⟨Y,b⟩:=prepend q s
  have yl:=b.length_eq
  rw [A,List.length_append] at yl
  have aa:T.A6.Perm (H true (v.app T.rest)):=g.map T.rest
  have bb:T.B6.Perm (tail true (v.app T.rest)++Y.map T.rest):=by
    have v':=b.map T.rest;rw [List.map_append] at v';exact v'
  have F:=D.B.F
  have fit:=middle ((T.proj F.shape.1 F.cover).reorder aa) bb
  have pay:=Tariff.sameOrder (addTax T D) (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _
    ((aa.append bb).append_right T.C6)))))
  have u:River.Risk (v.app T.rest):=⟨allApart _ (fun _ o=>D.notXY o.1),allApart _ (fun _ o=>D.notXZ o.1),
    m,Y.map T.rest,T.C6,(by rw [List.length_map];omega),by rw [Slice.C6,List.length_map,U],
    fit,pay,restGood _ _,restGood _ _,restGood _ _,restGood _ _⟩
  exact River.forbidden u
#print axioms riverLift
end K3.Fair.Ridge
