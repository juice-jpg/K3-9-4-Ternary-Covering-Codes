import SpirePrices
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Spire
set_option maxHeartbeats 18000000
open K3.OldPacket K3.OldSheet
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds M U C D : List Nat} {f:Nat→Nat}
variable {v:Quad} {e:Bool}
open K3.OldTwelve K3.Ordered K3.Nine K3.Ten K3.CrossBridge
open Tariff (Slice)
variable {T:Slice cs} {w:Nat} {L:Col}
structure Stand (cs:List Nat) (x y z:Nat) (L:Col):Prop where
  xy:digit x L ≠ digit y L
  xz:digit x L ≠ digit z L
  yz:digit y L ≠ digit z L
  gx:group cs L (digit x L)=4
  gy:group cs L (digit y L)=5
  gz:group cs L (digit z L)=5
theorem Stand.flip (b:Stand cs x y z L):Stand cs x z y L:=⟨b.xz,b.xy,Ne.symm b.yz,b.gx,b.gz,b.gy⟩
theorem Stand.empt (b:Stand cs x y z L)(ha:a<3):5≤on x L a+group cs L a:=by
  have r:=b.xy;have s:=b.xz;have t:=b.yz
  have dx:=Pivot.val x L;have dy:=Pivot.val y L;have dz:=Pivot.val z L
  by_cases u:digit x L=a
  · rw [←u,b.gx,on,if_pos rfl];decide
  by_cases v:digit y L=a
  · rw [←v,b.gy];omega
  have e:digit z L=a:=by omega
  rw [←e,b.gz];omega
theorem far (hx:x<3^n)(hy:y<3^n):dist n x y=n ↔ (∀i<n,byPlace x i≠byPlace y i):=by
  induction n generalizing x y with
  |zero=>simp [dist]
  |succ n ih=>
    have g:=ih (Nat.mod_lt x (by exact Nat.pow_pos (by decide :0<3))) (Nat.mod_lt y (Nat.pow_pos (by decide:0<3)))
    have h:=top n (x%3^n) (y%3^n)
    have tx:byPlace x n=x/3^n:=Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide:0<3))).mpr (by rw [Nat.pow_succ,Nat.mul_comm] at hx;exact hx))
    have ty:byPlace y n=y/3^n:=Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide:0<3))).mpr (by rw [Nat.pow_succ,Nat.mul_comm] at hy;exact hy))
    rw [dist]
    constructor
    · intro r i j
      by_cases e:i=n
      · rw [e,tx,ty];split at r<;>omega
      have l:i<n:=by omega
      have t:=g.mp (by split at r<;>omega) i l
      rwa [One.lowPlace _ l,One.lowPlace _ l] at t
    intro m
    have v:=m n (by omega)
    rw [tx,ty] at v
    rw [if_neg v,g.mpr (by
       intro i j;rw [One.lowPlace _ j,One.lowPlace _ j];exact m _ (by omega))]
theorem reverseLoc (T:Slice cs)(h:T.out L):∃i<6,∀x,byPlace (T.rest x) i=digit x L:=by
  let v:=exch 6 (more T.i T.j T.k) (exch 7 (second T.i T.j) (exch 8 T.i L))
  have a:T.toCol v=L:=by simp only [Slice.toCol,v,exchTwice]
  have s:=moved_second T.ij
  have m:=moved_more _ T.ki T.kj T.ij
  have Q:T.toCol 8=T.i:=by
    rw [Slice.toCol,fixed (by decide: (8:Col)≠6) m.1.symm,fixed (by decide: (8:Col)≠7) s.symm,exch_first]
  have R:T.toCol 7=T.j:=by
    rw [Slice.toCol,fixed (by decide: (7:Col)≠6) m.2.symm,exch_first,second,exchTwice]
  have S:T.toCol 6=T.k:=by
    rw [Slice.toCol,exch_first,more,exchTwice,exchTwice]
  have l:v≠8 ∧ v≠7 ∧ v≠6:=⟨fun e=>h.1 (a.symm.trans ((congrArg T.toCol e).trans Q)),
    fun e=>h.2.1 (a.symm.trans ((congrArg T.toCol e).trans R)),
    fun e=>h.2.2 (a.symm.trans ((congrArg T.toCol e).trans S))⟩
  have g:v.val<6:=by simp only [Ne,Fin.ext_iff] at l;omega
  refine ⟨v.val,g,?_⟩
  intro x
  rw [Slice.rest,tail6,One.lowPlace _ g,←a]
  change digit (turn T.i T.j T.k x) v=_
  simp only [turn,digit_rename,Slice.toCol]
theorem restGood (T:Slice cs)(x:Nat):T.rest x<3^6:=by
  rw [Slice.rest,tail6]
  apply Nat.mod_lt;decide
theorem allApart (T:Slice cs) (u:∀L,T.out L→digit x L≠digit y L):
    dist 6 (T.rest x) (T.rest y)=6:=by
  apply (far (restGood _ _) (restGood _ _)).mpr
  intro i hi
  obtain ⟨l,p,t⟩:=T.coordinate hi
  rw [t,t];exact u l p
theorem haveSame (T:Slice cs) (u:∃L,T.out L ∧ digit x L=digit y L):
    dist 6 (T.rest x) (T.rest y)<6:=by
  obtain ⟨l,p,r⟩:=u
  obtain ⟨i,g,t⟩:=reverseLoc T p
  have h:=top 6 (T.rest x) (T.rest y)
  have ne:dist 6 (T.rest x) (T.rest y)≠6:=by
    intro b
    have q:=(far (restGood _ _) (restGood _ _)).mp b i g
    rw [t,t] at q;exact q r
  omega
theorem tax (T:Slice cs) (u:∀L,T.out L→Stand cs x y z L):
    Tariff.Minimum 5 6 (T.rest x::(T.A6++T.B6++T.C6)):=by
  intro p hp d hd
  obtain ⟨l,r,j⟩:=T.coordinate hp
  have g:=(u l r).empt hd
  have b:=Seven.includeAll T l d
  simp only [Slice.A6,Slice.B6,Slice.C6,Slice.alone,Slice.doubles,Slice.miss,total_cons,
    total_append,Slice.piece T.digits T.rest p d l j,j]
  rw [qty,j]
  rw [b] at g
  exact g
theorem middle {F G:List Nat} (B:OldCut.Can C F U) (t:F.Perm G):OldCut.Can C G U:=by
  refine ⟨B.high,(fun a m=>B.mid _ (t.mem_iff.mpr m)),B.low,?_⟩
  intro x hx
  rcases B.cover x hx with q|⟨y,m,g⟩|q
  · exact .inl q
  · exact .inr (.inl ⟨y,t.mem_iff.mp m,g⟩)
  · exact .inr (.inr q)
theorem prepend (s:C.Nodup)(a:C⊆D):∃Z,D.Perm (C++Z):=by
  induction C generalizing D with
  |nil=>exact ⟨D,List.Perm.refl _⟩
  |cons x C ih=>
    obtain ⟨m,h⟩:=List.nodup_cons.mp s
    obtain ⟨n,t⟩:=List.cons_subset.mp a
    obtain ⟨Z,f⟩:=ih (D:=D.erase x) h (by
      intro y u
      exact (List.mem_erase_of_ne (by intro e;subst y;exact m u)).mpr (t u))
    exact ⟨Z,(List.perm_cons_erase n).trans (List.Perm.cons x f)⟩
theorem lengths (T:Slice cs)(h:Shape14 cs):
    T.doubles.length=twice cs T.i T.j T.k T.a T.b T.c ∧
    T.alone.length+2*T.doubles.length=group cs T.i T.a+group cs T.j T.b+group cs T.k T.c ∧
    T.doubles.length+T.alone.length+T.miss.length=14:=by
  have b:=T.partition.length_eq
  rw [List.length_append,List.length_append,h.2.2] at b
  rw [Slice.doubles,Slice.alone,T.count,T.count,Slice.digits] at b ⊢
  have u:=CrossBridge.classify T.cap
  dsimp only at u
  exact ⟨by omega,by omega,b⟩
theorem lift (F:Pivot.Facts cs) (T:Slice cs) (h:∀L,T.out L→Stand cs v.a v.b v.c L)
    (m:e=true→∃L,T.out L ∧ digit v.b L=digit v.d L)
    (L:T.doubles.length=(H e v).length) (A:T.alone.length=(tail e v).length+mid e)
    (U:T.miss.length=lo e) (p:(H e v).Nodup) (r:H e v⊆T.doubles)
    (q:(tail e v).Nodup) (s:tail e v⊆T.alone) :False:=by
  obtain ⟨X,a⟩:=prepend p r
  have l:=a.length_eq
  rw [L,List.length_append] at l
  have eq:X=[]:=List.length_eq_zero_iff.mp (by omega)
  rw [eq,List.append_nil] at a
  obtain ⟨Y,b⟩:=prepend q s
  have yl:=b.length_eq
  rw [A,List.length_append] at yl
  have aa:T.A6.Perm (H e (v.app T.rest)):=by
    have v':=(a.map T.rest)
    cases e <;>exact v'
  have bb:T.B6.Perm (tail e (v.app T.rest)++Y.map T.rest):=by
    have v':=b.map T.rest;rw [List.map_append] at v'
    cases e <;>exact v'
  have fit:=middle ((T.proj F.shape.1 F.cover).reorder aa) bb
  have g:=tax T h
  have pay:=Tariff.sameOrder g (List.Perm.cons _ ((aa.append bb).append_right T.C6))
  have u:Risk e (v.app T.rest):=⟨allApart _ (fun l o=>(h l o).xy),allApart _ (fun l o=>(h l o).xz),
    allApart _ (fun l o=>(h l o).yz),fun d=>haveSame _ (m d),Y.map T.rest,T.C6,
    (by rw [List.length_map];omega),by rw [Slice.C6,List.length_map,U],
    fit,pay,restGood _ _,restGood _ _,restGood _ _,restGood _ _⟩
  cases e
  · exact forbid2 u
  · exact forbid3 u
#print axioms lift
theorem gate2 (F:Pivot.Facts cs) (T:Slice cs) (h:∀L,T.out L→Stand cs x y z L)
    (sum:group cs T.i T.a+group cs T.j T.b+group cs T.k T.c=13)
    (t:twice cs T.i T.j T.k T.a T.b T.c=2)
    (mx:x∈cs)(my:y∈cs)(mz:z∈cs)(mw:w∈cs)(yw:y≠w)(xz:x≠z)
    (tx:T.digits x=1)(ty:T.digits y=2)(tz:T.digits z=1)(tw:T.digits w=2) : False:=by
  have a:=lengths T F.shape
  apply lift (e:=false) (v:=⟨x,y,z,w⟩) F T h (by simp)
  · change T.doubles.length=2;omega
  · change T.alone.length=2+7;omega
  · change T.miss.length=3;omega
  · simp [H,yw]
  · change [y,w]⊆T.doubles
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [Slice.doubles, *]
  · simp [tail,xz]
  · change [x,z]⊆T.alone
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [Slice.alone, *]
theorem gate3 (F:Pivot.Facts cs) (T:Slice cs) (h:∀L,T.out L→Stand cs x y z L)
    (g:∃L,T.out L ∧ digit y L=digit w L)
    (sum:group cs T.i T.a+group cs T.j T.b+group cs T.k T.c=12)
    (t:twice cs T.i T.j T.k T.a T.b T.c=3)
    (mx:x∈cs)(my:y∈cs)(mz:z∈cs)(mw:w∈cs)(xy:x≠y)(xw:x≠w)(yw:y≠w)
    (tx:T.digits x=2)(ty:T.digits y=2)(tz:T.digits z=1)(tw:T.digits w=2) : False:=by
  have a:=lengths T F.shape
  apply lift (e:=true) (v:=⟨x,y,z,w⟩) F T h (fun _=>g)
  · change T.doubles.length=3;omega
  · change T.alone.length=1+5;omega
  · change T.miss.length=5;omega
  · simp [H,xy,xw,yw]
  · change [x,y,w]⊆T.doubles
    intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [Slice.doubles, *]
  · simp [tail]
  · change [z]⊆T.alone
    intro j m
    simp only [List.mem_singleton] at m
    subst j;simp [Slice.alone,mz,tz]
#print axioms gate2
#print axioms gate3
end K3.Fair.Spire
