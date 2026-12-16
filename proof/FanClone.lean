import FanReject
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Fan
set_option maxHeartbeats 24000000
open K3.Double K3.Fair.Pivot K3.Fair.Spire
open K3.CrossBridge
open Tariff (Slice)
variable {cs:List Nat} {a b c d x y z v w r s t u p q:Nat} {I J K L:Col} {S Q:Nat→Nat}
theorem sameTail (T:Slice cs) (h:∀L,T.out L→digit z L=digit w L):T.rest w=T.rest z:=by
  have d (i:Nat)(hi:i<6):byPlace (T.rest z) i=byPlace (T.rest w) i:=by
    obtain ⟨l,b,r⟩:=T.coordinate hi
    rw [r,r,h l b]
  have d0:=d 0 (by decide);have d1:=d 1 (by decide)
  have d2:=d 2 (by decide);have d3:=d 3 (by decide)
  have d4:=d 4 (by decide);have d5:=d 5 (by decide)
  have t:=restGood T z;have s:=restGood T w
  unfold byPlace at d0 d1 d2 d3 d4 d5;omega
theorem dropClone {M U:List Nat}(g:K3.OldCut.Can [x,y,z,z] M U):
    K3.OldCut.Can [x,y,z] (z::M) U:=by
  refine ⟨?_,?_,g.low,?_⟩
  · intro w m
    apply g.high;simpa using m
  · intro w m
    rcases List.mem_cons.mp m with rfl|e
    · exact g.high _ (by simp)
    exact g.mid _ e
  intro w h
  rcases g.cover _ h with ⟨v,m,p⟩|⟨v,m,p⟩|e
  · exact .inl ⟨v,by simpa using m,p⟩
  · exact .inr (.inl ⟨v,List.mem_cons_of_mem _ m,p⟩)
  exact .inr (.inr e)
theorem singleCopy (F:Facts cs) (T:Slice cs)
    (d:∀L,T.out L→Tangent.Wheel (digit x L) (digit y L) (digit z L))
    (s:∀L,T.out L→digit z L=digit w L)
    (len:T.doubles.length=4)(tot:T.alone.length≤3)
    (n:[x,y,z,w].Nodup)(r:[x,y,z,w]⊆T.doubles) : False:=by
  obtain ⟨Y,p⟩:=prepend n r
  have q:=p.length_eq
  rw [len,List.length_append] at q
  have by4:([x,y,z,w]:List Nat).length=4:=rfl
  have e:Y=[]:=List.length_eq_zero_iff.mp (by omega)
  rw [e,List.append_nil] at p
  have b:=p.map T.rest
  simp only [List.map_cons,List.map_nil,sameTail T s] at b
  have l:=dropClone ((T.proj F.shape.1 F.cover).reorder b)
  have g:Relaxed.Quota [T.rest x,T.rest y,T.rest z] (T.rest z::T.B6):=by
    intro i hi c hc
    obtain ⟨m,u,t⟩:=T.coordinate hi
    have v:=d _ u
    have a:=v.first;have b:=v.second;have q:=v.third
    have r:=v.ab;have f:=v.ac;have h:=v.bc
    have m0:digit x m=c ∨ digit y m=c ∨ digit z m=c:=by omega
    simp only [List.length_cons,List.length_nil,List.cons_append,List.nil_append,total_cons,qty,t]
    rcases m0 with a'|a'|a' <;>simp [a'] <;> omega
  have a:=lengths T F.shape
  have u:(T.rest z::T.B6).length≤4:=by rw [List.length_cons,Slice.B6,List.length_map];omega
  have v:(T.rest z::T.B6).length+T.C6.length=4+7:=by
    rw [List.length_cons,Slice.B6,List.length_map,Slice.C6,List.length_map];omega
  obtain ⟨_,_,m,o,k,fit⟩:=Relaxed.promote l g u v
  exact Relaxed.noThree fit k rfl m o
#print axioms singleCopy
end K3.Fair.Fan
