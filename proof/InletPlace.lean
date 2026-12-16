import CoveTrace
import CutBase
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Inlet
set_option maxHeartbeats 25000000
set_option exponentiation.threshold 1400000
open K3.OldPacket K3.OldSheet 
variable {n m a b c d x y z w i j t s l r k p q u : Nat} {cs ds H M C D : List Nat} {f:Nat→Nat}
variable {v:Quad}
theorem full {α:Type} [DecidableEq α] {xs ys:List α} (h:xs.Nodup) (s:xs⊆ys)
    (l:xs.length=ys.length) : xs.Perm ys:=by
  induction xs generalizing ys with
  |nil=>rw [List.length_eq_zero_iff.mp l.symm]
  |cons a xs ih=>
    obtain ⟨d,e⟩:=List.nodup_cons.mp h
    obtain ⟨g,t⟩:=List.cons_subset.mp s
    have sub:xs⊆ys.erase a:=by
      intro i mi;exact (List.mem_erase_of_ne (by intro w;subst i;exact d mi)).mpr (t mi)
    have p:=ih e sub (by rw [List.length_erase_of_mem g,←l,List.length_cons];omega)
    exact (p.cons a).trans (List.perm_cons_erase g).symm

theorem separate : ∀i j:Fin 8,∀a b:Fin 3,i≠j→
    (qty i a 0≠qty j b 0 ∨ qty i a (3^i.val)≠qty j b (3^i.val) ∨
     qty i a (2*3^i.val)≠qty j b (2*3^i.val)):=by decide +kernel

theorem sameAxis (hn:n≤8) (hi:i<n)(hj:j<n)(ha:a<3)(hb:b<3)
    (e:∀x<3^n,qty i a x=qty j b x): i=j:=by
  have k:=Nat.pow_le_pow_right (by decide:0<3) (show i+1≤n by omega)
  rw [Nat.pow_succ] at k
  have p:=Nat.pow_pos (n:=i) (by decide:0<3)
  by_cases t:i=j
  · exact t
  have s:=separate ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨a,ha⟩ ⟨b,hb⟩ (fun g=>t (congrArg Fin.val g))
  dsimp only at s
  exact False.elim (s.elim (fun h=>h (e _ (by omega))) (fun h=>h.elim (fun h=>h (e _ (by omega))) (fun h=>h (e _ (by omega)))))

def loadAt (H:List Nat) (x i:Nat) := hits H i (byPlace x i)
def counts (n:Nat) (H:List Nat) (x a:Nat) := total (List.range n) (fun i=>if loadAt H x i=a then 1 else 0)
theorem moveCounts (I:Iso n f) (hn:n≤8) (g:Good n H) (hx:x<3^n) (t:Nat):
    counts n (H.map f) (f x) t=counts n H x t:=by
  have u : ∀i:Nat,∃j:Nat,i<n→j<n ∧ ∀y<3^n,
      qty i (byPlace x i) y=qty j (byPlace (f x) j) (f y):=by
    intro i
    by_cases h:i<n
    · obtain ⟨j,hj,b,hb,r⟩:=Cove.front I h (by exact Nat.mod_lt _ (by decide):byPlace x i<3)
      have v:=r _ hx
      rw [qty,qty,if_pos rfl] at v
      have e:byPlace (f x) j=b:=by split at v<;>omega
      exact ⟨j,fun _=>⟨hj,fun _ k=>by rw [e];exact (r _ k).symm⟩⟩
    exact ⟨0,fun e=>False.elim (h e)⟩
  obtain ⟨z,eq⟩:=Classical.skolem.mp u
  have perm:((List.range n).map z).Perm (List.range n):=by
    refine full ?_ ?_ (List.length_map _)
    · unfold List.Nodup;rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j mi mj ne r
      have hi:=List.mem_range.mp mi;have hj:=List.mem_range.mp mj
      apply ne;apply sameAxis (a:=byPlace x i) (b:=byPlace x j) hn hi hj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      intro w hw
      rw [(eq _ hi).2 _ hw,(eq _ hj).2 _ hw,r]
    intro j m;obtain ⟨i,mi,rfl⟩:=List.mem_map.mp m
    exact List.mem_range.mpr (eq _ (List.mem_range.mp mi)).1
  rw [counts,←total_perm perm]
  have h {α:Type} (r:Nat→α)(l:List Nat)(q:α→Nat) : total (l.map r) q=total l (fun i=>q (r i)):=by
    simp [total,Function.comp_def]
  rw [h,counts]
  apply total_eq;intro i mi
  have k:=eq _ (List.mem_range.mp mi)
  rw [loadAt,hits,recall g (fun y hy=>(k.2 y hy).symm)];rfl
end K3.Fair.Inlet
