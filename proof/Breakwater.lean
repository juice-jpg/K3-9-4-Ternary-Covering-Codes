import CobaltEnd
import BreakwaterDues
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 240000000
set_option exponentiation.threshold 1500000
namespace K3.Fair.Reef
open K3.OldPacket K3.OldSheet K3.OldTide
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
namespace Breakwater

def countEq (a b:Nat):Nat:=if a=b then 1 else 0
def together (a b c d:Nat):Nat:=
   countEq a b + countEq a c + countEq b c + countEq a d + countEq b d + countEq c d
def links (v:Quad)(i:Nat):Nat:=together (byPlace v.a i) (byPlace v.b i) (byPlace v.c i) (byPlace v.d i)
def Dense (v:Quad):Prop:=
    (∀i<7,2≤links v i) ∧ 18≤total (List.range 7) (links v)
def thick (v:Quad):Bool:=
    ((List.range 7).all (fun i=>decide (2≤links v i))) &&
        decide (18≤total (List.range 7) (links v))
theorem thickOn (h:Dense v):thick v=true:=by
  exact Bool.and_eq_true _ _ |>.mpr ⟨List.all_eq_true.mpr
    (fun i t=>decide_eq_true (h.1 i (List.mem_range.mp t))),decide_eq_true h.2⟩

theorem denseMap {u:Nat→Nat} (q:Dense v)
    (m:((List.range 7).map u).Perm (List.range 7))
    (r:∀i<7,links v' i=links v (u i)):Dense v':=by
  have small (i:Nat)(t:i<7):u i<7:=
      List.mem_range.mp (m.mem_iff.mp (List.mem_map_of_mem (List.mem_range.mpr t)))
  refine ⟨fun i t=>by rw [r i t];exact q.1 (u i) (small i t),?_⟩
  have e:=q.2
  rw [←total_perm m] at e
  rw [total_eq (List.range 7) (links v') (fun i=>links v (u i))
       (fun i g=>r i (List.mem_range.mp g))]
  simpa only [total,List.map_map,Function.comp_def] using e

def pattern (a b c d c₀:Nat):Nat:=countEq a c₀+countEq b c₀+countEq c c₀+countEq d c₀
def measure (a b c d c₀:Nat):Bool:=
  let q:=pattern a b c d c₀
  decide (q=0→2≤together a b c d) && decide (q=3→3≤together a b c d)
theorem measureAll: (List.range 3).all (fun a=>(List.range 3).all (fun b=>(List.range 3).all (fun c=>
 (List.range 3).all (fun d=>(List.range 3).all (measure a b c d)))))=true:=by decide +kernel
theorem measureAt (ha:a<3)(hb:b<3)(hc:c<3)(hd:d<3)(he:e<3):
    (pattern a b c d e=0→2≤together a b c d) ∧
    (pattern a b c d e=3→3≤together a b c d):=by
  have u:=measureAll
  simp only [List.all_eq_true,List.mem_range] at u
  have h:=u a ha b hb c hc d hd e he
  simpa only [measure,Bool.and_eq_true,decide_eq_true_eq] using h

theorem linked (v:Quad)(i:Nat)(hc:c<3):
    (hits (row v) i c=0→2≤links v i)∧(hits (row v) i c=3→3≤links v i):=by
  have r:=measureAt (a:=byPlace v.a i) (b:=byPlace v.b i) (c:=byPlace v.c i) (d:=byPlace v.d i)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hc
  have e:hits (row v) i c=pattern (byPlace v.a i) (byPlace v.b i) (byPlace v.c i) (byPlace v.d i) c:=by
    simp only [hits,row,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,qty,pattern,countEq,Nat.add_zero,Nat.add_assoc]
  rw [e];exact r

def target (v:Quad) : Bool :=
   !thick v || decide (v=⟨0,1080,741,253⟩) || decide (v=⟨0,1080,984,820⟩)
     || decide (v=⟨0,1089,975,811⟩) || decide (v=⟨0,1089,975,838⟩)

theorem linksImage {f:Nat→Nat}
    (p:∀{x y},x<3^7→y<3^7→(byPlace (f x) i=byPlace (f y) i ↔ byPlace x j=byPlace y j))
    (h:GoodQ (3^7) v) :links (v.app f) i=links v j:=by
  obtain ⟨a,b,c,d⟩:=h
  simp only [links,Quad.app,together,countEq,p a b,p a c,p b c,p a d,p b d,p c d]
theorem countEq_swap (a b:Nat):countEq a b=countEq b a:=by
  unfold countEq;split <;> split <;>omega
theorem linksMove (v:Quad)(j i:Nat):links (move j v) i=links v i:=by
  match j with
  | 0 =>simp only [links,move,together,countEq_swap (byPlace v.b i) (byPlace v.a i)];omega
  | 1 =>simp only [links,move,together,countEq_swap (byPlace v.c i) (byPlace v.b i)];omega
  | _+2 =>simp only [links,move,together,countEq_swap (byPlace v.d i) (byPlace v.c i)];omega
theorem denseMove (h:Dense v) (j:Nat):Dense (move j v):=by
  have e:links (move j v)=links v:=funext (linksMove v j)
  unfold Dense;rw [e];exact h
theorem strongAt (v w:Quad) (h:∀c,c<3→hits (row v) i c+hits (row w) i c≤3)
    (a:∃c,c<3 ∧(hits (row v) i c=3∨hits (row w) i c=3)):
    2≤links v i ∧ 2≤links w i ∧ 5≤links v i+links w i:=by
  obtain ⟨c,hc,u⟩:=a
  have r:=linked v i hc;have s:=linked w i hc;have t:=h _ hc
  omega
theorem chooseDense (v w:Quad)
    (h:∀i<7,2≤links v i ∧ 2≤links w i ∧ 5≤links v i+links w i):
    Dense v ∨ Dense w:=by
  have q:=total_le (List.range 7) (fun _=>5) (fun i=>links v i+links w i)
   (fun i t=>(h _ (List.mem_range.mp t)).2.2)
  rw [total_const,List.length_range,total_add] at q
  by_cases b:18≤total (List.range 7) (links v)
  · exact .inl ⟨fun i t=>(h i t).1,b⟩
  exact .inr ⟨fun i t=>(h i t).2.1,by omega⟩

theorem stableDense: Stable Dense:=by
  constructor
  · intro v f r h I
    obtain ⟨g,m,s⟩:=Marks.shuffle I
    exact denseMap h m (fun i hi=>linksImage (fun hx hy=>(s i hi).equal hx hy) r.good)
  exact fun _ h j=>denseMove h j

theorem grid:Verified (fun v=>target v=true) Marks.clearance:=audit (by decide +kernel)
theorem notDense (h:Risk v)(b:Dense v):False:=by
  obtain ⟨w,r,e,g⟩:=Marks.cleared stableDense h b
  have p:=grid w g
  simp only [target,thickOn e,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at p
  rcases p with ((j|j)|j)|j
  · exact Dune.stem1689 Marks.ink12 (j ▸ r)
  · exact Dune.stem1695 Marks.ink12 (j ▸ r)
  · exact Dune.stem1784 Marks.ink12 (j ▸ r)
  exact Dune.stem1811 Marks.ink12 (j ▸ r)
theorem narrow (v w:Quad)(r:Live (row v++row w) L):
    ∃i<7,∀c,c<3→hits (row v) i c≠3 ∧ hits (row w) i c≠3:=by
  apply Classical.byContradiction
  intro n
  have hs (i:Nat)(hi:i<7):
      ∃c,c<3 ∧ (hits (row v) i c=3 ∨ hits (row w) i c=3):=by
    apply Classical.byContradiction
    intro bad
    exact n ⟨i,hi,fun c hc=>⟨fun k=>bad ⟨c,hc,.inl k⟩,fun k=>bad ⟨c,hc,.inr k⟩⟩⟩
  have lim (i:Nat)(hi:i<7)(c:Nat)(hc:c<3):hits (row v) i c+hits (row w) i c≤3:=by
    have u:=(Marks.range (Marks.exact233 r) hi hc).2
    unfold hits at u;rw [total_append] at u;exact u
  rcases chooseDense v w (fun i t=>strongAt v w (lim i t) (hs i t)) with h|h
  · exact notDense ⟨_,_,r⟩ h
  exact notDense ⟨_,_,r.rearrange List.perm_append_comm⟩ h
#print axioms notDense
#print axioms narrow
end Breakwater
end K3.Fair.Reef
