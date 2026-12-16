import RelaxedRule
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Rim
set_option maxHeartbeats 20000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
open K3.Fair.Star (zap safeBit Jump bit)
open Relaxed (redact preserves)
def concat (p x:Nat) := p*729+x
theorem strip (p q x y : Nat) (hx:x<729) (hy:y<729) :
    dist 9 (concat p x) (concat q y) = dist 6 x y + dist 3 p q := by
  let a:=concat p x
  let b:=concat q y
  change dist 6 (a % 6561 % 2187 % 729) (b % 6561 % 2187 % 729)
    + (if a % 6561 % 2187 / 729 = b % 6561 % 2187 / 729 then 0 else 1)
    + (if a % 6561 / 2187 = b % 6561 / 2187 then 0 else 1)
    + (if a / 6561 = b / 6561 then 0 else 1)
    = dist 6 x y +
    (0+(if p%9%3/1=q%9%3/1 then 0 else 1)
    + (if p%9/3=q%9/3 then 0 else 1) + (if p/9=q/9 then 0 else 1))
  have parts (r z : Nat) (h : z<729) :
      concat r z % 6561 % 2187 % 729=z ∧
      concat r z % 6561 % 2187 / 729 = r%9%3/1 ∧
      concat r z % 6561 / 2187 = r%9/3 ∧ concat r z / 6561 = r/9 := by
    unfold concat;omega
  obtain ⟨a0,a1,a2,a3⟩:=parts p x hx
  obtain ⟨b0,b1,b2,b3⟩:=parts q y hy
  dsimp only [a,b]
  rw [a0,b0,a1,b1,a2,b2,a3,b3];omega
def touch (t p s:Nat):Nat:=if t+dist 3 p s ≤ 4 then 1 else 0
def rate (d:Nat) := if d≤1 then 27 else if d=2 then 19 else if d=3 then 7 else if d=4 then 1 else 0
def fee (y c:Nat):=rate (dist 6 c y)
def Safe (S:List Nat) := ∀y<729, 27≤total S (fee y)
theorem counts : ∀p:Fin 27, ∀t:Fin 5, total (List.range 27) (touch t.val p.val) ≤ rate t.val := by decide +kernel
theorem paid (p t:Nat) (h:p<27) : total (List.range 27) (touch t p)≤rate t:=by
  by_cases e:t<5
  · exact counts ⟨p,h⟩ ⟨t,e⟩
  have z:=total_eq (List.range 27) (touch t p) (fun _=>0) (by intro i _; dsimp only [touch];split <;> omega)
  rw [z,total_const,Nat.mul_zero];exact Nat.zero_le _
theorem shell (ok:Good 9 cs) (cov:Covers 9 4 cs):Safe (cs.map (·%729)):=by
  intro y hy
  let pay:=fun z p=>touch (dist 6 (z%729) y) (z/729) p
  have mark (p:Nat) (hp:p∈List.range 27):1≤total cs (fun z=>pay z p):=by
    have k:=List.mem_range.mp hp
    have h:concat p y<3^9:=by unfold concat;omega
    obtain ⟨z,m,w⟩:=cov _ h
    apply Nat.le_trans _ (term_le_total m (fun z=>pay z p))
    have e: concat (z/729) (z%729)=z:=by unfold concat;omega
    have s:=strip (z/729) p (z%729) y (by omega) hy
    rw [e] at s
    dsimp only [pay,touch]
    split <;> omega
  have sm:=total_le (List.range 27) (fun _=>1) (fun p=>total cs (fun z=>pay z p)) mark
  rw [total_const,List.length_range,Nat.mul_one,←total_swap cs _ pay] at sm
  have eq:total (cs.map (·%729)) (fee y)=total cs (fun z=>fee y (z%729)):=by
    simp only [total,List.map_map,Function.comp_def]
  rw [eq]
  apply Nat.le_trans sm
  apply total_le
  intro z m
  have e:=ok z m
  change z<19683 at e
  exact paid (z/729) _ (by omega)
theorem Safe.reorder (s:Safe cs) (p:cs.Perm ds) : Safe ds:=by
  intro y hy;rw [←total_perm p];exact s y hy
theorem Safe.image (s:Safe cs) (good:Good 6 cs) (I:Iso 6 f) : Safe (cs.map f):=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=I.onto y hy
  have e:total (cs.map f) (fee (f x))=total cs (fee x):=by
    unfold total;rw [List.map_map]
    apply congrArg List.sum;apply List.map_inj_left.mpr
    intro z mz;rw [Function.comp_apply,fee,fee,I.dists _ _ (good z mz) hx]
  rw [e];exact s x hx
#print axioms shell
end K3.Fair.Rim
