import DemandBridge
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Back
set_option maxHeartbeats 60000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
def concat (p x:Nat) := p*243+x
theorem split (p q x y : Nat) (hx:x<243) (hy:y<243) :
    dist 9 (concat p x) (concat q y) = dist 5 x y + dist 4 p q := by
  let a:=concat p x
  let b:=concat q y
  change dist 5 (a % 6561 % 2187 % 729 % 243) (b % 6561 % 2187 % 729 % 243)
    + (if a % 6561 % 2187 % 729 / 243 = b % 6561 % 2187 % 729 / 243 then 0 else 1)
    + (if a % 6561 % 2187 / 729 = b % 6561 % 2187 / 729 then 0 else 1)
    + (if a % 6561 / 2187 = b % 6561 / 2187 then 0 else 1)
    + (if a / 6561 = b / 6561 then 0 else 1)
    = dist 5 x y +
    (0+(if p%27%9%3/1=q%27%9%3/1 then 0 else 1)
    + (if p%27%9/3=q%27%9/3 then 0 else 1)
    + (if p%27/9=q%27/9 then 0 else 1) + (if p/27=q/27 then 0 else 1))
  have parts (r z : Nat) (h : z<243) :
      concat r z % 6561 % 2187 % 729 % 243=z ∧
      concat r z % 6561 % 2187 % 729 / 243 = r%27%9%3/1 ∧
      concat r z % 6561 % 2187 / 729 = r%27%9/3 ∧
      concat r z % 6561 / 2187 = r%27/9 ∧ concat r z / 6561 = r/27 := by
    unfold concat;omega
  obtain ⟨a0,a1,a2,a3,a4⟩:=parts p x hx
  obtain ⟨b0,b1,b2,b3,b4⟩:=parts q y hy
  dsimp only [a,b]
  rw [a0,b0,a1,b1,a2,b2,a3,b3,a4,b4];omega
theorem origin (hx:x<3^n) : ∃ f,Iso n f ∧ f x=0 := by
  induction n generalizing x with
  | zero=> exact ⟨id,idIso _,by simp only [Nat.pow_zero] at hx;change x=0;omega⟩
  | succ n ih=>
    obtain ⟨i,y,b,h,rfl⟩:=split1 hx
    obtain ⟨f,I,p⟩:=ih h
    let g:=fun a=>if a=i then 0 else if a=0 then i else a
    have unit:UnitIso g:=by
      constructor
      · intro v hv;unfold g;split <;> (try split) <;> omega
      · intro v hv;refine ⟨g v,?_,?_⟩
        · unfold g;split <;> (try split) <;> omega
        · by_cases e:v=i
          · subst v;by_cases t:i=0 <;> simp [g,t]
          by_cases l:v=0 <;> simp [g,e,l] at *
      · intro u v h1 h2
        dsimp [g]
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
    refine ⟨_,Iso.lifted unit I,?_⟩
    rw [lift_dig _ _ _ h,p]
    simp [g,dig]
def shell : List Nat := [13,14,16,17,22,23,25,26,31,32,34,35,37,38,39,42,46,47,48,51,58,59,61,62,64,65,66,69,73,74,75,78]
def touch (t p s:Nat):Nat:=if t+dist 4 p s ≤ 4 then 1 else 0
def rate (d:Nat) := if d≤2 then 32 else if d=3 then 4 else if d=4 then 1 else 0
theorem counts : ∀p:Fin 81, total shell (touch 3 p.val) ≤ 4 ∧ total shell (touch 4 p.val) ≤ 1 := by decide +kernel
theorem paid (p t:Nat) (h:p<81) : total shell (touch t p)≤rate t:=by
  have a:=counts ⟨p,h⟩
  by_cases e:t≤2
  · rw [rate,if_pos e]
    have z:=total_le shell (touch t p) (fun _=>1) (by intro i _; dsimp only [touch];split <;> omega)
    rw [total_const] at z
    exact z
  rw [rate,if_neg e]
  by_cases f:t=3
  · subst t;exact a.1
  by_cases g:t=4
  · subst t;exact a.2
  rw [if_neg f,if_neg g]
  have d:=total_eq shell (touch t p) (fun _=>0) (by intro i _; dsimp only [touch];split <;> omega)
  rw [d,total_const,Nat.mul_zero];exact Nat.le_refl _
#print axioms paid
def fee (y c:Nat):=rate (dist 5 c y)
def Safe (S:List Nat) := ∀y<243, ∀ c∈S, dist 5 c y=2→64≤total S (fee y)
theorem bound (ok:Good 9 cs) (cov:Covers 9 4 cs) : Safe (cs.map (·%243)):=by
  intro y hy c mc d
  obtain ⟨x,mx,rfl⟩:=List.mem_map.mp mc
  have hd (r:Nat) (m:r∈cs):r/243<81:=by have e:=ok _ m;change r<19683 at e;omega
  obtain ⟨g,I,zero⟩:=origin (n:=4) (hd x mx)
  let pay:=fun z p=>touch (dist 5 (z%243) y) (g (z/243)) p
  have mark (p:Nat) (hp:p∈shell):1≤total cs (fun z=>pay z p):=by
    have u:∀t∈shell,t<81:=by decide +kernel
    obtain ⟨q,hq,rfl⟩:=I.onto _ (u p hp)
    have h:concat q y<3^9:=by unfold concat;change q<81 at hq;omega
    obtain ⟨z,m,w⟩:=cov _ h
    apply Nat.le_trans _ (term_le_total m (fun z=>pay z (g q)))
    have e: concat (z/243) (z%243)=z:=by unfold concat;omega
    have s:=split (z/243) q (z%243) y (by omega) hy
    rw [e] at s
    dsimp only [pay,touch];rw [I.dists _ _ (hd z m) hq]
    split <;> omega
  have sm:=total_le shell (fun _=>1) (fun p=>total cs (fun z=>pay z p)) mark
  rw [total_const,←total_swap cs shell pay] at sm
  let token:=fun z=>if z=x then 32 else 0
  have t:32≤total cs token:=by
    apply Nat.le_trans _ (term_le_total mx token)
    simp [token]
  have payle (z:Nat) (m:z∈cs): total shell (pay z)+token z ≤ fee y (z%243):=by
    by_cases e:z=x
    · subst z
      simp only [pay,d,zero,token,if_pos rfl,fee];decide +kernel
    simp only [token,if_neg e,Nat.add_zero]
    exact paid _ _ (I.valid _ (hd _ m))
  have rhs:=total_le cs (fun z=>total shell (pay z)+token z) (fun z=>fee y (z%243)) payle
  rw [total_add] at rhs
  have eq:total (cs.map (·%243)) (fee y)=total cs (fun z=>fee y (z%243)):=by
    simp only [total,List.map_map,Function.comp_def]
  rw [eq]
  have sl:shell.length=32:=rfl
  rw [sl] at sm;omega
theorem Safe.reorder (s:Safe cs) (p:cs.Perm ds) : Safe ds:=by
  intro y hy c mc d;rw [←total_perm p];exact s _ hy _ (p.mem_iff.mpr mc) d
theorem Safe.image (s:Safe cs) (good:Good 5 cs) (I:Iso 5 f) : Safe (cs.map f):=by
  intro y hy c mc d
  obtain ⟨z,w,rfl⟩:=I.onto _ hy
  obtain ⟨x,m,rfl⟩:=List.mem_map.mp mc
  rw [I.dists _ _ (good _ m) w] at d
  have e:=s z w x m d
  refine Nat.le_trans e (Nat.le_of_eq ?_)
  unfold total;rw [List.map_map];apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro r mr;rw [Function.comp_apply,fee,fee,I.dists _ _ (good _ mr) w]
#print axioms bound
#print axioms Safe.image
end K3.Fair.Back
