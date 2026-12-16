import SuffixShell
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace K3.Fair.Back
set_option maxHeartbeats 60000000
open K3.OldPacket K3.OldSheet
open K3.OldCut (flag)
variable {n a b c d x y z i j t s m l r k p q u : Nat} {cs ds H M U C X Y D : List Nat} {f:Nat→Nat}
structure Fit (D H U:List Nat) : Prop where
  upper : Good 5 D
  medium : Good 5 H
  low : Good 5 U
  fwd : ∀y<243, Hit 5 3 D y ∨ Hit 5 2 H y ∨ Hit 5 1 U y
  rev : Safe (D++H++U)
theorem Fit.good (B:Fit D H U) : Good 5 (D++H++U):=One.append (One.append B.upper B.medium) B.low
theorem Fit.reorder (B:Fit D H U) (p:H.Perm M) : Fit D M U where
  upper:=B.upper
  medium:=fun _ m=>B.medium _ (p.mem_iff.mpr m)
  low:=B.low
  fwd:=by
    intro y hy
    rcases B.fwd y hy with z|⟨c,m,d⟩|z
    · exact .inl z
    · exact .inr (.inl ⟨_,p.mem_iff.mp m,d⟩)
    · exact .inr (.inr z)
  rev:=B.rev.reorder ((p.append_left D).append_right U)
theorem Fit.image (B:Fit D H U) (I:Iso 5 f) : Fit (D.map f) (H.map f) (U.map f):=by
  have g {X:List Nat} (b:Good 5 X):Good 5 (X.map f):=by
    intro y m;obtain ⟨x,h,rfl⟩:=List.mem_map.mp m; exact I.valid _ (b _ h)
  refine ⟨g B.upper,g B.medium,g B.low,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩:=I.onto _ hz
    have p {Y:List Nat} {r:Nat} (gd:Good 5 Y) (a:Hit 5 r Y x):Hit 5 r (Y.map f) (f x):=by
      obtain ⟨y,m,e⟩:=a
      exact ⟨_,List.mem_map_of_mem m,by rwa [I.dists _ _ (gd _ m) hx]⟩
    rcases B.fwd x hx with h|h|h
    · exact .inl (p B.upper h)
    · exact .inr (.inl (p B.medium h))
    · exact .inr (.inr (p B.low h))
  · simpa only [List.map_append] using B.rev.image B.good I
theorem forward (B:Fit D H U) (hk:bounded k 511) :
    bill 5 k≤total D (fun y=>income 5 k 0 y 3) +
      total H (fun y=>income 5 k 0 y 2)+total U (fun y=>income 5 k 0 y 1) := by
  let pay := fun r y t => if dist 5 y t≤r then cost 5 k 0 t else 0
  unfold income
  rw [←budget hk (by decide : 5≤6),total_swap D _ (pay 3),total_swap H _ (pay 2),total_swap U _ (pay 1),
        ←total_add,←total_add]
  apply total_le;intro t ht
  have via {y r : Nat} {xs : List Nat} (m:y∈xs) (h:dist 5 y t≤r):
      cost 5 k 0 t ≤ total xs (fun z=>pay r z t) := by
    have g:=term_le_total m (fun z=>pay r z t)
    rwa [show pay r y t=cost 5 k 0 t from if_pos h] at g
  rcases B.fwd t (List.mem_range.mp ht) with ⟨y,m,h⟩|⟨y,m,h⟩|⟨y,m,h⟩
  · have v:=via m h;omega
  · have v:=via m h;omega
  · have v:=via m h;omega
def backed (D H:List Nat) (s:Nat) :=
  (List.range 243).all (fun y=> cost 5 s 0 y == 0 || (D++H).any (fun c=>dist 5 c y==2))
def shellpay (s x:Nat) := 28*income 5 s 0 x 2 + 3*income 5 s 0 x 3 + income 5 s 0 x 4
theorem shell_eq (s x:Nat) : shellpay s x= total (List.range (3^5)) (fun y=>cost 5 s 0 y * fee y x):=by
  unfold shellpay income
  rw [←total_lmul,←total_lmul,←total_add,←total_add]
  apply total_eq;intro y _
  dsimp only [fee,rate]
  generalize dist 5 x y=t
  rcases (show t≤2 ∨ t=3 ∨ t=4 ∨ 4<t by omega) with h|h|h|h
  · simp only [if_pos h,if_pos (show t≤3 by omega),if_pos (show t≤4 by omega)];omega
  · subst t; simp; omega
  · subst t; simp
  · simp [show ¬t≤2 by omega,show ¬t≤3 by omega,show ¬t≤4 by omega,show t≠3 by omega,show t≠4 by omega]
theorem backward (B:Fit D H U) (hs:bounded s 511) (sup:backed D H s=true):
    bill 5 s*64≤total (D++H++U) (shellpay s):=by
  have h (y:Nat) (m:y∈List.range (3^5)) :
      cost 5 s 0 y*64≤total (D++H++U) (fun c=>cost 5 s 0 y * fee y c):=by
    rw [total_lmul]
    have t:=List.all_eq_true.mp sup y m
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at t
    rcases t with z|⟨c,w,q⟩
    · rw [z];simp
    · exact Nat.mul_le_mul_left _ (B.rev _ (List.mem_range.mp m) c (List.mem_append.mpr (.inl w)) q)
  rw [←budget hs (by decide : 5≤6),←total_mul]
  rw [total_eq _ (shellpay s) _ (fun x _=>shell_eq s x),total_swap _ _ (fun x y=>cost 5 s 0 y * fee y x)]
  exact total_le _ _ _ h
#print axioms forward
#print axioms backward
def bonus (s x:Nat) := 28*influence 5 s 2 x+3*influence 5 s 3 x+influence 5 s 4 x
def reward (k s r x:Nat) := influence 5 k r x + bonus s x
def locked (D H:List Nat) (k s:Nat):=total D (reward k s 3)+total H (reward k s 2)
theorem payment (B:Fit D H U) (hk:bounded k 511) (hs:bounded s 511) (sup:backed D H s=true):
    bill 5 k+bill 5 s*64 ≤ locked D H k s+total U (reward k s 1):=by
  have a:=forward B hk
  have b:=backward B hs sup
  rw [total_append,total_append] at b
  have lift {cs:List Nat} (g:Good 5 cs) (r:Nat):
      total cs (fun y=>income 5 k 0 y r)+total cs (shellpay s)≤total cs (reward k s r):=by
    rw [←total_add]
    apply total_le;intro x mx
    have a:=reach hk (by decide:5≤6) (g x mx) r
    have b:=reach hs (by decide:5≤6) (g x mx) 2
    have c:=reach hs (by decide:5≤6) (g x mx) 3
    have d:=reach hs (by decide:5≤6) (g x mx) 4
    dsimp only [shellpay,reward,bonus];omega
  have d:=lift B.upper 3
  have h:=lift B.medium 2
  have u:=lift B.low 1
  unfold locked;omega

theorem many (ha:bounded a b) (lt:r*b<base):
    bounded (r*a) (r*b) ∧ ∀i,cell (r*a) i=r*cell a i:=by
  have t:=pile (m:=r) (fun _=>a) (fun _=>ha) lt
  simpa only [total_const,List.length_range] using t
theorem thinnest (hk:bounded k 31) (hn:n≤6) (r:Nat) : bounded (kernel n r*k) (5^n*31) := by
  induction n generalizing r with
  | zero=>rw [kernel,Nat.one_mul];exact hk
  | succ n ih=>
    cases r with
    | zero=>
      rw [kernel,Nat.mul_comm]
      exact weight (shiftBound hk _) (by have p:0<5^(n+1):=Nat.pow_pos (by decide);omega)
    | succ r=>
      have t:5^n≤5^5:=Nat.pow_le_pow_right (by decide) (by omega)
      rw [step,Nat.pow_succ',Nat.mul_assoc]
      exact (OldPacket.spread n (channel n r k) (fun j=>ih (by omega) _)
        (by unfold base;omega)).1

def node (k s:Nat):=chargeShift 5 k 1+(28*chargeShift 5 s 2+3*chargeShift 5 s 3+chargeShift 5 s 4)
theorem representation (hk:bounded k 255) (hs:bounded s 31):
    bounded (node k s) (half-1) ∧ ∀x,cell (node k s) (key 5 x)=reward k s 1 x:=by
  have high:bounded (chargeShift 5 k 1) (5^5*255) :=by
    intro i;rw [cShift]; exact cheap hk (by decide:5≤6) _ _
  have lo (r:Nat):bounded (chargeShift 5 s r) (5^5*31) :=by
    intro i;rw [cShift]; exact thinnest hs (by decide:5≤6) _ _
  obtain ⟨a,e⟩:=many (r:=28) (lo 2) (by decide)
  obtain ⟨b,f⟩:=many (r:=3) (lo 3) (by decide)
  obtain ⟨c,g⟩:=OldPacket.block a b (by decide)
  obtain ⟨d,h⟩:=OldPacket.block c (lo 4) (by decide)
  obtain ⟨z,i⟩:=OldPacket.block high d (by decide)
  refine ⟨weight z (by decide),?_⟩
  intro x;rw [node,i,h,g,e,f,cShift,cShift,cShift,cShift];rfl
#print axioms payment
#print axioms representation
end K3.Fair.Back
