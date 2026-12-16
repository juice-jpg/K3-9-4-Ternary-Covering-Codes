import IceLanes
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
variable {A:Family}
open K3.Cut (flag)
theorem modAll (k n:Nat)(h:k<pp n):
    total (List.range n) (cell k) % (base-1) = k % (base-1):=by
  induction n generalizing k with
  | zero=>
    have r:k=0:=by change k<1 at h;omega
    simp [r]
  | succ n ih=>
    have u:k/base<pp n:=by
      rw [pp_add,show pp 1=base from rfl] at h
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    specialize ih _ u
    have eq:total ((List.range n).map Nat.succ) (cell k)=total (List.range n) (cell (k/base)):=by
      have j:(cell k) ∘ Nat.succ=cell (k/base):=by funext i;exact ds k i
      rw [total,total,List.map_map,j]
    rw [List.range_succ_eq_map,total_cons,eq,dz]
    have r:=Nat.mod_add_div k base
    have ex:=congrArg (fun i:Nat=>i%(base-1)) r
    change (k%base+base*(k/base))%(base-1)=k%(base-1) at ex
    rw [Nat.add_mod,Nat.mul_mod,show base%(base-1)=1 by decide,Nat.one_mul,Nat.mod_mod] at ex
    rw [Nat.add_mod,ih]
    exact ex

theorem limitTotal {n:Nat} (hk:bounded k 511)(h:n≤2187):
    total (List.range n) (cell k)<base-1:=by
  have q:=total_le (List.range n) (cell k) (fun _=>511) (fun i _=>hk i)
  rw [total_const,List.length_range] at q
  exact Nat.lt_of_le_of_lt (Nat.le_trans q (Nat.mul_le_mul_right _ h)) (by decide)

theorem smallCost {n:Nat}(hn:n≤7)(hk:bounded k 511)(g:k<pp (3^n)):due n k = k%(base-1):=by
  have z:=modAll k (3^n) g
  have l:=limitTotal hk (show 3^n≤2187 from Nat.pow_le_pow_right (by decide) hn)
  exact (funds hk (by omega:n≤8)).trans ((Nat.mod_eq_of_lt l).symm.trans z)

theorem cost (hk:bounded k 511)(g:k<pp 2187):due 7 k = k%(base-1):=
  smallCost (Nat.le_refl 7) hk g

def sumOn (cs:List Nat)(k r:Nat) := total cs (fun y=>cell (wave 7 k 7 r) y)
theorem payments (o:A.ok v.a (chosen v++M) L)(hk:bounded k 511):
    due 7 k≤ cell (wave 7 k 7 4) v.a+sumOn (chosen v) k 3+
      sumOn M k 3+sumOn L k 2:=by
  let gain:=fun r y t=>if dist 7 y t≤r then cell k t else 0
  obtain ⟨ax,ag,lg⟩:=A.words o
  have eq {P:List Nat}(g:Good 7 P) (r:Nat):
      sumOn P k r=total (List.range (3^7)) (fun t=>total P (fun y=>gain r y t)):=by
    rw [sumOn,←total_swap P _ (gain r)]
    exact total_eq _ _ _ (fun _ m=>shore hk (by decide:7≤8) (g _ m) r)
  have da:sumOn (chosen v++M) k 3=sumOn (chosen v) k 3+sumOn M k 3:=total_append _ _ _
  rw [Nat.add_assoc (cell _ v.a) _ _,←da,funds hk (by decide:7≤8),shore hk (by decide:7≤8) ax,
      eq ag,eq lg,←total_add,←total_add]
  apply total_le;intro w mw
  have via {y r:Nat} {us:List Nat}(m:y∈us)(h:dist 7 y w≤r):cell k w≤total us (fun z=>gain r z w):=by
    have g:=term_le_total m (fun z=>gain r z w)
    rwa [show gain r y w=cell k w from if_pos h] at g
  rcases A.cover o w (List.mem_range.mp mw) with m|⟨y,h,t⟩|⟨y,h,t⟩
  · rw [if_pos m];omega
  · have g:=via h t;omega
  have g:=via h t;omega

def held (v:Quad)(k:Nat):=
    cell (v7x4 k) v.a+cell (v7x3 k) v.b+cell (v7x3 k) v.c+cell (v7x3 k) v.d
theorem heldEq (v:Quad)(k:Nat):
    cell (wave 7 k 7 4) v.a+sumOn (chosen v) k 3=held v k:=by
  rw [sumOn,chosen,total_cons,total_cons,total_cons,total_nil,Nat.add_zero,held,v7x4_spec,v7x3_spec,← Nat.add_assoc,← Nat.add_assoc]

def cleanPrice (k:Nat):Bool:=(k &&& panel 2187 511 == k) && decide (k<pp 2187)
def noMore (p d m:Nat):Bool:=decide (m<half) && (p &&& liftMask d (m+1) == 0)
theorem wholePrice (h:cleanPrice k=true):bounded k 511 ∧ due 7 k=k%(base-1):=by
  simp only [cleanPrice,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have b:=clean h.1 (by decide)
  exact ⟨b,cost b h.2⟩

theorem noMoreAt (b:bounded k 511)(hi:i<3^7)(h:flag p i)
    (q:noMore p (wave 7 k 7 r) m=true):cell (wave 7 k 7 r) i≤m:=by
  simp only [noMore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at q
  exact under h (sumsSmall b r) hi q.1 q.2

theorem noMoreSum (b:bounded k 511)(g:Good 7 C)(h:∀x∈C,flag p x)
    (q:noMore p (wave 7 k 7 r) m=true):sumOn C k r≤C.length*m:=by
  rw [←total_const]
  apply total_le;intro i hi;exact noMoreAt b (g _ hi) (h _ hi) q

def direct (v:Quad)(k m l:Nat):Bool:=
  cleanPrice k && noMore poles (v7x2 k) l && noMore (fields v) (v7x3 k) m &&
  decide (held v k+3*m+7*l < k%(base-1))
theorem reject (h:direct v k m l=true):¬Best A v:=by
  intro o
  obtain ⟨M,L,a⟩:=o.1
  simp only [direct,Bool.and_eq_true,decide_eq_true_eq,v7x2_spec,v7x3_spec] at h
  obtain ⟨⟨⟨q,f⟩,g⟩,t⟩:=h
  obtain ⟨b,e⟩:=wholePrice q
  have ai:=payments (v:=v) (M:=M) a b
  obtain ⟨_,mm,ll⟩:=A.words a
  have hm:Good 7 M:=fun _ z=>mm _ (List.mem_append.mpr (.inr z))
  have low:=noMoreSum b ll (fun y z=>inside (ll y z)) f
  have high:=noMoreSum b hm (fun _ z=>o.mask a z) g
  have c:=A.counts a
  simp only [List.length_append,chosen,List.length_cons,List.length_nil] at c
  have eq:M.length=3:=by omega
  rw [eq] at high
  rw [c.2] at low
  rw [heldEq,e] at ai
  exact Nat.not_le_of_lt t (Nat.le_trans ai (Nat.add_le_add (Nat.add_le_add_left high _) low))
#print axioms reject

end K3.IceCap
