import OysterBars
namespace K3.Oyster
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1500000
variable {i j k a b c x y z n m t u q w d p e : Nat} {I J K : Col}
  {cs ds vs xs ys U V : List Nat} {A B D P R : List Col}
  {s : Col → Nat}
structure Run (r:Gauge)(n t d z:Nat)(vs:List Nat) extends Tracks r vs where
 len:vs.length=n
 height:n≤14
 weight:total vs (mass 9)=t
 fit:∀x∈vs,x<512
 sorted:vs.Pairwise (fun x y=>key y≤key x)
 high:n=14→∃x∈vs,6≤mass 9 x
 further:∀y∈vs.tail,mass 9 y≤8
 rowCap:d≤9
 codeCap:z<512
 upper:∀y∈vs,key y≤512*d+z
theorem massCap (x n:Nat):mass n x≤n:=by
  induction n generalizing x with
  | zero=>exact Nat.le_refl _
  | succ n ih=>rw [mass];have t:=ih (x/2);omega
theorem start (p:Plot vs):Run new 14 36 9 511 vs:=by
  refine ⟨beginning p,p.len,Nat.le_refl _,p.sum,p.fit,p.sort,fun _=>p.top,p.tail,
    by decide,by decide,?_⟩
  intro y m;have f:=p.fit _ m;have b:=massCap y 9;unfold key;omega
variable {r:Gauge}
theorem Run.maxhead (h:Run r n t d z (x::vs))(y:Nat)(u:y∈x::vs):mass 9 y≤mass 9 x:=by
  rcases List.mem_cons.mp u with rfl|v
  · exact Nat.le_refl _
  have g:=(List.pairwise_cons.mp h.sorted).1 y v
  have k:=h.fit x List.mem_cons_self
  unfold key at g;omega
theorem Run.sumUpper (h:Run r n t d z (x::vs)):t≤n*mass 9 x:=by
  have p:=total_le (x::vs) (mass 9) (fun _=>mass 9 x) h.maxhead
  rwa [h.weight,total_const,h.len] at p
def cap (x:Nat):=min 8 (mass9 x)
def last (x:Nat):=if mass9 x=9 then 511 else x
theorem Run.step (h:Run r (n+1) t d z (x::vs)):Run (r.advance x) n (t-mass9 x) (cap x) (last x) vs:=by
  have l:=h.len;rw [List.length_cons] at l
  have a:=h.height
  have c:=h.weight;rw [total_cons] at c
  have g:=h.fit _ List.mem_cons_self
  have b:=List.pairwise_cons.mp h.sorted
  have f:∀y∈vs,mass 9 y≤8:=h.further
  have sub:vs.tail ⊆ vs:=by
    cases vs with
    | nil=>exact List.Subset.refl _
    | cons y ys=>exact fun _ i=>List.mem_cons_of_mem _ i
  refine ⟨h.toTracks.next g,by omega,by omega,?_,fun y m=>h.fit _ (List.mem_cons_of_mem _ m),
    b.2,fun k=>False.elim (by omega),fun y m=>f _ (sub m),?_,?_,?_⟩
  · rw [countMass g];omega
  · unfold cap;omega
  · unfold last;split <;> omega
  intro y m
  have k:=b.1 _ m;have e:=h.fit _ (List.mem_cons_of_mem _ m);have v:=f _ m
  have j:=massCap x 9
  unfold key at k
  unfold key cap last
  rw [countMass g]
  split <;> omega
def low (n t:Nat):=if n=14 then 5 else (t-1)/n
theorem Run.floor (h:Run r n t d z (x::vs))(p:0<t):low n t<mass 9 x:=by
  rw [low]
  split
  · rename_i l
    obtain ⟨y,m,b⟩:=h.high l
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) b) (h.maxhead _ m)
  have e:=h.len;rw [List.length_cons] at e
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm]
  have l:=h.sumUpper;omega
def choices (n t d z:Nat):=minus ((level d &&& (2^(z+1)-1)) ||| level (d-1)) (level (low n t))
def pool (r:Gauge)(n t d z:Nat):=minus (choices n t d z) (bars r n)
theorem Run.pooled (h:Run r n t d z (x::vs))(p:0<t):(pool r n t d z).testBit x=true:=by
  have k:=h.fit _ List.mem_cons_self
  have c:=h.rowCap;have e:=h.codeCap;have u:=h.upper _ List.mem_cons_self
  have b:=h.floor p;have m:=massCap x 9
  have v:low n t≤9:=by omega
  unfold key at u
  rw [pool,negbit,choices,negbit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq,levelTest k c,levelTest k (by omega:d-1≤9)]
  have a:¬(level (low n t)).testBit x=true:=fun k' =>Nat.not_le_of_gt b ((levelTest k v).mp k')
  have j:=h.toTracks.clear k
  have l:=h.len;rw [List.length_cons] at l;rw [l] at j
  exact ⟨⟨by omega,Bool.eq_false_iff.mpr a⟩,j⟩
#print axioms Run.step
#print axioms Run.pooled
def pick (z:Nat):=
  let u:=z ^^^ (z &&& (z-1))
  let k:=((cycleBits*u) >>> 511) &&& 511
  (jumps >>> (9*k)) &&& 511
def each (f:Nat→Bool):Nat→Nat→Bool
 | 0,z=>z==0
 | n+1,z=>if z==0 then true else
   let x:=pick z
   f x && each f n (z ^^^ (2^x))
theorem passBit {f:Nat→Bool} (h:each f n z=true)(e:z.testBit x=true):f x=true:=by
  induction n generalizing z with
  | zero=>
    rw [each,beq_iff_eq] at h
    rw [h,Nat.zero_testBit] at e;contradiction
  | succ n ih=>
    have g:z≠0:=by intro k;rw [k,Nat.zero_testBit] at e;contradiction
    rw [each,if_neg (by simpa using g:¬(z==0)=true)] at h
    have p:(f (pick z) && each f n (z ^^^ (2^(pick z))))=true:=h
    rw [Bool.and_eq_true] at p
    by_cases k:pick z=x
    · exact k ▸ p.1
    apply ih p.2
    rw [Nat.testBit_xor,e,Nat.testBit_two_pow,decide_eq_false k];rfl
def traceCode (p:Nat):List Nat→Nat
 | []=>p
 | x::xs=>traceCode (p*512+x) xs
theorem emptyMass (g:x<2^n)(s:mass n x=0):x=0:=by
  induction n generalizing x with
  | zero=>rw [Nat.pow_zero] at g;omega
  | succ n ih=>
    rw [mass] at s
    rw [Nat.pow_succ] at g
    have h:=ih (x:=x/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr g) (by omega)
    omega
theorem pad (p:Nat)(m:total vs (mass 9)=0)(f:∀x∈vs,x<512):
    traceCode p vs=p*512^vs.length:=by
  induction vs generalizing p with
  | nil=>simp [traceCode]
  | cons x vs ih=>
    rw [total_cons] at m
    have z:=emptyMass (n:=9) (x:=x) (f _ List.mem_cons_self) (by omega)
    rw [traceCode,ih _ (by omega) (fun y m=>f y (List.mem_cons_of_mem _ m)),
      z,Nat.add_zero,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm 512 (512^vs.length)]
#print axioms passBit
end K3.Oyster
