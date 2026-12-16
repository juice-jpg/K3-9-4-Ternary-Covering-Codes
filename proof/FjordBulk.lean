import FjordLimit
import FjordMask
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 1500000
namespace K3.IceCap
open K3.Packet K3.Sheet K3.Tide K3.Walrus
variable {n m a b c d x y z w i j t s l r k p q u h e : Nat}
variable {cs ds H M L C D P V U : List Nat} {f:Nat→Nat} {v v' : Quad}
variable {xs ys zs : List Quad}
variable {o:Nat}
theorem fieldWave (hp:bounded p 511) (hn:i+1≤8) (hx:x<3^i) (hj:j<3)
    (ho:o<3^(n-(i+1))) (r:Nat) :
    cell (wave n p (i+1) (r+1)) (ix (3^i) o j x) =
    cell (wave n p i (r+1)) (ix (3^i) o j x) +
    (cell (wave n p i r) (ix (3^i) o ((j+1)%3) x) + cell (wave n p i r) (ix (3^i) o ((j+2)%3) x)) := by
  have s:=roomSafe (i:=i) (by omega)
  have b:=waveBound hp (i:=i) (by omega) n r
  rw [wave,(Packet.block (waveBound hp (i:=i) (by omega) n (r+1))
       (spinBound (Nat.pow_pos (by decide)) b s (3^(n-(i+1)))) (by omega)).2,spinInfo hx hj b s,if_pos ho]


theorem fieldSurge (hp:bounded p 511) (hn:i≤8) (hi:i≤n) (ho:o<3^(n-i)) (hx:x<3^i) (r:Nat) :
    cell (wave n p i r) (x+o*3^i) = tally p i o x r := by
  induction i generalizing x o r with
  | zero =>
    have x0:x=0:=by rw [Nat.pow_zero] at hx;omega
    rw [wave,tally,x0,Nat.pow_zero,show List.range 1=[0] from rfl]
    simp [total_cons,total_nil,Twelve.Rich.same]
  | succ i ih=>
    cases r with
    | zero=>rw [wave,tallyBase hx]
    | succ r=>
      have hj:x/3^i<3:=Nat.div_lt_of_lt_mul (by rwa [Nat.pow_succ] at hx)
      have hv:x%3^i<3^i:=Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hf (j:Nat) (l:j<3) : j+o*3<3^(n-i) := by
        rw [show n-i=n-(i+1)+1 by omega,Nat.pow_succ]
        omega
      have g (j:Nat) (l:j<3) (s:Nat) :
          cell (wave n p i s) (ix (3^i) o j (x%3^i)) = tally p i (j+o*3) (x%3^i) s := by
        rw [ix,Nat.add_assoc,←Nat.mul_assoc o,←Nat.add_mul,ih (by omega) (by omega) (hf j l) hv]
      have d:x+o*3^(i+1)=ix (3^i) o (x/3^i) (x%3^i):=by
        rw [ix,Nat.mul_comm (x/3^i),Nat.mod_add_div,Nat.pow_succ']
      rw [d,fieldWave hp hn hv hj ho,splitTally,tri hj,g _ hj,g _ (by omega),g _ (by omega),
          if_pos rfl,if_neg (by omega),if_neg (by omega)]



def piece (p j:Nat):=(p >>> (24*(j*2187))) &&& panel 2187 (base-1)

theorem pieceAt (hi:i<3^7) (p j:Nat):cell (piece p j) i=cell p (i+j*2187):=by
  rw [piece,cAnd,dpanel _ _ _ (by decide),if_pos hi,back]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 24).trans (Nat.mod_eq_of_lt (cell_lt _ _))
theorem pieceBound (b:bounded p m)(j:Nat):bounded (piece p j) m:=by
  intro i
  by_cases h:i<3^7
  · rw [pieceAt h];exact b _
  rw [piece,cAnd,dpanel _ _ _ (by decide),if_neg h]
  simp
theorem pieceSpan (p j:Nat):piece p j<pp 2187:=by
  have e:panel 2187 (base-1)=pp 2187-1:=by rw [panel,Nat.mul_comm,geom]
  rw [piece,e]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by have a:=pp_pos 2187;omega)

theorem pieceScore (b:bounded p 511)(ho:o<9)(h:i<3^7)(r:Nat):
    cell (piece (wave 9 p 7 r) o) i =
      cell (wave 7 (piece p o) 7 r) i:=by
  rw [pieceAt h,fieldSurge b (by decide:7≤8) (by decide:7≤9) ho h,
      shore (pieceBound b o) (by decide:7≤8) h]
  apply total_eq;intro t ht;rw [pieceAt (List.mem_range.mp ht)]

theorem pieceSmall (b:bounded p 511)(o r:Nat):
    bounded (piece (wave 9 p 7 r) o) (half-1):=
   pieceBound (weight (waveBound b (by decide:7≤8) _ _) (by decide)) o

theorem pieceMax (b:bounded p 511)(ho:o<9)(g:Good 7 C)(t:∀i∈C,Cut.flag d i)
   (w:noMore d (piece (wave 9 p 7 r) o) m=true):sumOn C (piece p o) r≤C.length*m:=by
  simp only [noMore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at w
  rw [←total_const]
  apply total_le;intro i z
  rw [←pieceScore b ho (g _ z)]
  exact under (t _ z) (pieceSmall b _ _) (g _ z) w.1 w.2
#print axioms pieceMax


def tip (y:Nat) := 511*pp y
theorem tipAt (y i:Nat):cell (tip y) i=if i=y then 511 else 0:=by
  by_cases h:i=y
  · rw [if_pos h,h];simpa only [Nat.zero_add] using (dshift 511 y 0)
  rw [if_neg h]
  by_cases lt:i<y
  · exact belowShift 511 lt
  apply tail_zero (n:=y+1) _ (by omega)
  rw [pp_add,tip,Nat.mul_comm 511];exact Nat.mul_lt_mul_of_pos_left (by decide) (pp_pos y)
theorem tipBound (y:Nat):bounded (tip y) 511:=by
  intro i;rw [tipAt];split <;> omega
def veil (x:Nat):=v7x4 (tip x)
theorem tipFill (hx:x<3^7)(hi:i<3^7)(g:dist 7 x i≤4):
       cell (veil x) i=511:=by
  rw [veil,v7x4_spec,shore (tipBound x) (by decide) hi]
  let f:=fun j=>if dist 7 i j≤4 then cell (tip x) j else 0
  have e:f x=511:=by simp [f,tipAt,Twelve.Rich.symm 7 i x,g]
  rw [←e];apply Nat.le_antisymm
  · apply spike _ List.nodup_range
    intro j _ ne;simp [f,tipAt,ne]
  exact term_le_total (List.mem_range.mpr hx) f
theorem noHub (hx:x<3^7)(b:bounded p 511)(test:p &&& veil x=0):
    cell (wave 7 p 7 4) x=0:=by
  rw [shore b (by decide) hx]
  conv=>rhs;rw [←show total (List.range (3^7)) (fun _=>0)=0 by rw [total_const,Nat.mul_zero]]
  apply total_eq;intro i m
  by_cases h:dist 7 x i≤4
  ·   rw [if_pos h]
      have a:=congrArg (fun t=>cell t i) test
      change cell (p &&& veil x) i=cell 0 i at a
      have e:cell 0 i=0:=by simp [cell]
      have g:cell p i &&& 511=cell p i:=
        (Nat.and_two_pow_sub_one_eq_mod _ 9).trans (Nat.mod_eq_of_lt (show cell p i<2^9 from Nat.lt_succ_of_le (b i)))
      rwa [cAnd,tipFill hx (List.mem_range.mp m) h,g,e] at a
  exact if_neg h
#print axioms noHub


variable {A:Family}
def sane (p:Nat) := (p &&& panel (3^9) 511) == p
def sectorPay (P:List Nat)(q h:Nat):=total P (cell h)+q
def priceTest (x:Nat)(P:List Nat)(d w low high o l m:Nat) : Bool:=
   decide (o<9) && (piece w o &&& veil x == 0) && noMore poles (piece low o) l && noMore d (piece high o) m &&
    decide (sectorPay P ((6-P.length)*m+7*l) (piece high o)
              < (piece w o)%(base-1))
theorem impossibleBatch (b:bounded p 511) (f:Screen A x P d)
    (h:priceTest x P d p (wave 9 p 7 2) (wave 9 p 7 3) o l m=true):
    ¬Extension A x P:=by
  rintro ⟨C,L,a⟩
  simp only [priceTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨e,h0⟩,s⟩,u⟩,r⟩:=h
  obtain ⟨q,mg,lg⟩:=A.words a
  have g:Good 7 C:=fun y z=>mg _ (List.mem_append.mpr (.inr z))
  have j:=pieceMax b e g (f a) u
  have k:=pieceMax b e lg (fun _ z=>inside (lg _ z)) s
  obtain ⟨t,z⟩:=A.counts a
  rw [List.length_append] at t
  rw [show C.length=6-P.length by omega] at j
  rw [z] at k
  have y:total P (cell (piece (wave 9 p 7 3) o))=sumOn P (piece p o) 3:=by
    exact total_eq _ _ _ (fun _ v=>pieceScore b e (mg _ (List.mem_append.mpr (.inl v))) 3)
  have w:=prefixPayments (P:=P) (M:=C) a (pieceBound b o)
  rw [sectorPay,y] at r
  rw [noHub q (pieceBound b o) (beq_iff_eq.mp h0)] at w
  rw [cost (pieceBound b o) (pieceSpan _ _)] at w
  exact Nat.not_le_of_lt r (by omega)
#print axioms impossibleBatch

def r0x0 (p:Nat):Nat:=p
def r0x1 (p:Nat):Nat:=p
def r0x2 (p:Nat):Nat:=p
def r0x3 (p:Nat):Nat:=p
def r0x4 (p:Nat):Nat:=p
def r1x0 (p:Nat):Nat:=p
def r1x1 (p:Nat):Nat:=Nat.add (r0x1 p) (rotate 1 6561 (r0x0 p))
def r1x2 (p:Nat):Nat:=Nat.add (r0x2 p) (rotate 1 6561 (r0x1 p))
def r1x3 (p:Nat):Nat:=Nat.add (r0x3 p) (rotate 1 6561 (r0x2 p))
def r1x4 (p:Nat):Nat:=Nat.add (r0x4 p) (rotate 1 6561 (r0x3 p))
def r2x0 (p:Nat):Nat:=p
def r2x1 (p:Nat):Nat:=Nat.add (r1x1 p) (rotate 3 2187 (r1x0 p))
def r2x2 (p:Nat):Nat:=Nat.add (r1x2 p) (rotate 3 2187 (r1x1 p))
def r2x3 (p:Nat):Nat:=Nat.add (r1x3 p) (rotate 3 2187 (r1x2 p))
def r2x4 (p:Nat):Nat:=Nat.add (r1x4 p) (rotate 3 2187 (r1x3 p))
def r3x0 (p:Nat):Nat:=p
def r3x1 (p:Nat):Nat:=Nat.add (r2x1 p) (rotate 9 729 (r2x0 p))
def r3x2 (p:Nat):Nat:=Nat.add (r2x2 p) (rotate 9 729 (r2x1 p))
def r3x3 (p:Nat):Nat:=Nat.add (r2x3 p) (rotate 9 729 (r2x2 p))
def r3x4 (p:Nat):Nat:=Nat.add (r2x4 p) (rotate 9 729 (r2x3 p))
def r4x0 (p:Nat):Nat:=p
def r4x1 (p:Nat):Nat:=Nat.add (r3x1 p) (rotate 27 243 (r3x0 p))
def r4x2 (p:Nat):Nat:=Nat.add (r3x2 p) (rotate 27 243 (r3x1 p))
def r4x3 (p:Nat):Nat:=Nat.add (r3x3 p) (rotate 27 243 (r3x2 p))
def r4x4 (p:Nat):Nat:=Nat.add (r3x4 p) (rotate 27 243 (r3x3 p))
def r5x0 (p:Nat):Nat:=p
def r5x1 (p:Nat):Nat:=Nat.add (r4x1 p) (rotate 81 81 (r4x0 p))
def r5x2 (p:Nat):Nat:=Nat.add (r4x2 p) (rotate 81 81 (r4x1 p))
def r5x3 (p:Nat):Nat:=Nat.add (r4x3 p) (rotate 81 81 (r4x2 p))
def r5x4 (p:Nat):Nat:=Nat.add (r4x4 p) (rotate 81 81 (r4x3 p))
def r6x0 (p:Nat):Nat:=p
def r6x1 (p:Nat):Nat:=Nat.add (r5x1 p) (rotate 243 27 (r5x0 p))
def r6x2 (p:Nat):Nat:=Nat.add (r5x2 p) (rotate 243 27 (r5x1 p))
def r6x3 (p:Nat):Nat:=Nat.add (r5x3 p) (rotate 243 27 (r5x2 p))
def r6x4 (p:Nat):Nat:=Nat.add (r5x4 p) (rotate 243 27 (r5x3 p))
def r7x0 (p:Nat):Nat:=p
def r7x1 (p:Nat):Nat:=Nat.add (r6x1 p) (rotate 729 9 (r6x0 p))
def r7x2 (p:Nat):Nat:=Nat.add (r6x2 p) (rotate 729 9 (r6x1 p))
def r7x3 (p:Nat):Nat:=Nat.add (r6x3 p) (rotate 729 9 (r6x2 p))
def r7x4 (p:Nat):Nat:=Nat.add (r6x4 p) (rotate 729 9 (r6x3 p))
theorem r0x0_spec (p:Nat):r0x0 p=wave 9 p 0 0:=by
  rw [r0x0,wave]
theorem r0x1_spec (p:Nat):r0x1 p=wave 9 p 0 1:=by
  rw [r0x1,wave]
theorem r0x2_spec (p:Nat):r0x2 p=wave 9 p 0 2:=by
  rw [r0x2,wave]
theorem r0x3_spec (p:Nat):r0x3 p=wave 9 p 0 3:=by
  rw [r0x3,wave]
theorem r0x4_spec (p:Nat):r0x4 p=wave 9 p 0 4:=by
  rw [r0x4,wave]
theorem r1x0_spec (p:Nat):r1x0 p=wave 9 p 1 0:=by
  rw [r1x0,wave]
theorem r1x1_spec (p:Nat):r1x1 p=wave 9 p 1 1:=by
  rw [r1x1,wave,rotated,r0x1_spec,r0x0_spec]
  rfl
theorem r1x2_spec (p:Nat):r1x2 p=wave 9 p 1 2:=by
  rw [r1x2,wave,rotated,r0x2_spec,r0x1_spec]
  rfl
theorem r1x3_spec (p:Nat):r1x3 p=wave 9 p 1 3:=by
  rw [r1x3,wave,rotated,r0x3_spec,r0x2_spec]
  rfl
theorem r1x4_spec (p:Nat):r1x4 p=wave 9 p 1 4:=by
  rw [r1x4,wave,rotated,r0x4_spec,r0x3_spec]
  rfl
theorem r2x0_spec (p:Nat):r2x0 p=wave 9 p 2 0:=by
  rw [r2x0,wave]
theorem r2x1_spec (p:Nat):r2x1 p=wave 9 p 2 1:=by
  rw [r2x1,wave,rotated,r1x1_spec,r1x0_spec]
  rfl
theorem r2x2_spec (p:Nat):r2x2 p=wave 9 p 2 2:=by
  rw [r2x2,wave,rotated,r1x2_spec,r1x1_spec]
  rfl
theorem r2x3_spec (p:Nat):r2x3 p=wave 9 p 2 3:=by
  rw [r2x3,wave,rotated,r1x3_spec,r1x2_spec]
  rfl
theorem r2x4_spec (p:Nat):r2x4 p=wave 9 p 2 4:=by
  rw [r2x4,wave,rotated,r1x4_spec,r1x3_spec]
  rfl
theorem r3x0_spec (p:Nat):r3x0 p=wave 9 p 3 0:=by
  rw [r3x0,wave]
theorem r3x1_spec (p:Nat):r3x1 p=wave 9 p 3 1:=by
  rw [r3x1,wave,rotated,r2x1_spec,r2x0_spec]
  rfl
theorem r3x2_spec (p:Nat):r3x2 p=wave 9 p 3 2:=by
  rw [r3x2,wave,rotated,r2x2_spec,r2x1_spec]
  rfl
theorem r3x3_spec (p:Nat):r3x3 p=wave 9 p 3 3:=by
  rw [r3x3,wave,rotated,r2x3_spec,r2x2_spec]
  rfl
theorem r3x4_spec (p:Nat):r3x4 p=wave 9 p 3 4:=by
  rw [r3x4,wave,rotated,r2x4_spec,r2x3_spec]
  rfl
theorem r4x0_spec (p:Nat):r4x0 p=wave 9 p 4 0:=by
  rw [r4x0,wave]
theorem r4x1_spec (p:Nat):r4x1 p=wave 9 p 4 1:=by
  rw [r4x1,wave,rotated,r3x1_spec,r3x0_spec]
  rfl
theorem r4x2_spec (p:Nat):r4x2 p=wave 9 p 4 2:=by
  rw [r4x2,wave,rotated,r3x2_spec,r3x1_spec]
  rfl
theorem r4x3_spec (p:Nat):r4x3 p=wave 9 p 4 3:=by
  rw [r4x3,wave,rotated,r3x3_spec,r3x2_spec]
  rfl
theorem r4x4_spec (p:Nat):r4x4 p=wave 9 p 4 4:=by
  rw [r4x4,wave,rotated,r3x4_spec,r3x3_spec]
  rfl
theorem r5x0_spec (p:Nat):r5x0 p=wave 9 p 5 0:=by
  rw [r5x0,wave]
theorem r5x1_spec (p:Nat):r5x1 p=wave 9 p 5 1:=by
  rw [r5x1,wave,rotated,r4x1_spec,r4x0_spec]
  rfl
theorem r5x2_spec (p:Nat):r5x2 p=wave 9 p 5 2:=by
  rw [r5x2,wave,rotated,r4x2_spec,r4x1_spec]
  rfl
theorem r5x3_spec (p:Nat):r5x3 p=wave 9 p 5 3:=by
  rw [r5x3,wave,rotated,r4x3_spec,r4x2_spec]
  rfl
theorem r5x4_spec (p:Nat):r5x4 p=wave 9 p 5 4:=by
  rw [r5x4,wave,rotated,r4x4_spec,r4x3_spec]
  rfl
theorem r6x0_spec (p:Nat):r6x0 p=wave 9 p 6 0:=by
  rw [r6x0,wave]
theorem r6x1_spec (p:Nat):r6x1 p=wave 9 p 6 1:=by
  rw [r6x1,wave,rotated,r5x1_spec,r5x0_spec]
  rfl
theorem r6x2_spec (p:Nat):r6x2 p=wave 9 p 6 2:=by
  rw [r6x2,wave,rotated,r5x2_spec,r5x1_spec]
  rfl
theorem r6x3_spec (p:Nat):r6x3 p=wave 9 p 6 3:=by
  rw [r6x3,wave,rotated,r5x3_spec,r5x2_spec]
  rfl
theorem r6x4_spec (p:Nat):r6x4 p=wave 9 p 6 4:=by
  rw [r6x4,wave,rotated,r5x4_spec,r5x3_spec]
  rfl
theorem r7x0_spec (p:Nat):r7x0 p=wave 9 p 7 0:=by
  rw [r7x0,wave]
theorem r7x1_spec (p:Nat):r7x1 p=wave 9 p 7 1:=by
  rw [r7x1,wave,rotated,r6x1_spec,r6x0_spec]
  rfl
theorem r7x2_spec (p:Nat):r7x2 p=wave 9 p 7 2:=by
  rw [r7x2,wave,rotated,r6x2_spec,r6x1_spec]
  rfl
theorem r7x3_spec (p:Nat):r7x3 p=wave 9 p 7 3:=by
  rw [r7x3,wave,rotated,r6x3_spec,r6x2_spec]
  rfl
theorem r7x4_spec (p:Nat):r7x4 p=wave 9 p 7 4:=by
  rw [r7x4,wave,rotated,r6x4_spec,r6x3_spec]
  rfl

#print axioms r7x3_spec


variable {A:Family}
open K3.Cut (flag)
theorem flagOr (h:flag (p ||| q) y):flag p y ∨ flag q y:=by
  simpa only [flag,Nat.testBit_or,Bool.or_eq_true] using h
def pin (z:Nat):=Nat.shiftLeft 8388608 (Nat.mul 24 z)
theorem pinned (h:flag (pin z) y):y=z:=by
  have a:pin z=half*pp z:=by
    change half <<< (24*z) = _
    rw [pp,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul]
  by_cases b:y=z
  · exact b
  rw [a,Cut.limb] at h
  by_cases l:y<z
  · rw [belowShift _ l] at h;unfold half at h;omega
  have e:cell (half*pp z) y=0:=by
    apply tail_zero (n:=z+1) _ (by omega)
    rw [pp_add,Nat.mul_comm half];exact Nat.mul_lt_mul_of_pos_left (by decide) (pp_pos z)
  rw [e] at h;unfold half at h;omega

structure Ticket where
  y:Nat
  l:Nat
  m:Nat
structure Lot where
  pay:Nat
  rows:List Ticket

def rebates (x:Nat)(P:List Nat)(p d w k low high:Nat): Nat→List Ticket→Nat
 | _,[]=>0
 | o,t::ts=>
   let mask:=stride P d w (cell d t.y) p
   let a:=priceTest x (P++[t.y]) mask k low high o t.l t.m
   Nat.lor (if a then pin t.y else 0) (rebates x P p d w k low high (o+1) ts)
def redeemed (x:Nat)(P:List Nat)(p d w:Nat)(b:Lot):Nat:=
   let a:=(spreadNine b.pay)
   if sane a then rebates x P p d w a (r7x2 a) (r7x3 a) 0 b.rows else 0
def bundle (x:Nat)(P:List Nat)(p d w:Nat):List Lot→Nat
 | []=>0
 | b::bs=>Nat.lor (redeemed x P p d w b) (bundle x P p d w bs)

theorem rebatesSound {a:Nat}(q:bounded a 511)(ts:List Ticket)
    (h:flag (rebates x P p d w a (wave 9 a 7 2) (wave 9 a 7 3) o ts) y)
    (f:Screen A x (P++[y]) (stride P d w (cell d y) p)):
    ¬Extension A x (P++[y]) :=by
  induction ts generalizing o with
  | nil=>rw [rebates] at h;exact False.elim (emptyFlag h)
  | cons v vs ih=>
    rw [rebates] at h
    rcases flagOr h with t|u
    · split at t
      · next i=>
          have e:=pinned t
          subst y
          exact impossibleBatch (l:=v.l) (m:=v.m) (o:=o) q f i
      exact False.elim (emptyFlag t)
    exact ih u
theorem bundleSound (bs:List Lot)(h:flag (bundle x P p d w bs) y)
    (f:Screen A x (P++[y]) (stride P d w (cell d y) p)):
    ¬Extension A x (P++[y]) :=by
  induction bs with
  | nil=>rw [bundle] at h;exact False.elim (emptyFlag h)
  | cons b bs ih=>
    rw [bundle] at h
    rcases flagOr h with t|u
    · simp only [redeemed,r7x2_spec,r7x3_spec] at t
      split at t
      · next v=>
          have q:bounded (spreadNine b.pay) 511:=clean (beq_iff_eq.mp v) (by decide)
          exact rebatesSound q b.rows t f
      exact False.elim (emptyFlag t)
    exact ih u
#print axioms bundleSound


theorem First.afterBundle (o:First A x P (v7x3 k) y) (f:Screen A x P p)
    (t:accepted k l=true) (g:flag m y) (bs:List Lot):
  flag (eraseFlags m (bundle x P p (v7x3 k) (income x P k l) bs)) y:=by
  apply erased g o.1.valid
  intro b
  have v:cell (v7x3 k) y<half:=by
    rw [v7x3_spec]
    have r:=sumsSmall (accepted.safe t) 3 y
    unfold half at r ⊢;omega
  have a:Extension A x (P++[y]):=by
    obtain ⟨M,L,r⟩:=o.1
    exact ⟨M,L,by rwa [List.append_assoc,List.singleton_append]⟩
  exact bundleSound bs b (o.further t f (Nat.le_refl _) v) a
#print axioms First.afterBundle

end K3.IceCap
